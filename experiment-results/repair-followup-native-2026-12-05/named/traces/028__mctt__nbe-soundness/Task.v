Require Import NamedSystem NamedReadback.
From Stdlib Require Import Arith Lia List.
Import ListNotations.

(* Formation, conversion, and substitution of types. *)
Scheme typing_ctx_ind := Induction for wf_ctx Sort Prop
with typing_ctx_sub_ind := Induction for wf_ctx_sub Sort Prop
with typing_exp_ind := Induction for wf_exp Sort Prop
with typing_sub_ind := Induction for wf_sub Sort Prop
with typing_exp_eq_ind := Induction for wf_exp_eq Sort Prop
with typing_sub_eq_ind := Induction for wf_sub_eq Sort Prop
with typing_subtyp_ind := Induction for wf_subtyp Sort Prop.

Lemma exp_eq_refl G A M : wf_exp G A M -> wf_exp_eq G A M M.
Proof.
  intro HM.
  pose proof (we_id _ _ _ HM) as Hid.
  exact (we_trans _ _ _ _ _ (we_sym _ _ _ _ Hid) Hid).
Qed.

Lemma sub_eq_refl G D f : wf_sub G D f -> wf_sub_eq G D f f.
Proof.
  intro Hf.
  pose proof (wse_id_r _ _ _ Hf) as Hid.
  exact (wse_trans _ _ _ _ _ (wse_sym _ _ _ _ Hid) Hid).
Qed.

Combined Scheme typing_ind from typing_ctx_ind, typing_ctx_sub_ind,
  typing_exp_ind, typing_sub_ind, typing_exp_eq_ind, typing_sub_eq_ind,
  typing_subtyp_ind.

Lemma typing_contexts :
  (forall G, wf_ctx G -> True) /\
  (forall G D, wf_ctx_sub G D -> wf_ctx G /\ wf_ctx D) /\
  (forall G A M, wf_exp G A M -> wf_ctx G) /\
  (forall G D s, wf_sub G D s -> wf_ctx G /\ wf_ctx D) /\
  (forall G A M N, wf_exp_eq G A M N -> wf_ctx G) /\
  (forall G D s t, wf_sub_eq G D s t -> wf_ctx G /\ wf_ctx D) /\
  (forall G A B, wf_subtyp G A B -> wf_ctx G).
Proof.
  apply typing_ind; intros; repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try solve [eauto using wf_ctx | split; eauto using wf_ctx];
    match goal with H : wf_ctx (_ :: _) |- _ => inversion H; eauto end.
Qed.

Lemma wf_exp_ctx G A M : wf_exp G A M -> wf_ctx G.
Proof. exact (proj1 (proj2 (proj2 typing_contexts)) G A M). Qed.

Lemma wf_sub_ctx G D s : wf_sub G D s -> wf_ctx G /\ wf_ctx D.
Proof. exact (proj1 (proj2 (proj2 (proj2 typing_contexts))) G D s). Qed.

Lemma wf_exp_conv G A B M i :
  wf_exp G A M -> wf_exp G (typ i) B -> wf_exp_eq G (typ i) A B ->
  wf_exp G B M.
Proof. eauto using wt_subtyp, wst_eq. Qed.

Lemma wf_exp_eq_conv G A B M N i :
  wf_exp_eq G A M N -> wf_exp G (typ i) B -> wf_exp_eq G (typ i) A B ->
  wf_exp_eq G B M N.
Proof. eauto using we_subtyp, wst_eq. Qed.

Lemma wf_type_sub G D f A i :
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp G (typ i) (explicit A f).
Proof.
  intros Hf HA. eapply wf_exp_conv with (i := S i).
  - exact (wt_sub _ _ _ _ _ Hf HA).
  - apply wt_univ. exact (proj1 (wf_sub_ctx _ _ _ Hf)).
  - apply (we_typ_sub G D f i Hf).
Qed.

Lemma wf_type_eq_sub G D f g A B i :
  wf_sub G D f -> wf_sub_eq G D f g -> wf_exp_eq D (typ i) A B ->
  wf_exp_eq G (typ i) (explicit A f) (explicit B g).
Proof.
  intros Hf Heq HAB. eapply wf_exp_eq_conv with (i := S i).
  - exact (we_sub _ _ _ _ _ _ _ HAB Heq).
  - apply wt_univ. exact (proj1 (wf_sub_ctx _ _ _ Hf)).
  - apply (we_typ_sub G D f i Hf).
Qed.

Lemma wf_type_comp G D E f g A i :
  wf_sub G D g -> wf_sub D E f -> wf_exp E (typ i) A ->
  wf_exp_eq G (typ i) (explicit A (compose f g)) (explicit (explicit A f) g).
Proof.
  intros Hg Hf HA. eapply wf_exp_eq_conv with (i := S i).
  - exact (we_comp _ _ _ _ _ _ _ Hg Hf HA).
  - apply wt_univ. exact (proj1 (wf_sub_ctx _ _ _ Hg)).
  - eauto using we_typ_sub, ws_comp.
Qed.

Lemma wf_type_cumul G A i j :
  wf_exp G (typ i) A -> i <= j -> wf_exp G (typ j) A.
Proof.
  intros HA Hij. destruct (Nat.eq_dec i j) as [-> | Hneq]; [exact HA |].
  pose proof (wf_exp_ctx _ _ _ HA) as HG.
  eapply wt_subtyp with (A := typ i); [exact HA | now apply wt_univ |].
  apply wst_univ; [exact HG | lia].
Qed.

Lemma wf_pi_universes G A x B i j :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ j) B ->
  wf_exp G (typ (Nat.max i j)) (pi A x B).
Proof.
  intros. apply wt_pi; eauto using wf_type_cumul, Nat.le_max_l, Nat.le_max_r.
Qed.

Lemma ws_inst G x A M i :
  new G x -> wf_exp G (typ i) A -> wf_exp G A M ->
  wf_sub G ((x,A)::G) (extend identity x M).
Proof.
  intros Hx HA HM. pose proof (ws_id _ (wf_exp_ctx _ _ _ HA)) as Hid.
  eapply ws_ext; eauto.
  eapply wf_exp_conv with (i := i); eauto using wf_type_sub, we_sym, we_id.
Qed.

Lemma wf_type_inst G x A B M i j :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ j) B ->
  wf_exp G A M -> wf_exp G (typ j) (inst B x M).
Proof. unfold inst; eauto using wf_type_sub, ws_inst. Qed.

Lemma wf_lookup_type G x A :
  wf_ctx G -> ctx_lookup x A G -> exists i, wf_exp G (typ i) A.
Proof.
  intros HG Hlookup. induction Hlookup.
  - inversion HG; subst. eauto using wf_type_sub, ws_weaken.
  - inversion HG; subst. edestruct IHHlookup as [j Hj]; eauto using wf_type_sub, ws_weaken.
Qed.

Lemma wf_natrec_inst G x B M i :
  new G x -> wf_exp ((x,nat_type)::G) (typ i) B -> wf_exp G nat_type M ->
  wf_exp G (typ i) (inst B x M).
Proof. intros; eapply wf_type_inst; eauto using wt_nat, wf_exp_ctx. Qed.

Lemma wf_eq_result_prefix G A x y q U V i :
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  let f := extend identity x U in
  let g := extend f y V in
  wf_sub G ((y,explicit A weaken)::(x,A)::G) g /\
  wf_exp_eq G (typ i) (explicit (explicit A weaken) f) A /\
  wf_exp ((y,explicit A weaken)::(x,A)::G) (typ i)
    (eq_ty (explicit A (compose weaken weaken)) (var x) (var y)) /\
  wf_exp_eq G (typ i)
    (explicit (eq_ty (explicit A (compose weaken weaken)) (var x) (var y)) g)
    (eq_ty A U V).
Proof.
  intros [Hx [Hy Hq]] HA HU HV. cbv zeta.
  pose proof (wf_exp_ctx _ _ _ HA) as HG.
  set (D := (x,A)::G) in *.
  set (E := (y,explicit A weaken)::D) in *.
  set (f := extend identity x U).
  set (g := extend f y V).
  assert (HD : wf_ctx D) by (eapply wc_cons; eauto).
  assert (HwD : wf_sub D G weaken) by now constructor.
  assert (HAw : wf_exp D (typ i) (explicit A weaken)) by eauto using wf_type_sub.
  assert (HE : wf_ctx E) by (eapply wc_cons; eauto).
  assert (HwE : wf_sub E D weaken) by now constructor.
  assert (Hid : wf_sub G G identity) by now constructor.
  assert (HUid : wf_exp G (explicit A identity) U) by
    (eapply wf_exp_conv with (A := A); eauto using wf_type_sub, we_sym, we_id).
  assert (Hf : wf_sub G D f) by eauto using ws_inst.
  assert (Hdropf : wf_sub_eq G G (compose weaken f) identity).
  { unfold f. eapply wse_drop; eauto. }
  assert (HVA : wf_exp_eq G (typ i) (explicit (explicit A weaken) f) A).
  { eapply we_trans.
    - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hf HwD HA).
    - eapply we_trans.
      + eapply wf_type_eq_sub; eauto using ws_comp, exp_eq_refl.
      + now apply we_id. }
  assert (HVf : wf_exp G (explicit (explicit A weaken) f) V).
  { eapply wf_exp_conv with (A := A); eauto using wf_type_sub, we_sym. }
  assert (Hg : wf_sub G E g) by (unfold g, E; eapply ws_ext; eauto).
  assert (Hdropg : wf_sub_eq G D (compose weaken g) f).
  { unfold g. eapply wse_drop; eauto. }
  set (Aww := explicit A (compose weaken weaken)).
  assert (Hxlook : ctx_lookup x (explicit A weaken) D) by (unfold D; constructor).
  assert (Hylook : ctx_lookup y (explicit (explicit A weaken) weaken) E)
    by (unfold E; constructor).
  assert (Hxy : x <> y).
  { intro Heq; subst y. apply Hy. unfold D, names; simpl; auto. }
  assert (HX : wf_exp E Aww (var x)).
  { eapply wf_exp_conv with (A := explicit (explicit A weaken) weaken).
    - apply wt_var; [exact HE | unfold E; now apply lookup_there].
    - eauto using wf_type_sub, ws_comp.
    - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ HwE HwD HA). }
  assert (HY : wf_exp E Aww (var y)).
  { eapply wf_exp_conv with (A := explicit (explicit A weaken) weaken).
    - eauto using wt_var.
    - eauto using wf_type_sub, ws_comp.
    - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ HwE HwD HA). }
  assert (HAww : wf_exp E (typ i) Aww) by eauto using wf_type_sub, ws_comp.
  assert (HAgg : wf_exp_eq G (typ i) (explicit (explicit (explicit A weaken) weaken) g) A).
  { eapply we_trans.
    - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hg HwE HAw).
    - eapply we_trans.
      + eapply wf_type_eq_sub; eauto using ws_comp, exp_eq_refl.
      + exact HVA. }
  assert (HAg : wf_exp_eq G (typ i) (explicit Aww g) A).
  { eapply we_trans; [|exact HAgg].
    eapply wf_type_eq_sub; eauto using sub_eq_refl, wf_type_comp. }
  assert (HXg : wf_exp_eq G A (explicit (var x) g) U).
  { eapply we_trans.
    - eapply wf_exp_eq_conv; [|exact HA|exact HVA].
      unfold g. eapply we_there; eauto.
    - eapply wf_exp_eq_conv.
      + unfold f. eapply we_here; eauto.
      + exact HA.
      + now apply we_id. }
  assert (HYg : wf_exp_eq G A (explicit (var y) g) V).
  { eapply wf_exp_eq_conv; [|exact HA|exact HVA].
    unfold g. eapply we_here; eauto. }
  assert (HQ : wf_exp_eq G (typ i) (explicit (eq_ty Aww (var x) (var y)) g) (eq_ty A U V)).
  { eapply we_trans.
    - exact (we_eq_sub _ _ _ _ _ _ _ Hg HAww HX HY).
    - eapply we_eq; [exact HAg | ..].
      + eapply wf_exp_eq_conv; [exact HXg | eauto using wf_type_sub | now apply we_sym].
      + eapply wf_exp_eq_conv; [exact HYg | eauto using wf_type_sub | now apply we_sym]. }
  repeat split; auto using wt_eq.
Qed.

Lemma wf_eq_result_substitution G A x y q U V P i :
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  wf_exp G (eq_ty A U V) P ->
  wf_sub G (eq_ctx G A x y q) (extend (extend (extend identity x U) y V) q P).
Proof.
  intros Hnew HA HU HV HP.
  destruct (wf_eq_result_prefix _ _ _ _ _ _ _ _ Hnew HA HU HV) as (Hg & _ & HQ' & HQ).
  set (E := (y,explicit A weaken)::(x,A)::G) in *.
  set (Q := eq_ty (explicit A (compose weaken weaken)) (var x) (var y)) in *.
  unfold eq_ctx; fold E Q.
  eapply ws_ext; [exact (proj2 (proj2 Hnew))|exact Hg|exact HQ'|].
  eapply wf_exp_conv; [exact HP|eapply wf_type_sub; eassumption|now apply we_sym].
Qed.

Lemma wf_eq_result G A x y q B U V P i j :
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  wf_exp (eq_ctx G A x y q) (typ j) B -> wf_exp G (eq_ty A U V) P ->
  wf_exp G (typ j) (eq_result B identity x y q U V P).
Proof.
  unfold eq_result. intros.
  eapply wf_type_sub; [eapply wf_eq_result_substitution; eassumption|eassumption].
Qed.

Lemma wf_exp_type G A M : wf_exp G A M -> exists i, wf_exp G (typ i) A.
Proof.
  apply (typing_exp_ind
    (fun _ _ => True) (fun _ _ _ => True)
    (fun G A _ _ => exists i, wf_exp G (typ i) A)
    (fun _ _ _ _ => True) (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True) (fun _ _ _ _ => True)); intros;
    try exact I;
    repeat match goal with H : exists _, _ |- _ => destruct H end;
    try solve [eauto 6 using wt_univ, wt_nat, wt_pi, wt_sigma, wt_eq, wf_pi_universes,
        wf_exp_ctx, wf_type_sub, wf_type_inst, wf_natrec_inst, wf_lookup_type, wt_fst].
  - eapply ex_intro. eapply wf_eq_result; [repeat split; eassumption | ..]; eassumption.
  - match goal with
    | HA : wf_exp ?G (typ ?i) ?A, HAB : alpha [] ?A ?B |- exists _, wf_exp ?G (typ _) ?B =>
        exists i; exact (wt_alpha G (typ i) (typ i) A B HA eq_refl HAB)
    end.
Qed.

(* Functionality of evaluation and readback. *)
Scheme eval_exp_induct := Induction for eval_exp Sort Prop
with eval_natrec_induct := Induction for eval_natrec Sort Prop
with eval_app_induct := Induction for eval_app Sort Prop
with eval_snd_induct := Induction for eval_snd Sort Prop
with eval_eqrec_induct := Induction for eval_eqrec Sort Prop
with eval_sub_induct := Induction for eval_sub Sort Prop.
Combined Scheme evaluation_ind from eval_exp_induct, eval_natrec_induct,
  eval_app_induct, eval_snd_induct, eval_eqrec_induct, eval_sub_induct.

Lemma eval_fst_unique m a b : eval_fst m a -> eval_fst m b -> a = b.
Proof. intros H H'; destruct H; inversion H'; reflexivity. Qed.

Lemma evaluation_unique :
  (forall M r m, eval_exp M r m -> forall m', eval_exp M r m' -> m = m') /\
  (forall x A Z p h K n r m, eval_natrec x A Z p h K n r m ->
    forall m', eval_natrec x A Z p h K n r m' -> m = m') /\
  (forall f a m, eval_app f a m -> forall m', eval_app f a m' -> m = m') /\
  (forall p m, eval_snd p m -> forall m', eval_snd p m' -> m = m') /\
  (forall a x y q B b R u v n r m, eval_eqrec a x y q B b R u v n r m ->
    forall m', eval_eqrec a x y q B b R u v n r m' -> m = m') /\
  (forall f r s, eval_sub f r s -> forall s', eval_sub f r s' -> s = s').
Proof.
  apply evaluation_ind; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat match goal with
    | H : forall y, ?P y -> ?x = y, E : ?P ?z |- _ =>
        tryif constr_eq x z then fail else
          let Heq := fresh in pose proof (H z E) as Heq; subst
    | H : eval_fst ?x ?a, E : eval_fst ?x ?b |- _ =>
        tryif constr_eq a b then fail else
          let Heq := fresh in pose proof (eval_fst_unique _ _ _ H E) as Heq; subst
    end;
    congruence.
Qed.

Lemma eval_exp_unique M r m m' : eval_exp M r m -> eval_exp M r m' -> m = m'.
Proof. exact (fun H => proj1 evaluation_unique M r m H m'). Qed.

Lemma eval_app_unique f a m m' : eval_app f a m -> eval_app f a m' -> m = m'.
Proof. exact (fun H => proj1 (proj2 (proj2 evaluation_unique)) f a m H m'). Qed.

Lemma eval_snd_unique p m m' : eval_snd p m -> eval_snd p m' -> m = m'.
Proof. exact (fun H => proj1 (proj2 (proj2 (proj2 evaluation_unique))) p m H m'). Qed.

Scheme read_nf_induct := Induction for read_nf Sort Prop
with read_ne_induct := Induction for read_ne Sort Prop
with read_typ_induct := Induction for read_typ Sort Prop.
Combined Scheme readback_ind from read_nf_induct, read_ne_induct, read_typ_induct.

Ltac subst_eval H H' lemma :=
  let Heq := fresh in pose proof (lemma _ _ _ _ H H') as Heq; subst.

Lemma readback_unique :
  (forall G d W, read_nf G d W -> forall W', read_nf G d W' -> W = W') /\
  (forall G d W, read_ne G d W -> forall W', read_ne G d W' -> W = W') /\
  (forall G d W, read_typ G d W -> forall W', read_typ G d W' -> W = W').
Proof.
  apply readback_ind; intros;
    match goal with H : _ |- _ => inversion H; subst; clear H end;
    repeat match goal with
    | H : eval_exp ?e ?r ?a, H' : eval_exp ?e ?r ?b |- _ =>
        tryif constr_eq a b then fail else subst_eval H H' eval_exp_unique
    | H : eval_app ?f ?a ?u, H' : eval_app ?f ?a ?v |- _ =>
        tryif constr_eq u v then fail else subst_eval H H' eval_app_unique
    | H : eval_fst ?m ?u, H' : eval_fst ?m ?v |- _ =>
        tryif constr_eq u v then fail else
          let Heq := fresh in pose proof (eval_fst_unique _ _ _ H H') as Heq; subst
    | H : eval_snd ?m ?u, H' : eval_snd ?m ?v |- _ =>
        tryif constr_eq u v then fail else
          let Heq := fresh in pose proof (eval_snd_unique _ _ _ H H') as Heq; subst
    | H : forall y, ?P y -> ?x = y, E : ?P ?z |- _ =>
        tryif constr_eq x z then fail else
          let Heq := fresh in pose proof (H z E) as Heq; subst
    end;
    reflexivity.
Qed.

(* Semantic types carry the relation on their values. Universe indices
   restrict which semantic type judgments may occur as elements. *)
Definition value_relation := domain -> domain -> Prop.

Definition neutral_relation n n' :=
  forall G, exists N, read_ne G n N /\ read_ne G n' N.

Definition neutral_values : value_relation :=
  fun m m' => exists a a' n n', m = d_neut a n /\ m' = d_neut a' n' /\ neutral_relation n n'.

Inductive natural_values : value_relation :=
| nv_zero : natural_values d_zero d_zero
| nv_succ m m' : natural_values m m' -> natural_values (d_succ m) (d_succ m')
| nv_neut m m' : neutral_values m m' -> natural_values m m'.

Definition function_values (R : value_relation) (S : domain -> domain -> value_relation) : value_relation :=
  fun f f' => forall u u', R u u' -> exists m m', eval_app f u m /\ eval_app f' u' m' /\ S u u' m m'.

Definition pair_values (R : value_relation) (S : domain -> domain -> value_relation) : value_relation :=
  fun f f' => exists u u' v v',
    eval_fst f u /\ eval_fst f' u' /\ R u u' /\
    eval_snd f v /\ eval_snd f' v' /\ S u u' v v'.

Inductive equality_values (R : value_relation) u v u' v' : value_relation :=
| ev_refl m m' : R m m' -> R u m' -> R v m' -> R m u' -> R m v' ->
    equality_values R u v u' v' (d_refl m) (d_refl m')
| ev_neut m m' : neutral_values m m' -> equality_values R u v u' v' m m'.

Definition related_relations (R S : value_relation) := forall m m', R m m' <-> S m m'.

Inductive semantic_type (lower : nat -> value_relation) (i : nat) :
  domain -> domain -> value_relation -> Prop :=
| st_univ j : j < i -> semantic_type lower i (d_univ j) (d_univ j) (lower j)
| st_nat : semantic_type lower i d_nat d_nat natural_values
| st_neut a a' n n' : neutral_relation n n' ->
    semantic_type lower i (d_neut a n) (d_neut a' n') neutral_values
| st_pi a a' r r' x x' B B' R S : semantic_type lower i a a' R ->
    (forall m m', R m m' -> exists b b' T,
      eval_exp B ((x,m)::r) b /\ eval_exp B' ((x',m')::r') b' /\
      semantic_type lower i b b' T /\ related_relations T (S m m')) ->
    semantic_type lower i (d_pi a r x B) (d_pi a' r' x' B') (function_values R S)
| st_sigma a a' r r' x x' B B' R S : semantic_type lower i a a' R ->
    (forall m m', R m m' -> exists b b' T,
      eval_exp B ((x,m)::r) b /\ eval_exp B' ((x',m')::r') b' /\
      semantic_type lower i b b' T /\ related_relations T (S m m')) ->
    semantic_type lower i (d_sigma a r x B) (d_sigma a' r' x' B') (pair_values R S)
| st_eq a a' u v u' v' R : semantic_type lower i a a' R -> R u u' -> R v v' ->
    semantic_type lower i (d_eq a u v) (d_eq a' u' v') (equality_values R u v u' v').

Fixpoint lower_universes i : nat -> value_relation :=
  match i with
  | 0 => fun _ _ _ => False
  | S k => fun j a a' =>
      if Nat.eqb j k then exists R, semantic_type (lower_universes k) k a a' R
      else lower_universes k j a a'
  end.

Definition type_at i := semantic_type (lower_universes i) i.

Lemma lower_universes_spec i j a a' : j < i ->
  (lower_universes i j a a' <-> exists R, type_at j a a' R).
Proof.
  induction i as [|k IH]; intros Hj; [lia|].
  simpl. destruct (Nat.eqb_spec j k); [now subst |]. apply IH. lia.
Qed.

Lemma neutral_value_intro a a' n n' : neutral_relation n n' ->
  neutral_values (d_neut a n) (d_neut a' n').
Proof. intro H; exists a, a', n, n'; auto. Qed.

Lemma neutral_var_related l : neutral_relation (d_var l) (d_var l).
Proof. intro G; eexists; split; constructor. Qed.

Lemma natural_values_readback m m' : natural_values m m' -> forall G,
  exists W, read_nf G (d_dom d_nat m) W /\ read_nf G (d_dom d_nat m') W.
Proof.
  intros H; induction H as [| m m' H IH | m m' H]; intros G.
  - exists nf_zero; split; constructor.
  - destruct (IH G) as (W & HW & HW').
    exists (nf_succ W); split; now constructor.
  - destruct H as (a & a' & n & n' & -> & -> & Hn).
    destruct (Hn G) as (N & HW & HW').
    exists (nf_neut N); split; now constructor.
Qed.

Definition types_read_together a a' :=
  forall G, exists W, read_typ G a W /\ read_typ G a' W.

Definition values_read_together a a' (R : value_relation) :=
  forall m m', R m m' -> forall G,
    exists W, read_nf G (d_dom a m) W /\ read_nf G (d_dom a' m') W.

Definition reflect_together a a' (R : value_relation) :=
  forall n n', neutral_relation n n' -> R (d_neut a n) (d_neut a' n').

Lemma semantic_type_readback lower i a a' R :
  (forall j, j < i -> forall b b', lower j b b' -> types_read_together b b') ->
  (forall j, j < i -> forall b b' n n', neutral_relation n n' ->
    lower j (d_neut b n) (d_neut b' n')) ->
  semantic_type lower i a a' R ->
  types_read_together a a' /\ values_read_together a a' R /\ reflect_together a a' R.
Proof.
  intros Huniv Hreflect. revert a a' R. fix IH 4.
  intros a a' R HT. destruct HT as
    [j Hj | | a a' n n' Hnn | a a' r r' x x' B B' R S HA HB
    | a a' r r' x x' B B' R S HA HB | a a' u v u' v' R HA HU HV];
    try (destruct (IH _ _ _ HA) as [HAt [HAv HAr]]);
    try (assert (IHB : forall m m', R m m' -> exists b b' T,
           eval_exp B ((x,m)::r) b /\ eval_exp B' ((x',m')::r') b' /\ semantic_type lower i b b' T /\
           (types_read_together b b' /\ values_read_together b b' T /\ reflect_together b b' T) /\
           related_relations T (S m m'))
         by (intros m m' Hm; destruct (HB _ _ Hm) as (b & b' & T & Eb & Eb' & HT & Hrel);
           exists b, b', T; exact (conj Eb (conj Eb' (conj HT (conj (IH _ _ _ HT) Hrel)))))).
  - repeat split.
    + intros G; exists (nf_typ j); split; constructor.
    + intros m m' Hm G. destruct (Huniv j Hj m m' Hm G) as (W & HW & HW').
      exists W; split; now constructor.
    + intros n n' Hn. eauto.
  - repeat split.
    + intros G; exists nf_nat; split; constructor.
    + exact natural_values_readback.
    + intros n n' Hn. apply nv_neut. now apply neutral_value_intro.
  - repeat split.
    + intros G. destruct (Hnn G) as (W & HW & HW').
      exists (nf_neut W); split; now constructor.
    + intros m m' (b & b' & k & k' & -> & -> & Hkk) G.
      destruct (Hkk G) as (W & HW & HW'). exists (nf_neut W); split; now constructor.
    + intros k k' Hkk. now apply neutral_value_intro.
  - repeat split.
    + intros G.
      destruct (HAt G) as (A & RA & RA').
      assert (HF : R (reflect_at a G) (reflect_at a' G)) by (apply HAr, neutral_var_related).
      destruct (IHB _ _ HF) as (b & b' & T & Eb & Eb' & HT & [HBt [HBv HBr]] & Hrel).
      destruct (HBt (under G)) as (W & RW & RW').
      exists (nf_pi A (fresh G) W); split; econstructor; eassumption.
    + intros f f' HF G.
      destruct (HAt G) as (A & RA & RA').
      assert (Hu : R (reflect_at a G) (reflect_at a' G)) by (apply HAr, neutral_var_related).
      destruct (IHB _ _ Hu) as (b & b' & T & Eb & Eb' & HT & [HBt [HBv HBr]] & Hrel).
      destruct (HF _ _ Hu) as (m & m' & E & E' & Hm).
      apply Hrel in Hm. destruct (HBv _ _ Hm (under G)) as (W & RW & RW').
      exists (nf_fn A (fresh G) W); split; econstructor; eassumption.
    + intros n n' Hn u u' Hu.
      destruct (IHB _ _ Hu) as (b & b' & T & Eb & Eb' & HT & [HBt [HBv HBr]] & Hrel).
      eexists _, _; split; [eapply ea_neut; exact Eb|].
      split; [eapply ea_neut; exact Eb'|].
      apply Hrel, HBr. intros G.
      destruct (Hn G) as (N & RN & RN').
      destruct (HAv _ _ Hu G) as (U & RU & RU').
      exists (ne_app N U); split; econstructor; eassumption.
  - repeat split.
    + intros G.
      destruct (HAt G) as (A & RA & RA').
      assert (Hu : R (reflect_at a G) (reflect_at a' G)) by (apply HAr, neutral_var_related).
      destruct (IHB _ _ Hu) as (b & b' & T & Eb & Eb' & HT & [HBt [HBv HBr]] & Hrel).
      destruct (HBt (under G)) as (W & RW & RW').
      exists (nf_sigma A (fresh G) W); split; econstructor; eassumption.
    + intros f f' (u & u' & v & v' & Fu & Fu' & Hu & Fv & Fv' & Hv) G.
      destruct (HAt G) as (A & RA & RA').
      assert (Hvar : R (reflect_at a G) (reflect_at a' G)) by (apply HAr, neutral_var_related).
      destruct (IHB _ _ Hvar) as (b & b' & T & Eb & Eb' & HT & [HBt [HBv HBr]] & Hrel).
      destruct (HBt (under G)) as (B0 & RB & RB').
      destruct (IHB _ _ Hu) as (c & c' & U & Ec & Ec' & HU & [HCt [HCv HCr]] & Hcrel).
      apply Hcrel in Hv.
      destruct (HAv _ _ Hu G) as (M & RM & RM').
      destruct (HCv _ _ Hv G) as (N & RN & RN').
      exists (nf_pair M A N (fresh G) B0); split; econstructor; eassumption.
    + intros n n' Hn.
      assert (Hu : R (d_neut a (d_fst n)) (d_neut a' (d_fst n'))).
      { apply HAr. intros G. destruct (Hn G) as (N & RN & RN').
        exists (ne_fst N); split; now constructor. }
      destruct (IHB _ _ Hu) as (b & b' & T & Eb & Eb' & HT & [HBt [HBv HBr]] & Hrel).
      eexists _, _, _, _; split; [apply ef_neut|].
      split; [apply ef_neut|]. split; [exact Hu|].
      split; [eapply es_neut; exact Eb|]. split; [eapply es_neut; exact Eb'|].
      apply Hrel, HBr. intros G.
      destruct (Hn G) as (N & RN & RN'). exists (ne_snd N); split; now constructor.
  - repeat split.
    + intros G. destruct (HAt G) as (A & RA & RA').
      destruct (HAv _ _ HU G) as (U & RU & RU').
      destruct (HAv _ _ HV G) as (V & RV & RV').
      exists (nf_eq A U V); split; econstructor; eassumption.
    + intros m m' Hm G. destruct Hm as [m m' Hm _ _ _ _ | m m' Hn].
      * destruct (HAt G) as (A & RA & RA'). destruct (HAv _ _ Hm G) as (M & RM & RM').
        exists (nf_refl A M); split; econstructor; eassumption.
      * destruct Hn as (b & b' & n & n' & -> & -> & Hn).
        destruct (Hn G) as (N & RN & RN'). exists (nf_neut N); split; now constructor.
    + intros n n' Hn. apply ev_neut. now apply neutral_value_intro.
Qed.

Lemma type_at_readback i a a' R : type_at i a a' R ->
  types_read_together a a' /\ values_read_together a a' R /\ reflect_together a a' R.
Proof.
  revert a a' R. induction i as [i IH] using lt_wf_ind; intros a a' R HT.
  eapply semantic_type_readback; [| |exact HT].
  - intros j Hj b b' HB.
    apply lower_universes_spec in HB; [|exact Hj].
    destruct HB as [T HT']. exact (proj1 (IH j Hj b b' T HT')).
  - intros j Hj b b' n n' Hn. apply lower_universes_spec; [exact Hj|].
    exists neutral_values. now apply st_neut.
Qed.

Record partial_equivalence (R : value_relation) : Prop := {
  value_sym : forall a b, R a b -> R b a;
  value_trans : forall a b c, R a b -> R b c -> R a c
}.

Lemma value_refl_l R a b : partial_equivalence R -> R a b -> R a a.
Proof. intros HP H; exact (value_trans R HP a b a H (value_sym R HP a b H)). Qed.

Lemma value_refl_r R a b : partial_equivalence R -> R a b -> R b b.
Proof. intros HP H; exact (value_trans R HP b a b (value_sym R HP a b H) H). Qed.

Lemma related_relations_sym R S : related_relations R S -> related_relations S R.
Proof. firstorder. Qed.

Lemma related_relations_trans R S T : related_relations R S -> related_relations S T ->
  related_relations R T.
Proof. intros H H' a b; now rewrite (H a b), (H' a b). Qed.

Lemma partial_equivalence_transfer R S : partial_equivalence R -> related_relations R S ->
  partial_equivalence S.
Proof.
  intros [Hs Ht] He; constructor; intros.
  - apply He, Hs, He; assumption.
  - apply He. eapply Ht; apply He; eassumption.
Qed.

Lemma neutral_relation_sym n n' : neutral_relation n n' -> neutral_relation n' n.
Proof. firstorder. Qed.

Lemma neutral_relation_trans n n' n'' : neutral_relation n n' -> neutral_relation n' n'' ->
  neutral_relation n n''.
Proof.
  intros H H' G. destruct (H G) as (N & Hn & Hm). destruct (H' G) as (N' & Hm' & Hk).
  assert (N = N') by (eapply (proj1 (proj2 readback_unique)); eassumption).
  subst N'. eauto.
Qed.

Lemma neutral_values_per : partial_equivalence neutral_values.
Proof.
  constructor.
  - intros a b (p & q & n & k & -> & -> & H).
    apply neutral_value_intro, neutral_relation_sym, H.
  - intros a b c (p & q & n & k & -> & -> & H) (q' & t & k' & l & EI & -> & H').
    inversion EI; subst q' k'. apply neutral_value_intro. eauto using neutral_relation_trans.
Qed.

Lemma natural_values_per : partial_equivalence natural_values.
Proof.
  constructor.
  - intros m m' H; induction H; eauto using natural_values.
    apply nv_neut. exact (value_sym _ neutral_values_per _ _ H).
  - intros a b c H; revert c. induction H; intros c H'; inversion H'; subst;
      try solve [eauto using natural_values |
        apply nv_neut; eapply (value_trans _ neutral_values_per); eassumption];
      unfold neutral_values in *;
      repeat match goal with Hn : exists _, _ |- _ => destruct Hn as (? & ? & ? & ? & ? & ? & ?) end;
      discriminate.
Qed.

Definition coherent_family (R : value_relation) (S : domain -> domain -> value_relation) :=
  (forall a b, R a b -> partial_equivalence (S a b)) /\
  (forall a b c, R a b -> R a c -> related_relations (S a b) (S a c)) /\
  (forall a b c, R a c -> R b c -> related_relations (S a c) (S b c)).

Lemma family_swap R S a b :
  partial_equivalence R -> coherent_family R S -> R a b ->
  related_relations (S a b) (S b a).
Proof.
  intros HR [_ [Hl Hr]] Hab.
  eapply related_relations_trans with (S := S a a).
  - apply Hl; [exact Hab | exact (value_refl_l _ _ _ HR Hab)].
  - apply Hr; [exact (value_refl_l _ _ _ HR Hab) | exact (value_sym _ HR _ _ Hab)].
Qed.

Lemma function_values_per R S :
  partial_equivalence R -> coherent_family R S -> partial_equivalence (function_values R S).
Proof.
  intros HP HC. pose proof HC as [Hper [Hleft Hright]]. constructor.
  - intros f f' HF a b Hab. pose proof (value_sym _ HP _ _ Hab) as Hba.
    destruct (HF _ _ Hba) as (m & m' & E & E' & H).
    exists m', m. split; [exact E'|]. split; [exact E|].
    apply (family_swap R S b a HP HC Hba).
    exact (value_sym _ (Hper _ _ Hba) _ _ H).
  - intros f f' f'' HF HF' a b Hab.
    pose proof (value_refl_r _ _ _ HP Hab) as Hbb.
    destruct (HF _ _ Hab) as (m & m' & E & E' & H).
    destruct (HF' _ _ Hbb) as (n & n' & F & F' & H').
    assert (m' = n) by eauto using eval_app_unique. subst n.
    exists m, n'. split; [exact E|]. split; [exact F'|].
    eapply (value_trans _ (Hper _ _ Hab)); [exact H|].
    exact (proj2 (Hright _ _ _ Hab Hbb _ _) H').
Qed.

Lemma pair_values_per R S :
  partial_equivalence R -> coherent_family R S -> partial_equivalence (pair_values R S).
Proof.
  intros HP HC. pose proof HC as [Hper [Hleft Hright]]. constructor.
  - intros f f' (a & b & m & m' & Ea & Eb & Hab & Em & Em' & Hm).
    exists b, a, m', m. repeat split; try assumption.
    + exact (value_sym _ HP _ _ Hab).
    + apply (family_swap _ _ _ _ HP HC Hab). exact (value_sym _ (Hper _ _ Hab) _ _ Hm).
  - intros f f' f'' (a & b & m & m' & Ea & Eb & Hab & Em & Em' & Hm)
      (b' & c & n' & n'' & Fb & Fc & Hbc & En' & En'' & Hn).
    assert (b = b') by eauto using eval_fst_unique. subst b'.
    assert (m' = n') by eauto using eval_snd_unique. subst n'.
    pose proof (value_trans _ HP _ _ _ Hab Hbc) as Hac.
    exists a, c, m, n''. repeat split; try assumption.
    eapply (value_trans _ (Hper _ _ Hac)).
    + exact (proj1 (Hleft _ _ _ Hab Hac _ _) Hm).
    + exact (proj1 (Hright _ _ _ Hbc Hac _ _) Hn).
Qed.

Lemma equality_values_per R u v u' v' : partial_equivalence R ->
  partial_equivalence (equality_values R u v u' v').
Proof.
  intros [Hsym Htrans]. constructor.
  - intros m n H; destruct H.
    + apply ev_refl; eauto.
    + apply ev_neut. eapply (value_sym _ neutral_values_per); eassumption.
  - intros m n k H H'. destruct H; inversion H'; subst;
      try solve [apply ev_refl; eauto | apply ev_neut; eapply (value_trans _ neutral_values_per); eassumption];
      unfold neutral_values in *;
      repeat match goal with Hn : exists _, _ |- _ => destruct Hn as (? & ? & ? & ? & ? & ? & ?) end;
      discriminate.
Qed.

Lemma function_values_compat R R' S S' : related_relations R R' ->
  (forall a b, R a b -> related_relations (S a b) (S' a b)) ->
  related_relations (function_values R S) (function_values R' S').
Proof.
  intros HR HS f f'; split; intros H a b Hab.
  - apply (HR a b) in Hab. destruct (H _ _ Hab) as (m & m' & E & E' & Hm).
    exists m, m'. split; [exact E|]. split; [exact E'|]. apply (HS a b Hab); exact Hm.
  - destruct (H a b (proj1 (HR _ _) Hab)) as (m & m' & E & E' & Hm).
    exists m, m'. split; [exact E|]. split; [exact E'|]. apply (HS a b Hab); exact Hm.
Qed.

Lemma pair_values_compat R R' S S' : related_relations R R' ->
  (forall a b, R a b -> related_relations (S a b) (S' a b)) ->
  related_relations (pair_values R S) (pair_values R' S').
Proof.
  intros HR HS f f'; split; intros (a & b & m & m' & Ea & Eb & Hab & Em & Em' & Hm);
    exists a, b, m, m'; repeat split; try assumption.
  - now apply HR.
  - now apply (HS _ _ Hab).
  - now apply HR.
  - apply (HS a b); [now apply HR|assumption].
Qed.

Lemma equality_values_compat R R' u v u' v' u0 v0 u0' v0' :
  partial_equivalence R -> related_relations R R' ->
  R u u0 -> R v v0 -> R u' u0' -> R v' v0' ->
  related_relations (equality_values R u v u' v') (equality_values R' u0 v0 u0' v0').
Proof.
  intros [Hsym Htrans] HR Hu Hv Hu' Hv' m m'; split; intro H; destruct H.
  - apply ev_refl; apply HR; eauto.
  - now apply ev_neut.
  - assert (RR : forall a b, R' a b -> R a b) by (intros a b; apply HR).
    apply ev_refl; eauto.
  - now apply ev_neut.
Qed.

Definition type_coherence lower i a a' (R : value_relation) :=
  partial_equivalence R /\
  (forall b S, semantic_type lower i a b S -> related_relations R S) /\
  (forall b S, semantic_type lower i b a' S -> related_relations R S).

Definition semantic_family lower i (F F' : domain -> domain -> Prop)
    (R : value_relation) (S : domain -> domain -> value_relation) :=
  forall u u', R u u' -> exists b b' T,
    F u b /\ F' u' b' /\ semantic_type lower i b b' T /\ related_relations T (S u u').

Definition coherent_types_in_family lower i (F F' : domain -> domain -> Prop)
    (R : value_relation) (S : domain -> domain -> value_relation) :=
  forall u u', R u u' -> exists b b' T,
    F u b /\ F' u' b' /\ semantic_type lower i b b' T /\
    type_coherence lower i b b' T /\ related_relations T (S u u').

Definition functional_eval (F : domain -> domain -> Prop) :=
  forall u a b, F u a -> F u b -> a = b.

Lemma closure_functional B r x : functional_eval (fun m b => eval_exp B ((x,m)::r) b).
Proof. intros m a b; apply eval_exp_unique. Qed.

Lemma compare_families_l lower i F F' F'' R R' S S' :
  functional_eval F -> coherent_types_in_family lower i F F' R S ->
  semantic_family lower i F F'' R' S' ->
  forall a b c, R a b -> R' a c -> related_relations (S a b) (S' a c).
Proof.
  intros Hdet H1 H2 a b c Hab Hac.
  destruct (H1 _ _ Hab) as (A & B & T & EA & EB & HT & [_ [HTl HTr]] & Hrel).
  destruct (H2 _ _ Hac) as (A' & C & T' & EA' & EC & HT' & Hrel').
  assert (A = A') by eauto. subst A'.
  eapply related_relations_trans; [apply related_relations_sym; exact Hrel|].
  eapply related_relations_trans; [exact (HTl _ _ HT')|exact Hrel'].
Qed.

Lemma compare_families_r lower i F F' F'' R R' S S' :
  functional_eval F -> coherent_types_in_family lower i F' F R S ->
  semantic_family lower i F'' F R' S' ->
  forall a b c, R a c -> R' b c -> related_relations (S a c) (S' b c).
Proof.
  intros Hdet H1 H2 a b c Hac Hbc.
  destruct (H1 _ _ Hac) as (A & C & T & EA & EC & HT & [_ [HTl HTr]] & Hrel).
  destruct (H2 _ _ Hbc) as (B & C' & T' & EB & EC' & HT' & Hrel').
  assert (C = C') by eauto. subst C'.
  eapply related_relations_trans; [apply related_relations_sym; exact Hrel|].
  eapply related_relations_trans; [exact (HTr _ _ HT')|exact Hrel'].
Qed.

Lemma coherent_types_give_coherent_family lower i F F' R S :
  functional_eval F -> functional_eval F' ->
  coherent_types_in_family lower i F F' R S -> coherent_family R S.
Proof.
  intros Hdet Hdet' H. split; [|split].
  - intros u u' Hu. destruct (H _ _ Hu) as (A & B & T & EA & EB & HT & [HP _] & Hrel).
    eapply partial_equivalence_transfer; eassumption.
  - intros a b c Hab Hac. eapply compare_families_l with (F'' := F');
      [exact Hdet | exact H | | exact Hab | exact Hac].
    intros u u' Hu. destruct (H _ _ Hu) as (A & B & T & EA & EB & HT & _ & Hrel).
    exists A, B, T; tauto.
  - intros a b c Hac Hbc. eapply compare_families_r with (F'' := F);
      [exact Hdet' | exact H | | exact Hac | exact Hbc].
    intros u u' Hu. destruct (H _ _ Hu) as (A & B & T & EA & EB & HT & _ & Hrel).
    exists A, B, T; tauto.
Qed.

Lemma semantic_type_coherence lower i a a' R :
  (forall j, j < i -> partial_equivalence (lower j)) ->
  semantic_type lower i a a' R -> type_coherence lower i a a' R.
Proof.
  intros HU. revert a a' R. fix IH 4.
  intros a a' R H. destruct H as
    [j Hj | | a a' n n' Hnn | a a' r r' x x' B B' R S HA HB
    | a a' r r' x x' B B' R S HA HB | a a' u v u' v' R HA Huu Hvv];
    try (pose proof (IH _ _ _ HA) as [HP [Hl Hr]]);
    try (assert (HC : coherent_types_in_family lower i
           (fun m b => eval_exp B ((x,m)::r) b) (fun m b => eval_exp B' ((x',m)::r') b) R S)
        by (intros m m' Hm; destruct (HB _ _ Hm) as (b & b' & T & Eb & Eb' & HT & Hrel);
            exists b, b', T; exact (conj Eb (conj Eb' (conj HT (conj (IH _ _ _ HT) Hrel)))))).
  - split; [now apply HU|]. split; intros b S H; inversion H; subst; intros p q; tauto.
  - split; [exact natural_values_per|]. split; intros b S H; inversion H; subst; intros p q; tauto.
  - split; [exact neutral_values_per|]. split; intros b S H; inversion H; subst; intros p q; tauto.
  - split.
    + apply function_values_per; [exact HP|].
      eapply coherent_types_give_coherent_family; [| |exact HC];
        intros m b b' E E'; eauto using eval_exp_unique.
    + split; intros b S0 H; inversion H; subst; apply function_values_compat.
      * eapply Hl; eassumption.
      * intros m m' Hm. exact (compare_families_l _ _ _ _ _ _ _ _ _ (closure_functional B r x)
          HC H7 m m' m' Hm (proj1 (Hl _ _ H6 m m') Hm)).
      * eapply Hr; eassumption.
      * intros m m' Hm. exact (compare_families_r _ _ _ _ _ _ _ _ _ (closure_functional B' r' x')
          HC H7 m m m' Hm (proj1 (Hr _ _ H6 m m') Hm)).
  - split.
    + apply pair_values_per; [exact HP|].
      eapply coherent_types_give_coherent_family; [| |exact HC];
        intros m b b' E E'; eauto using eval_exp_unique.
    + split; intros b S0 H; inversion H; subst; apply pair_values_compat.
      * eapply Hl; eassumption.
      * intros m m' Hm. exact (compare_families_l _ _ _ _ _ _ _ _ _ (closure_functional B r x)
          HC H7 m m' m' Hm (proj1 (Hl _ _ H6 m m') Hm)).
      * eapply Hr; eassumption.
      * intros m m' Hm. exact (compare_families_r _ _ _ _ _ _ _ _ _ (closure_functional B' r' x')
          HC H7 m m m' Hm (proj1 (Hr _ _ H6 m m') Hm)).
  - split; [now apply equality_values_per|].
    split; intros b S H; inversion H; subst; eapply equality_values_compat; [exact HP|..];
      assert (HE : related_relations R R0) by (solve [eapply Hl; eassumption | eapply Hr; eassumption]);
      try exact HE;
      destruct HP as [Hsym Htrans];
      assert (HR : forall a b, R0 a b -> R a b) by (intros c d; apply HE);
      eauto 6.
    now constructor.
Qed.

Lemma semantic_type_cumul L K i j a b R :
  i <= j -> (forall k, k < i -> related_relations (L k) (K k)) ->
  semantic_type L i a b R ->
  exists S, semantic_type K j a b S /\ related_relations R S.
Proof.
  intros Hij Hlk. revert a b R. fix IH 4.
  intros a b R H. destruct H as
    [k Hk | | a b n n' Hn | a b r r' x x' B B' R S HA HB
    | a b r r' x x' B B' R S HA HB | a b u v u' v' R HA Hu Hv];
    try (destruct (IH _ _ _ HA) as (R' & HA' & HR)).
  - exists (K k). split; [apply st_univ; lia|now apply Hlk].
  - exists natural_values. split; [apply st_nat|unfold related_relations; tauto].
  - exists neutral_values. split; [now apply st_neut|unfold related_relations; tauto].
  - exists (function_values R' S). split.
    + apply st_pi; [exact HA'|].
      intros m m' Hm. apply HR in Hm.
      destruct (HB _ _ Hm) as (b1 & b2 & T & E & E' & HT & Hrel).
      destruct (IH _ _ _ HT) as (T' & HT' & Hrel').
      exists b1, b2, T'. split; [exact E|]. split; [exact E'|]. split; [exact HT'|].
      eapply related_relations_trans; [now apply related_relations_sym|exact Hrel].
    + apply function_values_compat; [exact HR|intros; unfold related_relations; tauto].
  - exists (pair_values R' S). split.
    + apply st_sigma; [exact HA'|].
      intros m m' Hm. apply HR in Hm.
      destruct (HB _ _ Hm) as (b1 & b2 & T & E & E' & HT & Hrel).
      destruct (IH _ _ _ HT) as (T' & HT' & Hrel').
      exists b1, b2, T'. split; [exact E|]. split; [exact E'|]. split; [exact HT'|].
      eapply related_relations_trans; [now apply related_relations_sym|exact Hrel].
    + apply pair_values_compat; [exact HR|intros; unfold related_relations; tauto].
  - exists (equality_values R' u v u' v'); split.
    + apply st_eq; [exact HA'|now apply HR|now apply HR].
    + intros m m'; split; intros H; destruct H; eauto using equality_values;
        apply ev_refl; apply HR; assumption.
Qed.

Lemma type_at_cumul i j a b R :
  i <= j -> type_at i a b R -> exists S, type_at j a b S /\ related_relations R S.
Proof.
  intros Hij H; eapply semantic_type_cumul; [exact Hij | |exact H].
  intros k Hk c d. rewrite !lower_universes_spec by lia. reflexivity.
Qed.

Lemma semantic_type_reverse L i a b R :
  (forall k, k < i -> partial_equivalence (L k)) -> semantic_type L i a b R ->
  exists T, semantic_type L i b a T /\ related_relations R T.
Proof.
  intros HU. revert a b R. fix IH 4.
  intros a b R H. destruct H as
    [k Hk | | a b n n' Hn | a b r r' x x' B B' R S HA HB
    | a b r r' x x' B B' R S HA HB | a b u v u' v' R HA Hu Hv];
    try (destruct (IH _ _ _ HA) as (R' & HA' & HR);
         destruct (semantic_type_coherence _ _ _ _ _ HU HA) as [HP _]);
    try (assert (HC : coherent_family R S)
         by (eapply coherent_types_give_coherent_family;
             [apply (closure_functional B r x) | apply (closure_functional B' r' x') |];
             intros m m' Hm; destruct (HB _ _ Hm) as (c & d & V & E & E' & HT & Hrel);
             exists c, d, V;
             exact (conj E (conj E' (conj HT (conj (semantic_type_coherence _ _ _ _ _ HU HT) Hrel)))))).
  - exists (L k); split; [now apply st_univ|unfold related_relations; tauto].
  - exists natural_values; split; [apply st_nat|unfold related_relations; tauto].
  - exists neutral_values; split; [apply st_neut; now apply neutral_relation_sym|unfold related_relations; tauto].
  - exists (function_values R' (fun m m' => S m' m)); split.
    + apply st_pi; [exact HA'|].
      intros m m' Hm. apply HR in Hm. apply (value_sym _ HP) in Hm.
      destruct (HB _ _ Hm) as (c & d & V & E & E' & HT & Hrel).
      destruct (IH _ _ _ HT) as (V' & HT' & Hrel').
      exists d, c, V'. split; [exact E'|]. split; [exact E|]. split; [exact HT'|].
      eapply related_relations_trans; [now apply related_relations_sym|exact Hrel].
    + apply function_values_compat; [exact HR|]. intros m m' Hm. exact (family_swap _ _ _ _ HP HC Hm).
  - exists (pair_values R' (fun m m' => S m' m)); split.
    + apply st_sigma; [exact HA'|].
      intros m m' Hm. apply HR in Hm. apply (value_sym _ HP) in Hm.
      destruct (HB _ _ Hm) as (c & d & V & E & E' & HT & Hrel).
      destruct (IH _ _ _ HT) as (V' & HT' & Hrel').
      exists d, c, V'. split; [exact E'|]. split; [exact E|]. split; [exact HT'|].
      eapply related_relations_trans; [now apply related_relations_sym|exact Hrel].
    + apply pair_values_compat; [exact HR|]. intros m m' Hm. exact (family_swap _ _ _ _ HP HC Hm).
  - exists (equality_values R' u' v' u v); split.
    + apply st_eq; [exact HA'|apply HR; now apply (value_sym _ HP)|apply HR; now apply (value_sym _ HP)].
    + apply equality_values_compat; try assumption; now apply (value_sym _ HP).
Qed.

Lemma semantic_type_chain L i a b R :
  (forall k, k < i -> partial_equivalence (L k)) -> semantic_type L i a b R ->
  forall c S, semantic_type L i b c S ->
  exists T, semantic_type L i a c T /\ related_relations R T.
Proof.
  intros HU. revert a b R. fix IH 4.
  intros a b R H c T HT. destruct H as
    [k Hk | | a b n n' Hn | a b r r' x x' B B' R S HA HB
    | a b r r' x x' B B' R S HA HB | a b u v u' v' R HA Hu Hv]; inversion HT; subst.
  - exists (L k); split; [now apply st_univ|unfold related_relations; tauto].
  - exists natural_values; split; [apply st_nat|unfold related_relations; tauto].
  - exists neutral_values; split; [apply st_neut; eauto using neutral_relation_trans|unfold related_relations; tauto].
  - destruct (IH _ _ _ HA _ _ H5) as (R' & HA' & HR).
    destruct (semantic_type_coherence _ _ _ _ _ HU HA) as [HP [_ Hcompat]].
    assert (HR0 : related_relations R R0).
    { destruct (semantic_type_reverse _ _ _ _ _ HU H5) as (V & HV & HE).
      eapply related_relations_trans; [exact (Hcompat _ _ HV)|now apply related_relations_sym]. }
    exists (function_values R' S). split.
    + apply st_pi; [exact HA'|]. intros m m' Hm. apply HR in Hm.
      pose proof (proj1 (HR0 _ _) (value_refl_r _ _ _ HP Hm)) as Hm'.
      destruct (HB _ _ Hm) as (e1 & e2 & V & E1 & E2 & HV & HE).
      destruct (H6 _ _ Hm') as (f2 & f3 & W & F2 & F3 & HW & _).
      assert (e2 = f2) by eauto using eval_exp_unique. subst f2.
      destruct (IH _ _ _ HV _ _ HW) as (U & HU' & HE').
      exists e1, f3, U. split; [exact E1|]. split; [exact F3|]. split; [exact HU'|].
      eapply related_relations_trans; [now apply related_relations_sym|exact HE].
    + apply function_values_compat; [exact HR|intros; unfold related_relations; tauto].
  - destruct (IH _ _ _ HA _ _ H5) as (R' & HA' & HR).
    destruct (semantic_type_coherence _ _ _ _ _ HU HA) as [HP [_ Hcompat]].
    assert (HR0 : related_relations R R0).
    { destruct (semantic_type_reverse _ _ _ _ _ HU H5) as (V & HV & HE).
      eapply related_relations_trans; [exact (Hcompat _ _ HV)|now apply related_relations_sym]. }
    exists (pair_values R' S). split.
    + apply st_sigma; [exact HA'|]. intros m m' Hm. apply HR in Hm.
      pose proof (proj1 (HR0 _ _) (value_refl_r _ _ _ HP Hm)) as Hm'.
      destruct (HB _ _ Hm) as (e1 & e2 & V & E1 & E2 & HV & HE).
      destruct (H6 _ _ Hm') as (f2 & f3 & W & F2 & F3 & HW & _).
      assert (e2 = f2) by eauto using eval_exp_unique. subst f2.
      destruct (IH _ _ _ HV _ _ HW) as (U & HU' & HE').
      exists e1, f3, U. split; [exact E1|]. split; [exact F3|]. split; [exact HU'|].
      eapply related_relations_trans; [now apply related_relations_sym|exact HE].
    + apply pair_values_compat; [exact HR|intros; unfold related_relations; tauto].
  - match goal with H2 : semantic_type _ _ b ?c ?R0 |- _ =>
      destruct (IH _ _ _ HA _ _ H2) as (R' & HA' & HR);
      destruct (semantic_type_coherence _ _ _ _ _ HU HA) as [HP [_ Hcompat]];
      assert (HR0 : related_relations R R0) by
        (destruct (semantic_type_reverse _ _ _ _ _ HU H2) as (V & HV & HE);
         eapply related_relations_trans; [exact (Hcompat _ _ HV)|now apply related_relations_sym])
    end.
    eexists (equality_values R' u v _ _). split.
    + apply st_eq; [exact HA'|apply HR; eapply (value_trans _ HP); [exact Hu|now apply HR0] |
        apply HR; eapply (value_trans _ HP); [exact Hv|now apply HR0]].
    + apply equality_values_compat; try assumption;
        try (eapply value_refl_l; [exact HP | first [exact Hu | exact Hv]]); now apply HR0.
Qed.

Lemma type_universe_per i : partial_equivalence (fun a b => exists R, type_at i a b R).
Proof.
  induction i as [i IH] using lt_wf_ind.
  assert (HL : forall k, k < i -> partial_equivalence (lower_universes i k)).
  { intros k Hk. eapply partial_equivalence_transfer; [exact (IH k Hk)|].
    apply related_relations_sym. intros a b. now apply lower_universes_spec. }
  constructor.
  - intros a b [R HR]. destruct (semantic_type_reverse _ _ _ _ _ HL HR) as (S & HS & _). eauto.
  - intros a b c [R HR] [S HS]. destruct (semantic_type_chain _ _ _ _ _ HL HR _ _ HS) as (T & HT & _).
    eauto.
Qed.

Lemma lower_universes_per i k : k < i -> partial_equivalence (lower_universes i k).
Proof.
  intros Hk. eapply partial_equivalence_transfer; [exact (type_universe_per k)|].
  apply related_relations_sym. intros a b; now apply lower_universes_spec.
Qed.

Lemma type_at_coherence i a b R : type_at i a b R -> type_coherence (lower_universes i) i a b R.
Proof. eauto using semantic_type_coherence, lower_universes_per. Qed.

Lemma type_at_value_per i a b R : type_at i a b R -> partial_equivalence R.
Proof. intro HT. exact (proj1 (type_at_coherence _ _ _ _ HT)). Qed.

Lemma type_at_same_left i j a b c R S :
  type_at i a b R -> type_at j a c S -> related_relations R S.
Proof.
  intros H H'. destruct (type_at_cumul _ (Nat.max i j) _ _ _ (Nat.le_max_l _ _) H) as (T & HT & HRT).
  destruct (type_at_cumul _ (Nat.max i j) _ _ _ (Nat.le_max_r _ _) H') as (U & HU & HSU).
  destruct (type_at_coherence _ _ _ _ HT) as [_ [HL _]].
  eapply related_relations_trans; [exact HRT|].
  eapply related_relations_trans; [exact (HL _ _ HU) | now apply related_relations_sym].
Qed.

Lemma type_at_same_right i j a b c R S :
  type_at i a c R -> type_at j b c S -> related_relations R S.
Proof.
  intros H H'. destruct (type_at_cumul _ (Nat.max i j) _ _ _ (Nat.le_max_l _ _) H) as (T & HT & HRT).
  destruct (type_at_cumul _ (Nat.max i j) _ _ _ (Nat.le_max_r _ _) H') as (U & HU & HSU).
  destruct (type_at_coherence _ _ _ _ HT) as [_ [_ HR]].
  eapply related_relations_trans; [exact HRT|].
  eapply related_relations_trans; [exact (HR _ _ HU) | now apply related_relations_sym].
Qed.

Lemma type_at_universe i j : j < i ->
  type_at i (d_univ j) (d_univ j) (lower_universes i j).
Proof. apply st_univ. Qed.

Lemma type_at_universe_inv i j a a' R : type_at i (d_univ j) (d_univ j) R ->
  R a a' -> exists T, type_at j a a' T.
Proof.
  unfold type_at at 1. intros H; inversion H; subst. now apply lower_universes_spec.
Qed.

Lemma type_at_type_swap i a b R : type_at i a b R ->
  exists S, type_at i b a S /\ related_relations R S.
Proof. eauto using semantic_type_reverse, lower_universes_per. Qed.

Lemma type_at_type_chain i j a b c R S : type_at i a b R -> type_at j b c S ->
  exists T, type_at (Nat.max i j) a c T /\ related_relations R T.
Proof.
  intros H H'. destruct (type_at_cumul _ (Nat.max i j) _ _ _ (Nat.le_max_l _ _) H) as (U & HU & HRU).
  destruct (type_at_cumul _ (Nat.max i j) _ _ _ (Nat.le_max_r _ _) H') as (V & HV & HSV).
  destruct (semantic_type_chain _ _ _ _ _ (lower_universes_per _) HU _ _ HV) as (T & HT & HUT).
  exists T. split; [exact HT|eauto using related_relations_trans].
Qed.

(* Semantic validity in related environments. *)
Inductive environments_related : context -> env -> env -> Prop :=
| er_nil : environments_related [] [] []
| er_cons G r r' x A i a a' R m m' :
    environments_related G r r' -> eval_exp A r a -> eval_exp A r' a' ->
    type_at i a a' R -> R m m' ->
    environments_related ((x,A)::G) ((x,m)::r) ((x,m')::r').

Lemma environments_related_sym G r r' : environments_related G r r' -> environments_related G r' r.
Proof.
  intros H; induction H as [| G r r' x A i a a' R m m' H IH EA EA' HT Hm].
  - constructor.
  - destruct (type_at_type_swap _ _ _ _ HT) as (S & HS & HRS).
    eapply er_cons; [exact IH | exact EA' | exact EA | exact HS |].
    apply HRS. exact (value_sym _ (type_at_value_per _ _ _ _ HT) _ _ Hm).
Qed.

Lemma environments_related_trans G r r' r'' : environments_related G r r' ->
  environments_related G r' r'' -> environments_related G r r''.
Proof.
  intros H; revert r''; induction H as [| G r r' x A i a a' R m m' H IH EA EA' HT Hm];
    intros s H'; inversion H'; subst; [constructor|].
  match goal with
  | H1 : eval_exp A r' ?b, H2 : eval_exp A ?s ?c, H3 : type_at ?j ?b ?c ?S,
      H4 : ?S m' ?n, H5 : environments_related G r' ?s |- _ =>
      assert (a' = b) by eauto using eval_exp_unique; subst b;
      destruct (type_at_type_chain _ _ _ _ _ _ _ HT H3) as (U & HU & HRU);
      eapply er_cons; [exact (IH _ H5) | exact EA | exact H2 | exact HU | apply HRU];
      eapply (value_trans _ (type_at_value_per _ _ _ _ HT)); [exact Hm|];
      eapply (type_at_same_right _ _ _ _ _ _ _ H3 HU) in H4; exact (proj2 (HRU _ _) H4)
  end.
Qed.

Lemma environments_related_refl G r r' : environments_related G r r' -> environments_related G r r.
Proof. eauto using environments_related_trans, environments_related_sym. Qed.

Definition related_evaluations r r' A M N :=
  exists a a' i R m n,
    eval_exp A r a /\ eval_exp A r' a' /\ type_at i a a' R /\
    eval_exp M r m /\ eval_exp N r' n /\ R m n.

Definition terms_valid G A M N := forall r r', environments_related G r r' -> related_evaluations r r' A M N.

Lemma valid_type_evaluations G A B i r r' : terms_valid G (typ i) A B -> environments_related G r r' ->
  exists a b R, eval_exp A r a /\ eval_exp B r' b /\ type_at i a b R.
Proof.
  intros H Hr. destruct (H r r' Hr) as (a & b & j & R & m & n & Ea & Eb & HT & Em & En & Hmn).
  inversion Ea; inversion Eb; subst. destruct (type_at_universe_inv _ _ _ _ _ HT Hmn) as [S HS].
  exists m, n, S; tauto.
Qed.

Definition related_evaluations_at i r r' A M N :=
  exists a a' R m n,
    eval_exp A r a /\ eval_exp A r' a' /\ type_at i a a' R /\
    eval_exp M r m /\ eval_exp N r' n /\ R m n.

Definition terms_valid_at i G A M N := forall r r',
  environments_related G r r' -> related_evaluations_at i r r' A M N.

Lemma valid_at_to_valid i G A M N : terms_valid_at i G A M N -> terms_valid G A M N.
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  exists a, a', i, R, m, n. tauto.
Qed.

Lemma valid_at_cumul i j G A M N : i <= j -> terms_valid_at i G A M N -> terms_valid_at j G A M N.
Proof.
  intros Hij H r r' Hr. destruct (H _ _ Hr) as (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  destruct (type_at_cumul _ _ _ _ _ Hij HT) as (T & HT' & Hrel).
  exists a, a', T, m, n. apply Hrel in Hmn. tauto.
Qed.

Lemma make_valid_universe G A B i :
  (forall r r', environments_related G r r' ->
    exists a b R, eval_exp A r a /\ eval_exp B r' b /\ type_at i a b R) ->
  terms_valid_at (S i) G (typ i) A B.
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (a & b & R & Ea & Eb & HT).
  exists (d_univ i), (d_univ i), (lower_universes (S i) i), a, b.
  split; [constructor|]. split; [constructor|].
  split; [apply type_at_universe; lia|].
  split; [exact Ea|]. split; [exact Eb|].
  apply lower_universes_spec; [lia|eauto].
Qed.

Lemma valid_at_sym i G A M N : terms_valid_at i G A M N -> terms_valid_at i G A N M.
Proof.
  intros H r r' Hr.
  destruct (H _ _ (environments_related_sym _ _ _ Hr)) as
    (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  destruct (type_at_type_swap _ _ _ _ HT) as (T & HT' & Hrel).
  exists a', a, T, n, m. apply (value_sym _ (type_at_value_per _ _ _ _ HT)) in Hmn.
  apply Hrel in Hmn. tauto.
Qed.

Lemma valid_at_trans i j G A M N O : terms_valid_at i G A M N -> terms_valid_at j G A N O ->
  terms_valid_at i G A M O.
Proof.
  intros H H' r r' Hr.
  destruct (H _ _ Hr) as (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  pose proof (environments_related_refl _ _ _ (environments_related_sym _ _ _ Hr)) as Hrr.
  destruct (H' _ _ Hrr) as (b & b' & S & n' & o & Eb & Eb' & HT' & En' & Eo & Hno).
  assert (n = n') by eauto using eval_exp_unique. subst n'.
  assert (a' = b) by eauto using eval_exp_unique. subst b.
  assert (a' = b') by eauto using eval_exp_unique. subst b'.
  exists a, a', R, m, o. split; [exact Ea|]. split; [exact Ea'|].
  split; [exact HT|]. split; [exact Em|]. split; [exact Eo|].
  eapply (value_trans _ (type_at_value_per _ _ _ _ HT)); [exact Hmn|].
  exact (proj2 (type_at_same_right _ _ _ _ _ _ _ HT HT' _ _) Hno).
Qed.

Lemma valid_at_univ G i : terms_valid_at (S (S i)) G (typ (S i)) (typ i) (typ i).
Proof.
  apply make_valid_universe. intros r r' Hr.
  exists (d_univ i), (d_univ i), (lower_universes (S i) i).
  split; [constructor|]. split; [constructor|]. apply type_at_universe; lia.
Qed.

Lemma valid_at_nat G : terms_valid_at 1 G (typ 0) nat_type nat_type.
Proof.
  apply make_valid_universe. intros r r' Hr. exists d_nat, d_nat, natural_values.
  repeat split; constructor.
Qed.

Lemma valid_at_zero G : terms_valid_at 0 G nat_type zero zero.
Proof.
  intros r r' Hr. exists d_nat, d_nat, natural_values, d_zero, d_zero.
  repeat split; constructor.
Qed.

Lemma valid_at_succ i G M N : terms_valid_at i G nat_type M N ->
  terms_valid_at i G nat_type (succ M) (succ N).
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  inversion Ea; inversion Ea'; subst. inversion HT; subst.
  exists d_nat, d_nat, natural_values, (d_succ m), (d_succ n). repeat split; now constructor.
Qed.

Lemma valid_type_family G A A' B B' x i r r' :
  environments_related G r r' -> terms_valid G (typ i) A A -> terms_valid G (typ i) A A' ->
  terms_valid ((x,A)::G) (typ i) B B' ->
  exists a a' R S, eval_exp A r a /\ eval_exp A' r' a' /\ type_at i a a' R /\
    semantic_family (lower_universes i) i (fun m b => eval_exp B ((x,m)::r) b)
      (fun m b => eval_exp B' ((x,m)::r') b) R S.
Proof.
  intros Henv HA HAA' HB.
  destruct (valid_type_evaluations _ _ _ _ _ _ HA Henv) as (a & b & T & Ea & Eb & HT).
  destruct (valid_type_evaluations _ _ _ _ _ _ HAA' Henv) as (c & a' & R & Ec & Ea' & HR).
  assert (a = c) by eauto using eval_exp_unique. subst c.
  exists a, a', R, (fun m m' v v' =>
    exists b b' V, eval_exp B ((x,m)::r) b /\ eval_exp B' ((x,m')::r') b' /\
      type_at i b b' V /\ V v v').
  split; [exact Ea|]. split; [exact Ea'|]. split; [exact HR|].
  intros m m' Hm.
  assert (Henv' : environments_related ((x,A)::G) ((x,m)::r) ((x,m')::r')).
  { eapply er_cons; [exact Henv | exact Ea | exact Eb | exact HT |].
    exact (proj2 (type_at_same_left _ _ _ _ _ _ _ HT HR _ _) Hm). }
  destruct (valid_type_evaluations _ _ _ _ _ _ HB Henv') as (d & d' & U & Ed & Ed' & HU).
  exists d, d', U. split; [exact Ed|]. split; [exact Ed'|]. split; [exact HU|].
  intros v v'; split.
  - intro H; exists d, d', U; tauto.
  - intros (e & e' & V & Ee & Ee' & HV & Hvv).
    assert (d = e) by eauto using eval_exp_unique. subst e.
    exact (proj2 (type_at_same_left _ _ _ _ _ _ _ HU HV _ _) Hvv).
Qed.

Lemma valid_at_pi G A A' x B B' i : terms_valid G (typ i) A A ->
  terms_valid G (typ i) A A' -> terms_valid ((x,A)::G) (typ i) B B' ->
  terms_valid_at (S i) G (typ i) (pi A x B) (pi A' x B').
Proof.
  intros HA HAA' HB. apply make_valid_universe. intros r r' Hr.
  destruct (valid_type_family _ _ _ _ _ _ _ _ _ Hr HA HAA' HB) as (a & a' & R & S & Ea & Ea' & HR & HS).
  exists (d_pi a r x B), (d_pi a' r' x B'), (function_values R S).
  split; [now constructor|]. split; [now constructor|].
  now apply st_pi.
Qed.

Lemma valid_at_sigma G A A' x B B' i : terms_valid G (typ i) A A ->
  terms_valid G (typ i) A A' -> terms_valid ((x,A)::G) (typ i) B B' ->
  terms_valid_at (S i) G (typ i) (sigma A x B) (sigma A' x B').
Proof.
  intros HA HAA' HB. apply make_valid_universe. intros r r' Hr.
  destruct (valid_type_family _ _ _ _ _ _ _ _ _ Hr HA HAA' HB) as (a & a' & R & S & Ea & Ea' & HR & HS).
  exists (d_sigma a r x B), (d_sigma a' r' x B'), (pair_values R S).
  split; [now constructor|]. split; [now constructor|].
  now apply st_sigma.
Qed.

Definition substitutions_valid G D f g := forall r r', environments_related G r r' ->
  exists s s', eval_sub f r s /\ eval_sub g r' s' /\ environments_related D s s'.

Lemma substitutions_valid_id G : substitutions_valid G G identity identity.
Proof. intros r r' H; exists r, r'; repeat split; try constructor; exact H. Qed.

Lemma substitutions_valid_weaken G x A : substitutions_valid ((x,A)::G) G weaken weaken.
Proof.
  intros r r' H. inversion H; subst.
  match goal with Hs : environments_related G ?s ?s' |- _ => exists s, s' end.
  split; [constructor|]. split; [constructor|]. assumption.
Qed.

Lemma substitutions_valid_comp G D E f f' g g' : substitutions_valid G D g g' ->
  substitutions_valid D E f f' -> substitutions_valid G E (compose f g) (compose f' g').
Proof.
  intros HG HF r r' H.
  destruct (HG _ _ H) as (rg & rg' & Eg & Eg' & Hrg).
  destruct (HF _ _ Hrg) as (rf & rf' & Ef & Ef' & Hrf).
  exists rf, rf'. split; [eapply es_comp; eassumption|]. split; [eapply es_comp; eassumption|].
  exact Hrf.
Qed.

Lemma substitutions_valid_ext G D f f' x A M N i : substitutions_valid G D f f' ->
  terms_valid D (typ i) A A -> terms_valid G (explicit A f) M N ->
  substitutions_valid G ((x,A)::D) (extend f x M) (extend f' x N).
Proof.
  intros Hsub HA Hm r r' Henv.
  destruct (Hsub _ _ Henv) as (s & s' & Es & Es' & Hss).
  destruct (valid_type_evaluations _ _ _ _ _ _ HA Hss) as (a & a' & P & Ea & Ea' & HT).
  destruct (Hm _ _ Henv) as (b & b' & j & R & m & n & Eb & Eb' & HU & Em & En & Hmn).
  assert (b = a) by (eapply eval_exp_unique; [exact Eb|econstructor; eassumption]). subst b.
  exists ((x,m)::s), ((x,n)::s'). split; [now constructor|]. split; [now constructor|].
  eapply er_cons; [exact Hss | exact Ea | exact Ea' | exact HT |].
  exact (proj1 (type_at_same_left _ _ _ _ _ _ _ HU HT _ _) Hmn).
Qed.

Lemma valid_at_sub G D f f' A M N i : substitutions_valid G D f f' ->
  terms_valid_at i D A M N ->
  terms_valid_at i G (explicit A f) (explicit M f) (explicit N f').
Proof.
  intros Hsub H r r' Henv.
  destruct (Hsub _ _ Henv) as (s & s' & Es & Es' & Hss).
  destruct (H _ _ Hss) as (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  destruct (Hsub _ _ (environments_related_refl _ _ _ (environments_related_sym _ _ _ Henv)))
    as (t & t' & Et & Et' & Htt).
  destruct (H _ _ Htt) as (b & b' & S & u & v & Eb & Eb' & HS & Eu & Ev & Huv).
  assert (t' = s').
  { eapply (proj2 (proj2 (proj2 (proj2 (proj2 evaluation_unique))))); eassumption. }
  subst t'. assert (b' = a') by eauto using eval_exp_unique. subst b'.
  destruct (type_at_type_swap _ _ _ _ HS) as (S' & HS' & Hrel).
  assert (Hmax : Nat.max i i = i) by lia.
  destruct (type_at_type_chain _ _ _ _ _ _ _ HT HS') as (U & HU & HRU). rewrite Hmax in HU.
  exists a, b, U, m, n. repeat split; try assumption; try (eapply ee_sub; eassumption).
  now apply HRU.
Qed.

Lemma valid_at_lookup G A x : ctx_lookup x A G -> terms_valid G A (var x) (var x).
Proof.
  intro H; induction H as [x A G | x y A B G Hxy Hlookup IH]; intros r r' Hr; inversion Hr; subst.
  - match goal with H : type_at ?i ?a ?a' ?R, Hm : ?R ?m ?m' |- _ =>
      exists a, a', i, R, m, m'; repeat split; try assumption;
        first [eapply ee_sub; [constructor|eassumption] | apply ee_var; simpl; now rewrite Nat.eqb_refl]
    end.
  - multimatch goal with H : environments_related _ ?s ?s' |- _ =>
      destruct (IH _ _ H) as (b & b' & j & S & n & n' & Eb & Eb' & HT & En & En' & Hn)
    end.
    inversion En; inversion En'; subst. apply Nat.eqb_neq in Hxy.
    exists b, b', j, S, n, n'; repeat split; try assumption;
      first [eapply ee_sub; [constructor|eassumption] | apply ee_var; simpl; now rewrite Hxy].
Qed.

Definition codomain_values i (F F' : domain -> domain -> Prop) : domain -> domain -> value_relation :=
  fun m m' v v' => exists b b' R, F m b /\ F' m' b' /\ type_at i b b' R /\ R v v'.

Lemma codomain_values_spec i F F' m m' b b' R : F m b -> F' m' b' -> type_at i b b' R ->
  functional_eval F -> related_relations R (codomain_values i F F' m m').
Proof.
  intros E E' HT Hd v v'; split.
  - intros H. exists b, b', R; tauto.
  - intros (c & c' & T & Ec & Ec' & HU & H).
    assert (b = c) by eauto. subst c.
    exact (proj2 (type_at_same_left _ _ _ _ _ _ _ HT HU _ _) H).
Qed.

Lemma valid_at_fn G A A' x B M N i j :
  terms_valid G (typ i) A A -> terms_valid_at j ((x,A)::G) B M N ->
  terms_valid_at (Nat.max i j) G (pi A x B) (fn A x M) (fn A' x N).
Proof.
  intros HA HB r r' Henv.
  destruct (valid_type_evaluations _ _ _ _ _ _ HA Henv) as (a & a' & R & Ea & Ea' & HR).
  set (k := Nat.max i j).
  destruct (type_at_cumul _ k _ _ _ (Nat.le_max_l i j) HR) as (T & HT & Hrel).
  pose proof (valid_at_cumul _ k _ _ _ _ (Nat.le_max_r i j) HB) as HB'.
  set (F := fun m b => eval_exp B ((x,m)::r) b).
  set (F' := fun m b => eval_exp B ((x,m)::r') b).
  set (S := codomain_values k F F').
  assert (Hbody : forall m m', T m m' ->
    related_evaluations_at k ((x,m)::r) ((x,m')::r') B M N).
  { intros m m' Hm. apply HB'. eapply er_cons; [exact Henv | exact Ea | exact Ea' | exact HT | exact Hm]. }
  exists (d_pi a r x B), (d_pi a' r' x B), (function_values T S), (d_fn r x M), (d_fn r' x N).
  split; [now constructor|]. split; [now constructor|].
  split.
  - apply st_pi; [exact HT|]. intros m m' Hm.
    destruct (Hbody _ _ Hm) as (b & b' & U & v & v' & Eb & Eb' & HU & Ev & Ev' & Hvv).
    exists b, b', U. split; [exact Eb|]. split; [exact Eb'|]. split; [exact HU|].
    eapply codomain_values_spec; [exact Eb | exact Eb' | exact HU | now apply closure_functional].
  - split; [constructor|]. split; [constructor|]. intros m m' Hm.
    destruct (Hbody _ _ Hm) as (b & b' & U & v & v' & Eb & Eb' & HU & Ev & Ev' & Hvv).
    exists v, v'. split; [now constructor|]. split; [now constructor|].
    exists b, b', U; tauto.
Qed.

Lemma valid_at_eq G A A' M M' N N' i : terms_valid G (typ i) A A' ->
  terms_valid G A M M' -> terms_valid G A N N' ->
  terms_valid_at (S i) G (typ i) (eq_ty A M N) (eq_ty A' M' N').
Proof.
  intros HA HM HN. apply make_valid_universe. intros r r' Henv.
  destruct (valid_type_evaluations _ _ _ _ _ _ HA Henv) as (a & a' & R & Ea & Ea' & HT).
  destruct (HM _ _ Henv) as (b & b' & j & S & m & m' & Eb & Eb' & HS & Em & Em' & Hm).
  destruct (HN _ _ Henv) as (c & c' & k & T & n & n' & Ec & Ec' & HU & En & En' & Hn).
  assert (a = b) by eauto using eval_exp_unique. subst b.
  assert (a = c) by eauto using eval_exp_unique. subst c.
  exists (d_eq a m n), (d_eq a' m' n'), (equality_values R m n m' n').
  split; [now constructor|]. split; [now constructor|].
  apply st_eq; [exact HT| |].
  - exact (proj1 (type_at_same_left _ _ _ _ _ _ _ HS HT _ _) Hm).
  - exact (proj1 (type_at_same_left _ _ _ _ _ _ _ HU HT _ _) Hn).
Qed.

Lemma valid_at_refl G A A' M N i j : terms_valid G (typ i) A A ->
  terms_valid_at j G A M N ->
  terms_valid_at i G (eq_ty A M M) (refl_tm A M) (refl_tm A' N).
Proof.
  intros HA HM r r' Henv.
  destruct (valid_type_evaluations _ _ _ _ _ _ HA Henv) as (a & a' & R & Ea & Ea' & HT).
  destruct (HM _ _ Henv) as (b & b' & S & m & n & Eb & Eb' & HS & Em & En & Hm).
  pose proof (environments_related_refl _ _ _ (environments_related_sym _ _ _ Henv)) as Henv'.
  destruct (HM _ _ Henv') as (c & c' & T & m' & n' & Ec & Ec' & HU & Em' & En' & Hm').
  assert (a = b) by eauto using eval_exp_unique. subst b.
  assert (a' = b') by eauto using eval_exp_unique. subst b'.
  assert (a' = c) by eauto using eval_exp_unique. subst c.
  assert (a' = c') by eauto using eval_exp_unique. subst c'.
  assert (n = n') by eauto using eval_exp_unique. subst n'.
  apply (type_at_same_left _ _ _ _ _ _ _ HS HT) in Hm.
  apply (type_at_same_right _ _ _ _ _ _ _ HU HT) in Hm'.
  destruct (type_at_value_per _ _ _ _ HT) as [Hsym Htrans].
  assert (R m m') by eauto.
  exists (d_eq a m m), (d_eq a' m' m'), (equality_values R m m m' m'), (d_refl m), (d_refl n).
  split; [now constructor|]. split; [now constructor|]. split; [now apply st_eq|].
  split; [now constructor|]. split; [now constructor|]. now apply ev_refl.
Qed.

Definition subtype_valid_at i j G A B := forall r r', environments_related G r r' ->
  exists a a' b b' R S,
    eval_exp A r a /\ eval_exp A r' a' /\ eval_exp B r b /\ eval_exp B r' b' /\
    type_at i a a' R /\ type_at j b b' S /\ (forall m n, R m n -> S m n).

Definition subtype_valid G A B := exists i j, subtype_valid_at i j G A B.

Lemma valid_at_subtyp i j k G A B M N : terms_valid_at i G A M N ->
  subtype_valid_at j k G A B -> terms_valid_at k G B M N.
Proof.
  intros H Hsub r r' Hr.
  destruct (H _ _ Hr) as (a & a' & R & m & n & Ea & Ea' & HR & Em & En & Hmn).
  destruct (Hsub _ _ Hr) as (b & b' & c & c' & T & S & Eb & Eb' & Ec & Ec' & HT & HS & Hinc).
  assert (a = b) by eauto using eval_exp_unique. subst b.
  exists c, c', S, m, n. split; [exact Ec|]. split; [exact Ec'|]. split; [exact HS|].
  split; [exact Em|]. split; [exact En|]. apply Hinc.
  exact (proj1 (type_at_same_left _ _ _ _ _ _ _ HR HT _ _) Hmn).
Qed.

Lemma subtype_valid_at_univ G i j : i < j -> subtype_valid_at (S i) (S j) G (typ i) (typ j).
Proof.
  intros Hij r r' Hr.
  exists (d_univ i), (d_univ i), (d_univ j), (d_univ j),
    (lower_universes (S i) i), (lower_universes (S j) j).
  repeat split; try constructor; try lia.
  intros m n H. apply lower_universes_spec in H; [|lia]. apply lower_universes_spec; [lia|].
  destruct H as (T & HT). destruct (type_at_cumul _ _ _ _ _ (Nat.lt_le_incl _ _ Hij) HT) as (S & HS & _).
  eauto.
Qed.

Lemma subtype_valid_at_eq G A B i : terms_valid G (typ i) A B -> terms_valid G (typ i) B B ->
  subtype_valid_at i i G A B.
Proof.
  intros H H' r r' Hr.
  destruct (valid_type_evaluations _ _ _ _ _ _ H Hr) as (a & b' & T & Ea & Eb' & HT).
  destruct (valid_type_evaluations _ _ _ _ _ _ H' Hr) as (b & c' & S & Eb & Ec' & HS).
  assert (b' = c') by eauto using eval_exp_unique. subst c'.
  pose proof (environments_related_refl _ _ _ (environments_related_sym _ _ _ Hr)) as Hrr.
  destruct (valid_type_evaluations _ _ _ _ _ _ H Hrr) as (a' & d' & U & Ea' & Ed' & HU).
  assert (b' = d') by eauto using eval_exp_unique. subst d'.
  destruct (type_at_type_swap _ _ _ _ HU) as (U' & HU' & Hrel).
  destruct (type_at_type_chain _ _ _ _ _ _ _ HT HU') as (R & HR & Hrel').
  rewrite Nat.max_id in HR.
  exists a, a', b, b', R, S. repeat split; try assumption.
  intros m n Hmn. apply Hrel' in Hmn.
  exact (proj1 (type_at_same_right _ _ _ _ _ _ _ HT HS _ _) Hmn).
Qed.

Lemma subtype_valid_at_trans G A B C i j k l : subtype_valid_at i j G A B ->
  subtype_valid_at k l G B C -> subtype_valid_at i l G A C.
Proof.
  intros H H' r r' Hr.
  destruct (H _ _ Hr) as (a & a' & b & b' & R & S & Ea & Ea' & Eb & Eb' & HR & HS & Hinc).
  destruct (H' _ _ Hr) as (d & d' & c & c' & T & U & Ed & Ed' & Ec & Ec' & HT & HU & Hinc').
  assert (d = b) by eauto using eval_exp_unique. subst d.
  exists a, a', c, c', R, U. repeat split; try assumption.
  intros m n Hmn. apply Hinc'. apply (type_at_same_left _ _ _ _ _ _ _ HS HT). now apply Hinc.
Qed.

Lemma subtype_valid_at_families G A A' x B B' i j k r r' :
  environments_related G r r' ->
  terms_valid G (typ i) A A -> terms_valid G (typ i) A' A' -> terms_valid G (typ i) A A' ->
  terms_valid ((x,A)::G) (typ i) B B -> terms_valid ((x,A')::G) (typ i) B' B' ->
  subtype_valid_at j k ((x,A')::G) B B' ->
  exists a a' c c' R T S U,
    eval_exp A r a /\ eval_exp A r' a' /\ eval_exp A' r c /\ eval_exp A' r' c' /\
    type_at i a a' R /\ type_at i c c' T /\ related_relations R T /\
    semantic_family (lower_universes i) i (fun m b => eval_exp B ((x,m)::r) b)
      (fun m b => eval_exp B ((x,m)::r') b) R S /\
    semantic_family (lower_universes i) i (fun m b => eval_exp B' ((x,m)::r) b)
      (fun m b => eval_exp B' ((x,m)::r') b) T U /\
    (forall m n v w, R m n -> S m n v w -> U m n v w).
Proof.
  intros Hr HA HA' HAA' HB HB' HBB'.
  destruct (valid_type_family _ _ _ _ _ _ _ _ _ Hr HA HA HB) as (a & a' & R & S & Ea & Ea' & HR & HS).
  destruct (valid_type_family _ _ _ _ _ _ _ _ _ Hr HA' HA' HB') as (c & c' & T & U & Ec & Ec' & HT & HU).
  destruct (valid_type_evaluations _ _ _ _ _ _ HAA' Hr) as (b & b' & V & Eb & Eb' & HV).
  assert (b = a) by eauto using eval_exp_unique. subst b.
  assert (b' = c') by eauto using eval_exp_unique. subst b'.
  assert (HRT : related_relations R T) by
    (eapply related_relations_trans; [exact (type_at_same_left _ _ _ _ _ _ _ HR HV)|
      exact (type_at_same_right _ _ _ _ _ _ _ HV HT)]).
  exists a, a', c, c', R, T, S, U.
  refine (conj Ea (conj Ea' (conj Ec (conj Ec' (conj HR (conj HT (conj HRT (conj HS (conj HU _))))))))).
  intros m n v w Hmn.
  pose proof (proj1 (HRT _ _) Hmn) as Hmn'.
  pose proof (er_cons _ _ _ x _ _ _ _ _ _ _ Hr Ec Ec' HT Hmn') as Henv.
  destruct (HBB' _ _ Henv) as (d & d' & e & e' & V' & W & Ed & Ed' & Ee & Ee' & HV' & HW & Hinc).
  destruct (HS _ _ Hmn) as (f & f' & Y & Ef & Ef' & HY & HYS).
  destruct (HU _ _ Hmn') as (g & g' & Z & Eg & Eg' & HZ & HZU).
  assert (d = f) by eauto using eval_exp_unique. subst f.
  assert (e = g) by eauto using eval_exp_unique. subst g.
  intro Hvw. apply HZU. apply (type_at_same_left _ _ _ _ _ _ _ HW HZ). apply Hinc.
  apply (type_at_same_left _ _ _ _ _ _ _ HY HV'). now apply HYS.
Qed.

Lemma subtype_valid_at_pi G A A' x B B' i j k :
  terms_valid G (typ i) A A -> terms_valid G (typ i) A' A' -> terms_valid G (typ i) A A' ->
  terms_valid ((x,A)::G) (typ i) B B -> terms_valid ((x,A')::G) (typ i) B' B' ->
  subtype_valid_at j k ((x,A')::G) B B' -> subtype_valid_at i i G (pi A x B) (pi A' x B').
Proof.
  intros HA HA' HAA' HB HB' HBB' r r' Hr.
  destruct (subtype_valid_at_families _ _ _ _ _ _ _ _ _ _ _ Hr HA HA' HAA' HB HB' HBB') as
    (a & a' & c & c' & R & T & S & U & Ea & Ea' & Ec & Ec' & HR & HT & HRT & HS & HU & Hinc).
  exists (d_pi a r x B), (d_pi a' r' x B), (d_pi c r x B'), (d_pi c' r' x B'),
    (function_values R S), (function_values T U).
  split; [now constructor|]. split; [now constructor|]. split; [now constructor|]. split; [now constructor|].
  split; [now apply st_pi|]. split; [now apply st_pi|].
  intros f f' H m n Hmn. apply HRT in Hmn.
  destruct (H _ _ Hmn) as (v & w & Ev & Ew & Hvw).
  exists v, w. repeat split; eauto.
Qed.

Lemma subtype_valid_at_sigma G A A' x B B' i j k :
  terms_valid G (typ i) A A -> terms_valid G (typ i) A' A' -> terms_valid G (typ i) A A' ->
  terms_valid ((x,A)::G) (typ i) B B -> terms_valid ((x,A')::G) (typ i) B' B' ->
  subtype_valid_at j k ((x,A')::G) B B' -> subtype_valid_at i i G (sigma A x B) (sigma A' x B').
Proof.
  intros HA HA' HAA' HB HB' HBB' r r' Hr.
  destruct (subtype_valid_at_families _ _ _ _ _ _ _ _ _ _ _ Hr HA HA' HAA' HB HB' HBB') as
    (a & a' & c & c' & R & T & S & U & Ea & Ea' & Ec & Ec' & HR & HT & HRT & HS & HU & Hinc).
  exists (d_sigma a r x B), (d_sigma a' r' x B), (d_sigma c r x B'), (d_sigma c' r' x B'),
    (pair_values R S), (pair_values T U).
  split; [now constructor|]. split; [now constructor|]. split; [now constructor|]. split; [now constructor|].
  split; [now apply st_sigma|]. split; [now apply st_sigma|].
  intros f f' (m & n & v & w & Em & En & Hmn & Ev & Ew & Hvw).
  exists m, n, v, w. repeat split; try assumption; [now apply HRT|eauto].
Qed.

Lemma type_at_pi_inv i a a' r r' x x' B B' T :
  type_at i (d_pi a r x B) (d_pi a' r' x' B') T ->
  exists R S, T = function_values R S /\ type_at i a a' R /\
    semantic_family (lower_universes i) i (fun m b => eval_exp B ((x,m)::r) b)
      (fun m b => eval_exp B' ((x',m)::r') b) R S.
Proof. unfold type_at at 1. intro H; inversion H; subst; eauto 10. Qed.

Lemma type_at_sigma_inv i a a' r r' x x' B B' T :
  type_at i (d_sigma a r x B) (d_sigma a' r' x' B') T ->
  exists R S, T = pair_values R S /\ type_at i a a' R /\
    semantic_family (lower_universes i) i (fun m b => eval_exp B ((x,m)::r) b)
      (fun m b => eval_exp B' ((x',m)::r') b) R S.
Proof. unfold type_at at 1. intro H; inversion H; subst; eauto 10. Qed.

Lemma eval_inst B x N r m b : eval_exp N r m -> eval_exp B ((x,m)::r) b ->
  eval_exp (inst B x N) r b.
Proof. unfold inst; intros; eapply ee_sub; [eapply es_ext; [constructor|eassumption]|eassumption]. Qed.

Lemma valid_at_app G A x B M M' N N' i j : terms_valid_at i G (pi A x B) M M' ->
  terms_valid_at j G A N N' -> terms_valid_at i G (inst B x N)
    (NamedSurface.app M N) (NamedSurface.app M' N').
Proof.
  intros HM HN r r' Hr.
  destruct (HM _ _ Hr) as (p & p' & T & m & m' & Ep & Ep' & HT & Em & Em' & Hm).
  inversion Ep as [ | | | | | | A0 x0 B0 r0 a Ea | | | | | | | | | | ];
    inversion Ep' as [ | | | | | | A1 x1 B1 r1 a' Ea' | | | | | | | | | | ]; subst.
  destruct (type_at_pi_inv _ _ _ _ _ _ _ _ _ _ HT) as (R & S & -> & HR & HS).
  destruct (HN _ _ Hr) as (c & c' & U & n & n' & Ec & Ec' & HU & En & En' & Hn).
  assert (c = a) by eauto using eval_exp_unique. subst c.
  apply (type_at_same_left _ _ _ _ _ _ _ HU HR) in Hn.
  destruct (Hm _ _ Hn) as (v & v' & E & E' & Hvv).
  destruct (HS _ _ Hn) as (b & b' & V & Eb & Eb' & HV & Hrel).
  apply Hrel in Hvv.
  pose proof (environments_related_refl _ _ _ (environments_related_sym _ _ _ Hr)) as Hrr.
  destruct (HN _ _ Hrr) as (d & d' & U' & n0 & n1 & Ed & Ed' & HU' & En0 & En1 & Hn0).
  assert (a' = d') by eauto using eval_exp_unique. subst d'.
  assert (n' = n1) by eauto using eval_exp_unique. subst n1.
  apply (type_at_same_right _ _ _ _ _ _ _ HU' HR) in Hn0.
  pose proof (type_at_value_per _ _ _ _ HR) as HP.
  assert (Hnn0 : R n n0) by (eapply (value_trans _ HP); [exact Hn|now apply (value_sym _ HP)]).
  destruct (HS _ _ Hnn0) as (c & c0 & W & EF & EF0 & HW & _).
  assert (b = c) by eauto using eval_exp_unique. subst c.
  exists b, c0, W, v, v'. split; [eapply eval_inst; eassumption|].
  split; [eapply eval_inst; eassumption|]. split; [exact HW|].
  split; [eapply ee_app; eassumption|]. split; [eapply ee_app; eassumption|].
  now apply (type_at_same_left _ _ _ _ _ _ _ HV HW).
Qed.

Lemma valid_at_fst G A x B M M' i : terms_valid_at i G (sigma A x B) M M' ->
  terms_valid_at i G A (fst_tm M) (fst_tm M').
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (p & p' & T & m & m' & Ep & Ep' & HT & Em & Em' & Hm).
  inversion Ep; inversion Ep'; subst.
  destruct (type_at_sigma_inv _ _ _ _ _ _ _ _ _ _ HT) as (R & S & -> & HR & HS).
  destruct Hm as (u & u' & v & v' & Eu & Eu' & Hu & Ev & Ev' & Hv).
  eexists _, _, R, u, u'. repeat split; try eassumption; eapply ee_fst; eassumption.
Qed.

Lemma valid_at_snd G A x B M M' i : terms_valid_at i G (sigma A x B) M M' ->
  terms_valid_at i G (inst B x (fst_tm M)) (snd_tm M) (snd_tm M').
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (p & p' & T & m & m' & Ep & Ep' & HT & Em & Em' & Hm).
  inversion Ep; inversion Ep'; subst.
  destruct (type_at_sigma_inv _ _ _ _ _ _ _ _ _ _ HT) as (R & S & HT0 & HR & HS).
  rewrite HT0 in Hm. destruct Hm as (u & u' & v & v' & Eu & Eu' & Hu & Ev & Ev' & Hv).
  destruct (HS _ _ Hu) as (b & b' & V & Eb & Eb' & HV & Hrel).
  apply Hrel in Hv.
  pose proof (environments_related_refl _ _ _ (environments_related_sym _ _ _ Hr)) as Hrr.
  destruct (H _ _ Hrr) as (q & q' & T' & m0 & m1 & Eq & Eq' & HT' & Em0 & Em1 & Hm0).
  assert (m' = m1) by eauto using eval_exp_unique. subst m1.
  match type of HT with type_at _ _ ?p' _ => assert (p' = q') by eauto using eval_exp_unique end.
  subst q'.
  apply (type_at_same_right _ _ _ _ _ _ _ HT' HT) in Hm0. rewrite HT0 in Hm0.
  destruct Hm0 as (u0 & u1 & v0 & v1 & Eu0 & Eu1 & Hu0 & Ev0 & Ev1 & Hv0).
  assert (u' = u1) by eauto using eval_fst_unique. subst u1.
  pose proof (type_at_value_per _ _ _ _ HR) as HP.
  assert (Huu0 : R u u0) by (eapply (value_trans _ HP); [exact Hu|now apply (value_sym _ HP)]).
  destruct (HS _ _ Huu0) as (c & c0 & W & Ec & Ec0 & HW & _).
  assert (b = c) by eauto using eval_exp_unique. subst c.
  exists b, c0, W, v, v'. split; [eapply eval_inst; [eapply ee_fst; eassumption|exact Eb]|].
  split; [eapply eval_inst; [eapply ee_fst; eassumption|exact Ec0]|]. split; [exact HW|].
  split; [eapply ee_snd; eassumption|]. split; [eapply ee_snd; eassumption|].
  now apply (type_at_same_left _ _ _ _ _ _ _ HV HW).
Qed.

(* Alpha-renaming of expressions, environments, and closures. *)
Definition matching_names (ns : scope) := map (fun x => (x,x)) ns.

Lemma same_var_matching_names r ns x y :
  same_var (r ++ matching_names ns) x y = same_var r x y.
Proof.
  induction r as [|[l r] rs IH]; simpl.
  - induction ns as [|k ns IH]; [reflexivity|]. simpl.
    destruct (Nat.eqb x k) eqn:Ex; [apply Nat.eqb_eq in Ex; subst; apply Nat.eqb_sym|].
    destruct (Nat.eqb y k) eqn:Ey; [apply Nat.eqb_eq in Ey; now subst|exact IH].
  - destruct (Nat.eqb x l); [reflexivity|]. destruct (Nat.eqb y r); congruence.
Qed.

Lemma paired_subject_matching_names s t rho ns : exists ns',
  paired_subject (rho ++ matching_names ns) s t = paired_subject rho s t ++ matching_names ns'.
Proof.
  revert t rho ns. induction s as [| | f IHf g IHg | f IHf x M];
    intros t rho ns; destruct t; simpl; try (exists []; reflexivity).
  - now exists ns.
  - destruct rho as [|p rho]; [exists (tl ns); now destruct ns | now exists ns].
  - destruct (IHg t2 rho ns) as (ns' & Hns). rewrite Hns. apply IHf.
  - destruct (IHf t rho ns) as (ns' & Hns). exists ns'. now rewrite Hns.
Qed.

Scheme exp_induct := Induction for exp Sort Prop
with sub_induct := Induction for sub Sort Prop.
Combined Scheme exp_sub_ind from exp_induct, sub_induct.

Ltac alpha_suffix :=
  match goal with
  | H : alpha ?rho ?s ?t, IH : forall _ _ _, alpha _ ?s _ -> _
      |- context [matching_names ?ns] => exact (IH t rho ns H)
  | H : alpha_sub ?rho ?s ?t, IH : forall _ _ _, alpha_sub _ ?s _ -> _
      |- context [matching_names ?ns] => exact (IH t rho ns H)
  end.

Lemma alpha_matching_names :
  (forall M N rho ns, alpha rho M N -> alpha (rho ++ matching_names ns) M N) /\
  (forall f g rho ns, alpha_sub rho f g -> alpha_sub (rho ++ matching_names ns) f g).
Proof.
  apply exp_sub_ind; intros;
    match goal with
    | H : alpha _ _ ?M |- _ => destruct M
    | H : alpha_sub _ _ ?s |- _ => destruct s
    end; cbn in *; try contradiction; try assumption;
    try (rewrite same_var_matching_names; assumption);
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try solve [repeat split; first [assumption | alpha_suffix]];
    match goal with |- context [paired_subject (?rho ++ matching_names ?ns) ?s ?t] =>
      destruct (paired_subject_matching_names s t rho ns) as (ns' & Hns); rewrite Hns
    end; split; alpha_suffix.
Qed.

Lemma paired_subject_diagonal ns s :
  paired_subject (matching_names ns) s s = matching_names (subject_scope ns s).
Proof.
  revert ns. induction s; intros ns; simpl; try (destruct ns; reflexivity);
    now rewrite ?IHs, ?IHs1, ?IHs2.
Qed.

Lemma alpha_reflexive :
  (forall M ns, alpha (matching_names ns) M M) /\
  (forall f ns, alpha_sub (matching_names ns) f f).
Proof.
  apply exp_sub_ind; intros; cbn;
    repeat rewrite paired_subject_diagonal;
    try solve [replace (matching_names ns) with ([] ++ matching_names ns) by reflexivity;
      rewrite same_var_matching_names; simpl; apply Nat.eqb_refl];
    repeat split; try reflexivity; try solve [eauto];
    match goal with IH : forall l, alpha (matching_names l) ?M ?M |- alpha _ ?M ?M =>
      first [exact (IH (_::ns)) | exact (IH (_::_::ns)) | exact (IH (_::_::_::ns))]
    end.
Qed.

Lemma exp_alpha_refl M : alpha [] M M.
Proof. exact (proj1 alpha_reflexive M []). Qed.

Lemma sub_alpha_refl s : alpha_sub [] s s.
Proof. exact (proj2 alpha_reflexive s []). Qed.

Inductive paired_environments (R : value_relation) : list (name * name) -> env -> env -> Prop :=
| paired_nil : paired_environments R [] [] []
| paired_cons rho r r' x y m n : R m n -> paired_environments R rho r r' ->
    paired_environments R ((x,y)::rho) ((x,m)::r) ((y,n)::r').

Lemma paired_environments_tail R rho r r' : paired_environments R rho r r' ->
  paired_environments R (tl rho) (tl r) (tl r').
Proof. intro H. destruct H; simpl; [constructor|assumption]. Qed.

Lemma paired_environments_lookup R rho r r' x y m : paired_environments R rho r r' ->
  same_var rho x y = true -> lookup_name x r = Some m ->
  exists n, lookup_name y r' = Some n /\ R m n.
Proof.
  intros H; induction H as [|rho r r' a b u v Huv Hr IH]; simpl; [discriminate|].
  destruct (Nat.eqb x a), (Nat.eqb y b); intros H Hm; try discriminate.
  - injection Hm as ->. eauto.
  - now apply IH.
Qed.

Inductive alpha_domain : value_relation :=
| ad_same m : alpha_domain m m
| ad_succ m n : alpha_domain m n -> alpha_domain (d_succ m) (d_succ n)
| ad_pi a a' r r' rho x x' B B' : alpha_domain a a' ->
    paired_environments alpha_domain rho r r' -> alpha ((x,x')::rho) B B' ->
    alpha_domain (d_pi a r x B) (d_pi a' r' x' B')
| ad_fn r r' rho x x' M N : paired_environments alpha_domain rho r r' -> alpha ((x,x')::rho) M N ->
    alpha_domain (d_fn r x M) (d_fn r' x' N)
| ad_sigma a a' r r' rho x x' B B' : alpha_domain a a' ->
    paired_environments alpha_domain rho r r' -> alpha ((x,x')::rho) B B' ->
    alpha_domain (d_sigma a r x B) (d_sigma a' r' x' B')
| ad_pair m m' n n' : alpha_domain m m' -> alpha_domain n n' ->
    alpha_domain (d_pair m n) (d_pair m' n')
| ad_eq a a' m m' n n' : alpha_domain a a' -> alpha_domain m m' -> alpha_domain n n' ->
    alpha_domain (d_eq a m n) (d_eq a' m' n')
| ad_refl m n : alpha_domain m n -> alpha_domain (d_refl m) (d_refl n)
| ad_neut a a' m n : alpha_domain a a' -> alpha_neutral m n ->
    alpha_domain (d_neut a m) (d_neut a' n)
with alpha_neutral : domain_ne -> domain_ne -> Prop :=
| an_same n : alpha_neutral n n
| an_app f f' a a' m m' : alpha_neutral f f' -> alpha_domain a a' -> alpha_domain m m' ->
    alpha_neutral (d_app f (d_dom a m)) (d_app f' (d_dom a' m'))
| an_fst n n' : alpha_neutral n n' -> alpha_neutral (d_fst n) (d_fst n')
| an_snd n n' : alpha_neutral n n' -> alpha_neutral (d_snd n) (d_snd n')
| an_natrec r r' rho x x' A A' z z' p p' h h' S S' n n' :
    paired_environments alpha_domain rho r r' -> alpha ((x,x')::rho) A A' ->
    alpha_domain z z' -> alpha ((h,h')::(p,p')::rho) S S' -> alpha_neutral n n' ->
    alpha_neutral (d_natrec r x A z p h S n) (d_natrec r' x' A' z' p' h' S' n')
| an_eqrec r r' rho a a' x x' y y' q q' B B' b b' BR BR' u u' v v' n n' :
    paired_environments alpha_domain rho r r' -> alpha_domain a a' ->
    alpha ((q,q')::(y,y')::(x,x')::rho) B B' -> alpha ((b,b')::rho) BR BR' ->
    alpha_domain u u' -> alpha_domain v v' -> alpha_neutral n n' ->
    alpha_neutral (d_eqrec r a x y q B b BR u v n) (d_eqrec r' a' x' y' q' B' b' BR' u' v' n').

Lemma alpha_environments_refl r : paired_environments alpha_domain (matching_names (map fst r)) r r.
Proof. induction r as [|[x v] r Hr]; simpl; constructor; [apply ad_same|exact Hr]. Qed.

Lemma alpha_domain_fn_inv r x M f : alpha_domain (d_fn r x M) f ->
  exists r' rho y N, f = d_fn r' y N /\ paired_environments alpha_domain rho r r' /\ alpha ((x,y)::rho) M N.
Proof.
  intro H; inversion H; subst.
  - exists r, (matching_names (map fst r)), x, M. repeat split;
      [apply alpha_environments_refl|exact (proj1 alpha_reflexive M (x::map fst r))].
  - eauto 10.
Qed.

Lemma alpha_domain_pi_inv a r x B f : alpha_domain (d_pi a r x B) f ->
  exists a' r' rho y B', f = d_pi a' r' y B' /\ alpha_domain a a' /\
    paired_environments alpha_domain rho r r' /\ alpha ((x,y)::rho) B B'.
Proof.
  intro H; inversion H; subst.
  - exists a, r, (matching_names (map fst r)), x, B. repeat split;
      [apply ad_same|apply alpha_environments_refl|exact (proj1 alpha_reflexive B (x::map fst r))].
  - eauto 10.
Qed.

Lemma alpha_domain_sigma_inv a r x B f : alpha_domain (d_sigma a r x B) f ->
  exists a' r' rho y B', f = d_sigma a' r' y B' /\ alpha_domain a a' /\
    paired_environments alpha_domain rho r r' /\ alpha ((x,y)::rho) B B'.
Proof.
  intro H; inversion H; subst.
  - exists a, r, (matching_names (map fst r)), x, B. repeat split;
      [apply ad_same|apply alpha_environments_refl|exact (proj1 alpha_reflexive B (x::map fst r))].
  - eauto 10.
Qed.

Lemma alpha_domain_neut_inv a m f : alpha_domain (d_neut a m) f ->
  exists a' m', f = d_neut a' m' /\ alpha_domain a a' /\ alpha_neutral m m'.
Proof. intro H; inversion H; subst; eauto 10 using ad_same, an_same. Qed.

Lemma alpha_eval_fst m f : eval_fst m f -> forall m', alpha_domain m m' ->
  exists f', eval_fst m' f' /\ alpha_domain f f'.
Proof.
  intros H; destruct H; intros m' Hm; [inversion Hm; subst; eauto using ef_pair, ad_same|].
  destruct (alpha_domain_neut_inv _ _ _ Hm) as (s & n & -> & Hs & Hn).
  destruct (alpha_domain_sigma_inv _ _ _ _ _ Hs) as (a' & r' & rho & y & B' & -> & Ha & Hr & HB).
  exists (d_neut a' (d_fst n)). split; [apply ef_neut|].
  apply ad_neut; [exact Ha|now apply an_fst].
Qed.

Definition eval_exp_alpha_property M r m :=
  forall N s rho, paired_environments alpha_domain rho r s -> alpha rho M N ->
  exists n, eval_exp N s n /\ alpha_domain m n.

Definition eval_natrec_alpha_property x A Z p h K n r m :=
  forall y B Z' p' h' K' n' s rho,
    paired_environments alpha_domain rho r s -> alpha ((x,y)::rho) A B -> alpha rho Z Z' ->
    alpha ((h,h')::(p,p')::rho) K K' -> alpha_domain n n' ->
    exists m', eval_natrec y B Z' p' h' K' n' s m' /\ alpha_domain m m'.

Definition eval_app_alpha_property f a m := forall f' a',
  alpha_domain f f' -> alpha_domain a a' -> exists m', eval_app f' a' m' /\ alpha_domain m m'.

Definition eval_snd_alpha_property f m := forall f',
  alpha_domain f f' -> exists m', eval_snd f' m' /\ alpha_domain m m'.

Definition eval_eqrec_alpha_property a x y q B b BR m n p r v :=
  forall a' x' y' q' B' b' BR' m' n' p' r' rho,
    paired_environments alpha_domain rho r r' -> alpha_domain a a' ->
    alpha ((q,q')::(y,y')::(x,x')::rho) B B' -> alpha ((b,b')::rho) BR BR' ->
    alpha_domain m m' -> alpha_domain n n' -> alpha_domain p p' ->
    exists v', eval_eqrec a' x' y' q' B' b' BR' m' n' p' r' v' /\ alpha_domain v v'.

Definition eval_sub_alpha_property f r s :=
  forall g r' rho, paired_environments alpha_domain rho r r' -> alpha_sub rho f g ->
  exists s', eval_sub g r' s' /\ paired_environments alpha_domain (paired_subject rho f g) s s'.

Ltac local_alpha_exp IH Henv Halpha :=
  let v := fresh "v" in let E := fresh "Eval" in let H := fresh "Halpha" in
  destruct (IH _ _ _ Henv Halpha) as (v & E & H).

Lemma evaluation_respects_alpha :
  (forall M r m, eval_exp M r m -> eval_exp_alpha_property M r m) /\
  (forall x A Z p h K n r m, eval_natrec x A Z p h K n r m -> eval_natrec_alpha_property x A Z p h K n r m) /\
  (forall f a m, eval_app f a m -> eval_app_alpha_property f a m) /\
  (forall f m, eval_snd f m -> eval_snd_alpha_property f m) /\
  (forall a x y q B b BR m n p r v, eval_eqrec a x y q B b BR m n p r v ->
    eval_eqrec_alpha_property a x y q B b BR m n p r v) /\
  (forall f r s, eval_sub f r s -> eval_sub_alpha_property f r s).
Proof.
  apply evaluation_ind; cbv beta.
  - intros i r N s rho Hr HN. destruct N; simpl in HN; try contradiction; subst.
    eexists; split; [apply ee_typ|apply ad_same].
  - intros x r m Hm N s rho Hr HN. destruct N; simpl in HN; try contradiction.
    destruct (paired_environments_lookup _ _ _ _ _ _ _ Hr HN Hm) as (n & Hn & Hmn).
    exists n; eauto using ee_var.
  - intros r N s rho Hr HN. destruct N; simpl in HN; try contradiction. eauto using ee_nat, ad_same.
  - intros r N s rho Hr HN. destruct N; simpl in HN; try contradiction. eauto using ee_zero, ad_same.
  - intros e r m E IH N s rho Hr HN. destruct N; simpl in HN; try contradiction.
    local_alpha_exp IH Hr HN. eauto using ee_succ, ad_succ.
  - intros x A Z p h K N r n v En IH Ev IHv M s rho Hr HM.
    destruct M; simpl in HM; try contradiction; destruct HM as (HA & HZ & HK & HN).
    local_alpha_exp IH Hr HN.
    match goal with H : alpha_domain n ?v |- _ =>
      destruct (IHv _ _ _ _ _ _ _ _ _ Hr HA HZ HK H) as (m & Em & Hm)
    end.
    eauto using ee_natrec.
  - intros A x B r a E IH M s rho Hr HM. destruct M; simpl in HM; try contradiction.
    destruct HM as [HA HB]. local_alpha_exp IH Hr HA.
    eexists; split; [apply ee_pi; eassumption|eapply ad_pi; eassumption].
  - intros A x M r N s rho Hr HN. destruct N; simpl in HN; try contradiction.
    destruct HN as [HA HM]. eexists; split; [apply ee_fn|eapply ad_fn; eassumption].
  - intros M N r m n v Em IHm En IHn Ev IHv E s rho Hr HE.
    destruct E; simpl in HE; try contradiction; destruct HE as [HM HN].
    local_alpha_exp IHm Hr HM. local_alpha_exp IHn Hr HN.
    match goal with Hm : alpha_domain m ?f, Hn : alpha_domain n ?a |- _ =>
      destruct (IHv _ _ Hm Hn) as (w & Ew & Hw)
    end.
    eauto using ee_app.
  - intros A x B r a E IH M s rho Hr HM. destruct M; simpl in HM; try contradiction.
    destruct HM as [HA HB]. local_alpha_exp IH Hr HA.
    eexists; split; [apply ee_sigma; eassumption|eapply ad_sigma; eassumption].
  - intros M A N x B r m n Em IHm En IHn E s rho Hr HE.
    destruct E; simpl in HE; try contradiction; destruct HE as (HM & HA & HN & HB).
    local_alpha_exp IHm Hr HM. local_alpha_exp IHn Hr HN.
    eexists; split; [apply ee_pair; eassumption|apply ad_pair; eassumption].
  - intros M r m v Em IH Ev N s rho Hr HN. destruct N; simpl in HN; try contradiction.
    destruct (IH _ _ _ Hr HN) as (n & En & Hn).
    destruct (alpha_eval_fst _ _ Ev _ Hn) as (w & Ew & Hw). eauto using ee_fst.
  - intros M r m v Em IH Ev IHv N s rho Hr HN. destruct N; simpl in HN; try contradiction.
    destruct (IH _ _ _ Hr HN) as (n & En & Hn).
    destruct (IHv _ Hn) as (w & Ew & Hw). eauto using ee_snd.
  - intros A M N r a m n Ea IHa Em IHm En IHn E s rho Hr HE.
    destruct E; simpl in HE; try contradiction; destruct HE as (HA & HM & HN).
    local_alpha_exp IHa Hr HA. local_alpha_exp IHm Hr HM. local_alpha_exp IHn Hr HN.
    eexists; split; [apply ee_eq; eassumption|apply ad_eq; eassumption].
  - intros A M r m Em IH E s rho Hr HE. destruct E; simpl in HE; try contradiction.
    destruct HE as [HA HM]. local_alpha_exp IH Hr HM. eauto using ee_refl, ad_refl.
  - intros A x y q B b BR M N P r a m n p v Ea IHa Em IHm En IHn Ep IHp Ev IHv E s rho Hr HE.
    destruct E; simpl in HE; try contradiction; destruct HE as (HA & HB & HBR & HM & HN & HP).
    local_alpha_exp IHa Hr HA. local_alpha_exp IHm Hr HM. local_alpha_exp IHn Hr HN. local_alpha_exp IHp Hr HP.
    match goal with Ha : alpha_domain a _, Hm : alpha_domain m _, Hn : alpha_domain n _, Hp : alpha_domain p _ |- _ =>
      destruct (IHv _ _ _ _ _ _ _ _ _ _ _ _ Hr Ha HB HBR Hm Hn Hp) as (w & Ew & Hw)
    end.
    eauto using ee_eqrec.
  - intros M f r s m Ef IHf Em IHm N r' rho Hr HN. destruct N; simpl in HN; try contradiction.
    destruct HN as [Hf HM]. destruct (IHf _ _ _ Hr Hf) as (s' & Es' & Hs').
    local_alpha_exp IHm Hs' HM. eauto using ee_sub.
  - intros x A Z p h K r z Ez IH y B Z' p' h' K' n' s rho Hr HB HZ HK Hn.
    inversion Hn; subst. local_alpha_exp IH Hr HZ. eauto using en_zero.
  - intros x A Z p h K r n ih v Eih IHih Ev IHv y B Z' p' h' K' n' s rho Hr HB HZ HK Hn.
    assert (H : exists k, n' = d_succ k /\ alpha_domain n k) by
      (inversion Hn; subst; eauto using ad_same).
    destruct H as (k & -> & Hk).
    destruct (IHih _ _ _ _ _ _ _ _ _ Hr HB HZ HK Hk) as (j & Ej & Hj).
    pose proof (paired_cons _ _ _ _ p p' _ _ Hk Hr) as Hp.
    pose proof (paired_cons _ _ _ _ h h' _ _ Hj Hp) as Hh.
    local_alpha_exp IHv Hh HK. eauto using en_succ.
  - intros x A Z p h K r b m z a Ez IHz Ea IHa y B Z' p' h' K' n' s rho Hr HB HZ HK Hn.
    destruct (alpha_domain_neut_inv _ _ _ Hn) as (b' & m' & -> & Hb & Hm).
    pose proof (paired_cons _ _ _ _ x y _ _ Hn Hr) as Hx.
    local_alpha_exp IHz Hr HZ. local_alpha_exp IHa Hx HB.
    eexists; split; [eapply en_neut; eassumption|].
    apply ad_neut; [eassumption|eapply an_natrec; eassumption].
  - intros r x M n m Em IH f' a' Hf Ha.
    destruct (alpha_domain_fn_inv _ _ _ _ Hf) as (s & rho & y & N & -> & Hr & HM).
    pose proof (paired_cons _ _ _ _ x y _ _ Ha Hr) as Hx.
    local_alpha_exp IH Hx HM. eauto using ea_fn.
  - intros a r x B m n b Eb IH f' a' Hf Ha.
    destruct (alpha_domain_neut_inv _ _ _ Hf) as (p & m' & -> & Hp & Hm).
    destruct (alpha_domain_pi_inv _ _ _ _ _ Hp) as (c & s & rho & y & B' & -> & Hc & Hr & HB).
    pose proof (paired_cons _ _ _ _ x y _ _ Ha Hr) as Hx.
    local_alpha_exp IH Hx HB. eexists; split; [eapply ea_neut; eassumption|].
    apply ad_neut; [eassumption|eapply an_app; eassumption].
  - intros a b f' Hf. inversion Hf; subst; eauto using es_pair, ad_same.
  - intros a r x B m b Eb IH f' Hf.
    destruct (alpha_domain_neut_inv _ _ _ Hf) as (p & m' & -> & Hp & Hm).
    destruct (alpha_domain_sigma_inv _ _ _ _ _ Hp) as (c & s & rho & y & B' & -> & Hc & Hr & HB).
    pose proof (ad_neut _ _ _ _ Hc (an_fst _ _ Hm)) as Ha.
    pose proof (paired_cons _ _ _ _ x y _ _ Ha Hr) as Hx.
    local_alpha_exp IH Hx HB. eexists; split; [eapply es_neut; eassumption|].
    apply ad_neut; [eassumption|now apply an_snd].
  - intros a x y q B b BR m n v r out E IH a' x' y' q' B' b' BR' m' n' p' r' rho Hr Ha HB HBR Hm Hn Hp.
    assert (H : exists w, p' = d_refl w /\ alpha_domain v w) by (inversion Hp; subst; eauto using ad_same).
    destruct H as (w & -> & Hw). pose proof (paired_cons _ _ _ _ b b' _ _ Hw Hr) as Hb.
    local_alpha_exp IH Hb HBR. eauto using eqr_refl.
  - intros a x y q B b BR m n c k r out E IH a' x' y' q' B' b' BR' m' n' p' r' rho Hr Ha HB HBR Hm Hn Hp.
    destruct (alpha_domain_neut_inv _ _ _ Hp) as (c' & k' & -> & Hc & Hk).
    pose proof (paired_cons _ _ _ _ x x' _ _ Hm Hr) as Hx.
    pose proof (paired_cons _ _ _ _ y y' _ _ Hn Hx) as Hy.
    pose proof (paired_cons _ _ _ _ q q' _ _ Hp Hy) as Hq.
    local_alpha_exp IH Hq HB. eexists; split; [eapply eqr_neut; eassumption|].
    apply ad_neut; [eassumption|eapply an_eqrec; eassumption].
  - intros r g r' rho Hr Hg. destruct g; simpl in Hg; try contradiction. eauto using es_id.
  - intros r g r' rho Hr Hg. destruct g; simpl in Hg; try contradiction.
    exists (tl r'). split; [constructor|now apply paired_environments_tail].
  - intros f x M r s m Ef IHf Em IHm g r' rho Hr Hg.
    destruct g; simpl in Hg; try contradiction; destruct Hg as [Hf HM].
    destruct (IHf _ _ _ Hr Hf) as (s' & Es' & Hs'). local_alpha_exp IHm Hr HM.
    eexists; split; [eapply es_ext; eassumption|apply paired_cons; eassumption].
  - intros f g r s t Eg IHg Ef IHf h r' rho Hr Hh.
    destruct h; simpl in Hh; try contradiction; destruct Hh as [Hg Hf].
    destruct (IHg _ _ _ Hr Hg) as (s' & Es' & Hs').
    destruct (IHf _ _ _ Hs' Hf) as (t' & Et' & Ht'). eauto using es_comp.
Qed.

Lemma alpha_eval_exp M r m : eval_exp M r m -> eval_exp_alpha_property M r m.
Proof. exact (proj1 evaluation_respects_alpha M r m). Qed.

Lemma alpha_eval_app f a m : eval_app f a m -> eval_app_alpha_property f a m.
Proof. exact (proj1 (proj2 (proj2 evaluation_respects_alpha)) f a m). Qed.

Lemma alpha_eval_snd f m : eval_snd f m -> eval_snd_alpha_property f m.
Proof. exact (proj1 (proj2 (proj2 (proj2 evaluation_respects_alpha))) f m). Qed.

Lemma alpha_reflect a a' G : alpha_domain a a' -> alpha_domain (reflect_at a G) (reflect_at a' G).
Proof. intro H; apply ad_neut; [exact H|apply an_same]. Qed.

Lemma alpha_eq_inv a u v d : alpha_domain (d_eq a u v) d ->
  exists a' u' v', d = d_eq a' u' v' /\ alpha_domain a a' /\ alpha_domain u u' /\ alpha_domain v v'.
Proof. intro H; inversion H; subst; eauto 10 using ad_same. Qed.

Definition read_nf_alpha_property G d W := match d with
  | d_dom a m => forall a' m', alpha_domain a a' -> alpha_domain m m' -> read_nf G (d_dom a' m') W
  end.

Definition read_ne_alpha_property G d W := forall d', alpha_neutral d d' -> read_ne G d' W.
Definition read_typ_alpha_property G a W := forall a', alpha_domain a a' -> read_typ G a' W.

Lemma readback_respects_alpha :
  (forall G d W, read_nf G d W -> read_nf_alpha_property G d W) /\
  (forall G d W, read_ne G d W -> read_ne_alpha_property G d W) /\
  (forall G a W, read_typ G a W -> read_typ_alpha_property G a W).
Proof.
  apply readback_ind; cbv beta.
  - intros G i a A R IH a' i' Htyp Haa. inversion Htyp; subst. apply rn_type. now apply IH.
  - intros G a' m' Ha Hm. inversion Ha; inversion Hm; subst. apply rn_zero.
  - intros G m M R IH a' m' Ha Hm. inversion Ha; subst.
    inversion Hm; subst; apply rn_succ; eauto using ad_same.
  - intros G a m M R IH a' m' Ha Hm. inversion Ha; subst.
    destruct (alpha_domain_neut_inv _ _ _ Hm) as (b & n & -> & Hb & Hn).
    apply rn_nat_neut. now apply IH.
  - intros G a r x B m A v b M RA IHA Ev Eb RM IHM p m' Hp Hm.
    destruct (alpha_domain_pi_inv _ _ _ _ _ Hp) as (a' & s & rho & y & B' & -> & Ha & Hr & HB).
    pose proof (alpha_reflect _ _ G Ha) as Hvar.
    pose proof (paired_cons _ _ _ _ x y _ _ Hvar Hr) as Hx.
    destruct (alpha_eval_app _ _ _ Ev _ _ Hm Hvar) as (v' & Ev' & Hv).
    destruct (alpha_eval_exp _ _ _ Eb _ _ _ Hx HB) as (b' & Eb' & Hb).
    eapply rn_fn; [now apply IHA | exact Ev' | exact Eb' | now apply IHM].
  - intros G a r x B m A b W u v c M N RA IHA Eb RB IHB Eu Ev Ec RM IHM RN IHN p m' Hp Hm.
    destruct (alpha_domain_sigma_inv _ _ _ _ _ Hp) as (a' & s & rho & y & B' & -> & Ha & Hr & HB).
    pose proof (alpha_reflect _ _ G Ha) as Hvar.
    pose proof (paired_cons _ _ _ _ x y _ _ Hvar Hr) as Hx.
    destruct (alpha_eval_exp _ _ _ Eb _ _ _ Hx HB) as (b' & Eb' & Hb).
    destruct (alpha_eval_fst _ _ Eu _ Hm) as (u' & Eu' & Hu).
    destruct (alpha_eval_snd _ _ Ev _ Hm) as (v' & Ev' & Hv).
    pose proof (paired_cons _ _ _ _ x y _ _ Hu Hr) as Hxu.
    destruct (alpha_eval_exp _ _ _ Ec _ _ _ Hxu HB) as (c' & Ec' & Hc).
    eapply rn_sigma; [now apply IHA | exact Eb' | now apply IHB | exact Eu' | exact Ev' | exact Ec' |
      now apply IHM | now apply IHN].
  - intros G a u v m A M RA IHA RM IHM p m' Hp Hm.
    destruct (alpha_eq_inv _ _ _ _ Hp) as (a' & u' & v' & -> & Ha & Hu & Hv).
    inversion Hm; subst; apply rn_refl; eauto using ad_same.
  - intros G a u v b n N RN IHN p m' Hp Hm.
    destruct (alpha_eq_inv _ _ _ _ Hp) as (a' & u' & v' & -> & Ha & Hu & Hv).
    destruct (alpha_domain_neut_inv _ _ _ Hm) as (b' & n' & -> & Hb & Hn).
    apply rn_eq_neut. now apply IHN.
  - intros G a b c m M RM IHM p m' Hp Hm.
    destruct (alpha_domain_neut_inv _ _ _ Hp) as (a' & b' & -> & Ha & Hb).
    destruct (alpha_domain_neut_inv _ _ _ Hm) as (c' & n & -> & Hc & Hn).
    apply rn_neut. now apply IHM.
  - intros G l n Hn. inversion Hn; subst. apply re_var.
  - intros G r x B mz p h K n b W bz Z bs ms K' N Eb RB IHB Ebz RZ IHZ Ebs Ems RK IHK RN IHN n' Hn.
    inversion Hn; subst; [eapply re_natrec; eassumption|].
    match goal with H : paired_environments alpha_domain ?rho r ?r' |- _ =>
      pose proof H as Hr
    end.
    assert (Hvar : alpha_domain (reflect_at d_nat G) (reflect_at d_nat G)) by apply ad_same.
    match goal with H : alpha ((x,?x')::_) B ?B' |- _ =>
      pose proof (paired_cons _ _ _ _ x x' _ _ Hvar Hr) as Hx;
      pose proof (paired_cons _ _ _ _ x x' _ _ (ad_same d_zero) Hr) as Hxz;
      pose proof (paired_cons _ _ _ _ x x' _ _ (ad_same (d_succ (reflect_at d_nat G))) Hr) as Hxs;
      destruct (alpha_eval_exp _ _ _ Eb _ _ _ Hx H) as (b' & Eb' & Hb);
      destruct (alpha_eval_exp _ _ _ Ebz _ _ _ Hxz H) as (bz' & Ebz' & Hbz);
      destruct (alpha_eval_exp _ _ _ Ebs _ _ _ Hxs H) as (bs' & Ebs' & Hbs)
    end.
    match goal with H : alpha ((h,?h')::(p,?p')::_) K ?S |- _ =>
      pose proof (paired_cons _ _ _ _ p p' _ _ Hvar Hr) as Hp;
      pose proof (paired_cons _ _ _ _ h h' _ _ (alpha_reflect _ _ (under G) Hb) Hp) as Hh;
      destruct (alpha_eval_exp _ _ _ Ems _ _ _ Hh H) as (ms' & Ems' & Hms)
    end.
    eapply re_natrec; [exact Eb' | now apply IHB | exact Ebz' | apply IHZ; assumption |
      exact Ebs' | exact Ems' | apply IHK; assumption | now apply IHN].
  - intros G f a F A RF IHF RA IHA n Hn. inversion Hn; subst; [eapply re_app; eassumption|].
    apply re_app; [now apply IHF | apply IHA; assumption].
  - intros G m M RM IH n Hn. inversion Hn; subst; apply re_fst; eauto.
  - intros G m M RM IH n Hn. inversion Hn; subst; apply re_snd; eauto.
  - intros G r a x y q B b BR u v n A U V c C cb br BR' N RA IHA RU IHU RV IHV Ec RC IHC Ecb Ebr
      RBR IHBR RN IHN n' Hn. inversion Hn; subst; [eapply re_eqrec; eassumption|].
    match goal with H : paired_environments alpha_domain ?rho r ?r' |- _ => pose proof H as Hr end.
    match goal with H : alpha_domain a ?a' |- _ => rename H into Ha end.
    pose proof (alpha_reflect _ _ G Ha) as Hxv.
    pose proof (alpha_reflect _ _ (under G) Ha) as Hyv.
    pose proof (alpha_reflect _ _ (under (under G)) (ad_eq _ _ _ _ _ _ Ha Hxv Hyv)) as Hqv.
    match goal with H : alpha ((q,?q')::(y,?y')::(x,?x')::_) B ?B' |- _ =>
      pose proof (paired_cons _ _ _ _ x x' _ _ Hxv Hr) as Hx;
      pose proof (paired_cons _ _ _ _ y y' _ _ Hyv Hx) as Hy;
      pose proof (paired_cons _ _ _ _ q q' _ _ Hqv Hy) as Hq;
      pose proof (paired_cons _ _ _ _ y y' _ _ Hxv Hx) as Hyb;
      pose proof (paired_cons _ _ _ _ q q' _ _ (ad_refl _ _ Hxv) Hyb) as Hqb;
      destruct (alpha_eval_exp _ _ _ Ec _ _ _ Hq H) as (c' & Ec' & Hc);
      destruct (alpha_eval_exp _ _ _ Ecb _ _ _ Hqb H) as (cb' & Ecb' & Hcb)
    end.
    match goal with H : alpha ((b,?b')::_) BR ?BR0 |- _ =>
      pose proof (paired_cons _ _ _ _ b b' _ _ Hxv Hr) as Hb;
      destruct (alpha_eval_exp _ _ _ Ebr _ _ _ Hb H) as (br' & Ebr' & Hbr)
    end.
    eapply re_eqrec; [now apply IHA | apply IHU; eassumption | apply IHV; eassumption |
      exact Ec' | now apply IHC | exact Ecb' | exact Ebr' | apply IHBR; assumption | now apply IHN].
  - intros G i d Hd. inversion Hd; subst. apply rt_univ.
  - intros G d Hd. inversion Hd; subst. apply rt_nat.
  - intros G a r x B b A W RA IHA Eb RB IHB d Hd.
    destruct (alpha_domain_pi_inv _ _ _ _ _ Hd) as (a' & s & rho & y & B' & -> & Ha & Hr & HB).
    pose proof (paired_cons _ _ _ _ x y _ _ (alpha_reflect _ _ G Ha) Hr) as Hx.
    destruct (alpha_eval_exp _ _ _ Eb _ _ _ Hx HB) as (b' & Eb' & Hb).
    eapply rt_pi; [now apply IHA | exact Eb' | now apply IHB].
  - intros G a r x B b A W RA IHA Eb RB IHB d Hd.
    destruct (alpha_domain_sigma_inv _ _ _ _ _ Hd) as (a' & s & rho & y & B' & -> & Ha & Hr & HB).
    pose proof (paired_cons _ _ _ _ x y _ _ (alpha_reflect _ _ G Ha) Hr) as Hx.
    destruct (alpha_eval_exp _ _ _ Eb _ _ _ Hx HB) as (b' & Eb' & Hb).
    eapply rt_sigma; [now apply IHA | exact Eb' | now apply IHB].
  - intros G a u v A U V RA IHA RU IHU RV IHV d Hd.
    destruct (alpha_eq_inv _ _ _ _ Hd) as (a' & u' & v' & -> & Ha & Hu & Hv).
    apply rt_eq; [now apply IHA | now apply IHU | now apply IHV].
  - intros G a n N RN IHN d Hd.
    destruct (alpha_domain_neut_inv _ _ _ Hd) as (a' & n' & -> & Ha & Hn).
    apply rt_neut. now apply IHN.
Qed.

Definition respects_alpha (R : value_relation) :=
  forall m n m' n', alpha_domain m m' -> alpha_domain n n' -> R m n -> R m' n'.

Lemma neutral_relation_alpha n n' k k' :
  alpha_neutral n k -> alpha_neutral n' k' -> neutral_relation n n' -> neutral_relation k k'.
Proof.
  intros H H' Hn G. destruct (Hn G) as (W & HW & HW').
  exists W. split; [exact (proj1 (proj2 readback_respects_alpha) _ _ _ HW _ H)|
    exact (proj1 (proj2 readback_respects_alpha) _ _ _ HW' _ H')].
Qed.

Lemma neutral_values_alpha : respects_alpha neutral_values.
Proof.
  intros m n m' n' Hm Hn (a & a' & k & k' & -> & -> & Hk).
  destruct (alpha_domain_neut_inv _ _ _ Hm) as (b & l & -> & _ & Hl).
  destruct (alpha_domain_neut_inv _ _ _ Hn) as (b' & l' & -> & _ & Hl').
  apply neutral_value_intro. eauto using neutral_relation_alpha.
Qed.

Lemma natural_values_alpha : respects_alpha natural_values.
Proof.
  intros m n m' n' Hm Hn H. revert m' n' Hm Hn. induction H; intros m1 n1 Hm Hn.
  - inversion Hm; inversion Hn; subst; apply nv_zero.
  - inversion Hm; inversion Hn; subst; apply nv_succ; eauto using ad_same.
  - apply nv_neut. eapply neutral_values_alpha; eassumption.
Qed.

Lemma equality_values_alpha R u v u' v' : respects_alpha R ->
  respects_alpha (equality_values R u v u' v').
Proof.
  intros HR m n m' n' Hm Hn H. destruct H.
  - inversion Hm; inversion Hn; subst; apply ev_refl; eapply HR; eauto using ad_same.
  - apply ev_neut. eapply neutral_values_alpha; eassumption.
Qed.

Lemma alpha_related_value R a b a' : partial_equivalence R -> respects_alpha R ->
  R a b -> alpha_domain a a' -> R a a'.
Proof.
  intros HP HA H H'. exact (HA _ _ _ _ (ad_same a) H' (value_refl_l _ _ _ HP H)).
Qed.

Lemma eval_closure_alpha B B' x y r r' rho m m' b :
  eval_exp B ((x,m)::r) b -> paired_environments alpha_domain rho r r' ->
  alpha ((x,y)::rho) B B' -> alpha_domain m m' ->
  exists b', eval_exp B' ((y,m')::r') b' /\ alpha_domain b b'.
Proof. intros E Hr HB Hm. eapply alpha_eval_exp; [exact E|eapply paired_cons; eassumption|exact HB]. Qed.

Definition type_changes_by_alpha L i a b R := forall a' b', alpha_domain a a' -> alpha_domain b b' ->
  exists S, semantic_type L i a' b' S /\ related_relations R S.

Definition alpha_coherent_family L i (F F' : domain -> domain -> Prop)
    (R : value_relation) (S : domain -> domain -> value_relation) := forall m m', R m m' ->
  exists b b' T, F m b /\ F' m' b' /\ semantic_type L i b b' T /\ related_relations T (S m m') /\
  respects_alpha T /\ type_changes_by_alpha L i b b' T.

Lemma function_values_alpha L i F F' R S : alpha_coherent_family L i F F' R S ->
  respects_alpha (function_values R S).
Proof.
  intros H f f' g g' Hf Hf' HF m m' Hm.
  destruct (H _ _ Hm) as (b & b' & T & Eb & Eb' & HT & Hrel & Ha & _).
  destruct (HF _ _ Hm) as (v & v' & Ev & Ev' & Hv). apply Hrel in Hv.
  destruct (alpha_eval_app _ _ _ Ev _ _ Hf (ad_same _)) as (w & Ew & Hw).
  destruct (alpha_eval_app _ _ _ Ev' _ _ Hf' (ad_same _)) as (w' & Ew' & Hw').
  exists w, w'. split; [exact Ew|]. split; [exact Ew'|]. apply Hrel. eauto.
Qed.

Lemma family_changes_by_alpha L i B B' C C' r r' s s' rho rho' x x' y y' R R' S :
  alpha_coherent_family L i (fun m b => eval_exp B ((x,m)::r) b)
    (fun m b => eval_exp B' ((x',m)::r') b) R S ->
  paired_environments alpha_domain rho r s -> paired_environments alpha_domain rho' r' s' ->
  alpha ((x,y)::rho) B C -> alpha ((x',y')::rho') B' C' -> related_relations R R' ->
  semantic_family L i (fun m b => eval_exp C ((y,m)::s) b) (fun m b => eval_exp C' ((y',m)::s') b) R' S.
Proof.
  intros H Hr Hr' HB HB' Hrel m m' Hm. apply Hrel in Hm.
  destruct (H _ _ Hm) as (b & b' & T & Eb & Eb' & HT & Hrel' & Ha & Hchange).
  destruct (eval_closure_alpha _ _ _ _ _ _ _ _ _ _ Eb Hr HB (ad_same _)) as (c & Ec & Hc).
  destruct (eval_closure_alpha _ _ _ _ _ _ _ _ _ _ Eb' Hr' HB' (ad_same _)) as (c' & Ec' & Hc').
  destruct (Hchange _ _ Hc Hc') as (U & HU & HTU).
  exists c, c', U. split; [exact Ec|]. split; [exact Ec'|]. split; [exact HU|].
  eapply related_relations_trans; [now apply related_relations_sym|exact Hrel'].
Qed.

Lemma pair_values_alpha L i B B' r r' x x' R S :
  (forall j, j < i -> partial_equivalence (L j)) -> respects_alpha R ->
  alpha_coherent_family L i (fun m b => eval_exp B ((x,m)::r) b)
    (fun m b => eval_exp B' ((x',m)::r') b) R S -> respects_alpha (pair_values R S).
Proof.
  intros HL HR HF f f' g g' Hf Hf' (u & u' & v & v' & Eu & Eu' & Hu & Ev & Ev' & Hv).
  destruct (HF _ _ Hu) as (b & b' & T & Eb & Eb' & HT & Hrel & Ha & Hchange).
  destruct (alpha_eval_fst _ _ Eu _ Hf) as (w & Ew & Hw).
  destruct (alpha_eval_fst _ _ Eu' _ Hf') as (w' & Ew' & Hw').
  destruct (alpha_eval_snd _ _ Ev _ Hf) as (z & Ez & Hz).
  destruct (alpha_eval_snd _ _ Ev' _ Hf') as (z' & Ez' & Hz').
  pose proof (HR _ _ _ _ Hw Hw' Hu) as Hww.
  destruct (HF _ _ Hww) as (c & c' & U & Ec & Ec' & HU & Hrel' & _ & _).
  destruct (eval_closure_alpha _ _ _ _ _ _ _ _ _ _ Eb (alpha_environments_refl r)
      (proj1 alpha_reflexive B (x::map fst r)) Hw) as (d & Ed & Hd).
  destruct (eval_closure_alpha _ _ _ _ _ _ _ _ _ _ Eb' (alpha_environments_refl r')
      (proj1 alpha_reflexive B' (x'::map fst r')) Hw') as (d' & Ed' & Hd').
  assert (d = c) by eauto using eval_exp_unique. subst d.
  destruct (Hchange _ _ Hd Hd') as (V & HV & HTV).
  destruct (semantic_type_coherence _ _ _ _ _ HL HV) as [_ [HUV _]].
  exists w, w', z, z'. repeat split; try assumption.
  apply Hrel'. apply (HUV _ _ HU). apply HTV. apply Ha with (m := v) (n := v'); [exact Hz | exact Hz' |].
  now apply Hrel.
Qed.

Lemma semantic_type_alpha L i a b R :
  (forall j, j < i -> partial_equivalence (L j)) ->
  (forall j, j < i -> respects_alpha (L j)) -> semantic_type L i a b R ->
  respects_alpha R /\ type_changes_by_alpha L i a b R.
Proof.
  intros HL HLa. revert a b R. fix IH 4.
  intros a b R H. destruct H as
    [j Hj | | a a' n n' Hnn | a a' r r' x x' B B' R S HA HB
    | a a' r r' x x' B B' R S HA HB | a a' u v u' v' R HA Huu Hvv];
    try (pose proof (IH _ _ _ HA) as [HRA Hchange]);
    try (assert (HC : alpha_coherent_family L i
           (fun m b => eval_exp B ((x,m)::r) b) (fun m b => eval_exp B' ((x',m)::r') b) R S)
        by (intros m m' Hm; destruct (HB _ _ Hm) as (b & b' & T & Eb & Eb' & HT & Hrel);
            exists b, b', T; exact (conj Eb (conj Eb' (conj HT (conj Hrel (IH _ _ _ HT))))))).
  - split; [now apply HLa|]. intros a b Ha Hb. inversion Ha; inversion Hb; subst.
    exists (L j). split; [now apply st_univ|intros m n; tauto].
  - split; [exact natural_values_alpha|]. intros a b Ha Hb. inversion Ha; inversion Hb; subst.
    exists natural_values. split; [apply st_nat|intros m n; tauto].
  - split; [exact neutral_values_alpha|]. intros b b' Hb Hb'.
    destruct (alpha_domain_neut_inv _ _ _ Hb) as (c & k & -> & Hc & Hk).
    destruct (alpha_domain_neut_inv _ _ _ Hb') as (c' & k' & -> & Hc' & Hk').
    exists neutral_values. split; [apply st_neut; eauto using neutral_relation_alpha|intros u v; tauto].
  - split; [eapply function_values_alpha; exact HC|]. intros b b' Hb Hb'.
    destruct (alpha_domain_pi_inv _ _ _ _ _ Hb) as (c & s & rho & y & C & -> & Ha & Hr & HBC).
    destruct (alpha_domain_pi_inv _ _ _ _ _ Hb') as (c' & s' & rho' & y' & C' & -> & Ha' & Hr' & HBC').
    destruct (Hchange _ _ Ha Ha') as (T & HT & HRT).
    exists (function_values T S); split.
    + apply st_pi; [exact HT|]. eapply family_changes_by_alpha; eassumption.
    + apply function_values_compat; [exact HRT|intros m m' Hm v v'; tauto].
  - split; [eapply pair_values_alpha; [exact HL|exact HRA|exact HC]|]. intros b b' Hb Hb'.
    destruct (alpha_domain_sigma_inv _ _ _ _ _ Hb) as (c & s & rho & y & C & -> & Ha & Hr & HBC).
    destruct (alpha_domain_sigma_inv _ _ _ _ _ Hb') as (c' & s' & rho' & y' & C' & -> & Ha' & Hr' & HBC').
    destruct (Hchange _ _ Ha Ha') as (T & HT & HRT).
    exists (pair_values T S); split.
    + apply st_sigma; [exact HT|]. eapply family_changes_by_alpha; eassumption.
    + apply pair_values_compat; [exact HRT|intros m m' Hm v v'; tauto].
  - split; [now apply equality_values_alpha|]. intros b b' Hb Hb'.
    destruct (alpha_eq_inv _ _ _ _ Hb) as (c & u0 & v0 & -> & Ha & Hu & Hv).
    destruct (alpha_eq_inv _ _ _ _ Hb') as (c' & u0' & v0' & -> & Ha' & Hu' & Hv').
    destruct (Hchange _ _ Ha Ha') as (T & HT & HRT).
    exists (equality_values T u0 v0 u0' v0').
    split; [apply st_eq; [exact HT|apply HRT; eauto|apply HRT; eauto]|].
    pose proof (proj1 (semantic_type_coherence _ _ _ _ _ HL HA)) as HP.
    apply equality_values_compat; try assumption.
    + exact (alpha_related_value _ _ _ _ HP HRA Huu Hu).
    + exact (alpha_related_value _ _ _ _ HP HRA Hvv Hv).
    + exact (alpha_related_value _ _ _ _ HP HRA (value_sym _ HP _ _ Huu) Hu').
    + exact (alpha_related_value _ _ _ _ HP HRA (value_sym _ HP _ _ Hvv) Hv').
Qed.

Lemma type_at_alpha i a b R : type_at i a b R ->
  respects_alpha R /\ type_changes_by_alpha (lower_universes i) i a b R.
Proof.
  revert a b R. induction i as [i IH] using lt_wf_ind; intros a b R H.
  eapply semantic_type_alpha; [exact (lower_universes_per _)| |exact H].
  intros j Hj m n m' n' Hm Hn Hmn.
  apply lower_universes_spec in Hmn; [|exact Hj].
  apply lower_universes_spec; [exact Hj|].
  destruct Hmn as (S & HS).
  destruct (proj2 (IH _ Hj _ _ _ HS) _ _ Hm Hn) as (T & HT & _). eauto.
Qed.

Lemma eval_exp_alpha_empty M N r m : alpha [] M N -> eval_exp M r m ->
  exists n, eval_exp N r n /\ alpha_domain m n.
Proof.
  intros Ha E. eapply alpha_eval_exp; [exact E|apply alpha_environments_refl|].
  exact (proj1 alpha_matching_names M N [] (map fst r) Ha).
Qed.

Lemma valid_at_alpha G A B M M' N N' i : terms_valid_at i G A M N ->
  alpha [] A B -> alpha [] M M' -> alpha [] N N' -> terms_valid_at i G B M' N'.
Proof.
  intros H HAB HMM HNN r r' Hr.
  destruct (H _ _ Hr) as (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  destruct (eval_exp_alpha_empty _ _ _ _ HAB Ea) as (b & Eb & Hab).
  destruct (eval_exp_alpha_empty _ _ _ _ HAB Ea') as (b' & Eb' & Hab').
  destruct (eval_exp_alpha_empty _ _ _ _ HMM Em) as (m' & Em' & Hm).
  destruct (eval_exp_alpha_empty _ _ _ _ HNN En) as (n' & En' & Hn).
  destruct (type_at_alpha _ _ _ _ HT) as [HR HTchange].
  destruct (HTchange _ _ Hab Hab') as (S & HS & HRS).
  exists b, b', S, m', n'. repeat split; try assumption.
  apply HRS. eauto.
Qed.

(* Semantic validity of dependent natural-number elimination. *)
Definition related_nat_motive r r' x A A' i :=
  forall n n', natural_values n n' -> exists a a' R,
    eval_exp A ((x,n)::r) a /\ eval_exp A' ((x,n')::r') a' /\ type_at i a a' R.

Lemma eval_nat_step x h A r n ih a : x <> h -> eval_exp A ((x,d_succ n)::r) a ->
  eval_exp (nat_step_type A x) ((h,ih)::(x,n)::r) a.
Proof.
  intros Hneq HA. unfold nat_step_type. eapply ee_sub; [|exact HA].
  apply es_ext. eapply es_comp with (rg := (x,n)::r); apply es_wk.
  apply ee_succ, ee_var. simpl. apply Nat.eqb_neq in Hneq. now rewrite Hneq, Nat.eqb_refl.
Qed.

Lemma valid_nat_motive G r r' x A A' i : environments_related G r r' ->
  terms_valid ((x,nat_type)::G) (typ i) A A' -> related_nat_motive r r' x A A' i.
Proof.
  intros Hr HA n n' Hn. eapply valid_type_evaluations; [exact HA|].
  eapply er_cons with (i := 0); [exact Hr|constructor|constructor|apply st_nat|exact Hn].
Qed.

Definition base_values r r' x A A' Z Z' i := exists b b' U z z',
  eval_exp A ((x,d_zero)::r) b /\ eval_exp A' ((x,d_zero)::r') b' /\
  type_at i b b' U /\ eval_exp Z r z /\ eval_exp Z' r' z' /\ U z z'.

Definition step_values r r' x h A A' K K' i :=
  forall n n' a a' R ih ih', natural_values n n' ->
  eval_exp A ((x,n)::r) a -> type_at i a a' R -> R ih ih' ->
  exists b b' T v v', eval_exp A ((x,d_succ n)::r) b /\
  eval_exp A' ((x,d_succ n')::r') b' /\ type_at i b b' T /\
  eval_exp K ((h,ih)::(x,n)::r) v /\ eval_exp K' ((h,ih')::(x,n')::r') v' /\ T v v'.

Lemma eval_natrec_related r r' x h A A' Z Z' K K' i :
  related_nat_motive r r' x A A' i -> base_values r r' x A A' Z Z' i ->
  step_values r r' x h A A' K K' i ->
  forall n n', natural_values n n' ->
  exists a a' R v v', eval_exp A ((x,n)::r) a /\ eval_exp A' ((x,n')::r') a' /\ type_at i a a' R /\
    eval_natrec x A Z x h K n r v /\ eval_natrec x A' Z' x h K' n' r' v' /\ R v v'.
Proof.
  intros Hmot' Hbase Hstep.
  intros n n' Hn; induction Hn as [|n n' Hnn IH | n n' Hn].
  - destruct Hbase as (b & b' & U & z & z' & Eb & Eb' & HU & Ez & Ez' & Hzz).
    exists b, b', U, z, z'. repeat split; try assumption; now apply en_zero.
  - destruct IH as (a & a' & R & ih & ih' & Ea & Ea' & HR & Eih & Eih' & Hih).
    destruct (Hstep _ _ _ _ _ _ _ Hnn Ea HR Hih) as (b & b' & T & v & v' & Eb & Eb' & HT & Ev & Ev' & Hvv).
    exists b, b', T, v, v'. repeat split; try assumption; eapply en_succ; eassumption.
  - pose proof (nv_neut _ _ Hn) as Hnn.
    destruct Hn as (c & c' & k & k' & -> & -> & Hkk).
    destruct Hbase as (bz & bz' & U & z & z' & Ebz & Ebz' & HU & Ez & Ez' & Hzz).
    destruct (Hmot' _ _ Hnn) as (b & b' & T & Eb & Eb' & HT).
    exists b, b', T, (d_neut b (d_natrec r x A z x h K k)), (d_neut b' (d_natrec r' x A' z' x h K' k')).
    repeat split; try assumption; try (apply en_neut; assumption).
    apply (proj2 (proj2 (type_at_readback _ _ _ _ HT))). intros s.
    set (w := reflect_at d_nat s).
    assert (Hw : natural_values w w) by (apply nv_neut, neutral_value_intro, neutral_var_related).
    destruct (Hmot' _ _ Hw) as (d & d' & V & Ed & Ed' & HV).
    destruct (type_at_readback _ _ _ _ HV) as [Hd [Hd' Hdref]].
    destruct (Hd (under s)) as (D & RD & RD').
    destruct (proj1 (proj2 (type_at_readback _ _ _ _ HU)) _ _ Hzz s) as (WZ & RZ & RZ').
    pose proof (Hdref (d_var (length (under s))) (d_var (length (under s)))) as Hvv.
    destruct (Hstep _ _ d d' V (reflect_at d (under s)) (reflect_at d' (under s)) Hw Ed HV
      (Hvv (neutral_var_related _))) as (e & e' & X & v & v' & Ee & Ee' & HX & Ev & Ev' & Hv).
    destruct (proj1 (proj2 (type_at_readback _ _ _ _ HX)) _ _ Hv (under (under s))) as (WK & RK & RK').
    destruct (Hkk s) as (N & RN & RN').
    exists (ne_natrec (fresh s) D WZ (fresh s) (fresh (under s)) WK N).
    split; eapply re_natrec; eassumption.
Qed.

Lemma valid_nat_inputs G x h A A' Z Z' K K' i :
  x <> h -> terms_valid ((x,nat_type)::G) (typ i) A A ->
  terms_valid ((x,nat_type)::G) (typ i) A A' -> terms_valid G (inst A x zero) Z Z' ->
  terms_valid ((h,A)::(x,nat_type)::G) (nat_step_type A x) K K' ->
  forall r r', environments_related G r r' ->
  related_nat_motive r r' x A A' i /\ base_values r r' x A A' Z Z' i /\ step_values r r' x h A A' K K' i.
Proof.
  intros Hneq HA HAA' HZ HK r r' Hr.
  pose proof (valid_nat_motive _ _ _ _ _ _ _ Hr HA) as Hmot.
  pose proof (valid_nat_motive _ _ _ _ _ _ _ Hr HAA') as Hmot'.
  assert (Hbase : exists b b' U z z', eval_exp A ((x,d_zero)::r) b /\
    eval_exp A' ((x,d_zero)::r') b' /\ type_at i b b' U /\
    eval_exp Z r z /\ eval_exp Z' r' z' /\ U z z').
  { destruct (HZ _ _ Hr) as (a & a' & j & R & z & z' & Ea & Ea' & HT & Ez & Ez' & Hzz).
    destruct (Hmot' _ _ nv_zero) as (b & b' & U & Eb & Eb' & HU).
    assert (a = b) by (eapply eval_exp_unique; [exact Ea|]; apply eval_inst with (m := d_zero); [constructor|exact Eb]).
    subst a. exists b, b', U, z, z'. repeat split; try assumption.
    now apply (type_at_same_left _ _ _ _ _ _ _ HT HU). }
  assert (Hstep : forall n n' a a' R ih ih', natural_values n n' ->
    eval_exp A ((x,n)::r) a -> type_at i a a' R -> R ih ih' ->
    exists b b' T v v', eval_exp A ((x,d_succ n)::r) b /\
    eval_exp A' ((x,d_succ n')::r') b' /\ type_at i b b' T /\
    eval_exp K ((h,ih)::(x,n)::r) v /\ eval_exp K' ((h,ih')::(x,n')::r') v' /\ T v v').
  { intros n n' a a' R ih ih' Hnn Ea HR Hih.
    destruct (Hmot _ _ Hnn) as (c & c' & U & Ec & Ec' & HU).
    assert (a = c) by eauto using eval_exp_unique. subst c.
    assert (Hn : environments_related ((x,nat_type)::G) ((x,n)::r) ((x,n')::r')).
    { eapply er_cons with (i := 0); [exact Hr|constructor|constructor|apply st_nat|exact Hnn]. }
    assert (Hihenv : environments_related ((h,A)::(x,nat_type)::G) ((h,ih)::(x,n)::r) ((h,ih')::(x,n')::r')).
    { eapply er_cons; [exact Hn|exact Ea|exact Ec'|exact HU|].
      now apply (type_at_same_left _ _ _ _ _ _ _ HR HU). }
    destruct (HK _ _ Hihenv) as (d & d' & j & V & v & v' & Ed & Ed' & HV & Ev & Ev' & Hvv).
    destruct (Hmot' _ _ (nv_succ _ _ Hnn)) as (b & b' & T & Eb & Eb' & HT).
    assert (d = b) by (eapply eval_exp_unique; [exact Ed|eapply eval_nat_step; eassumption]). subst d.
    exists b, b', T, v, v'. repeat split; try assumption. now apply (type_at_same_left _ _ _ _ _ _ _ HV HT). }
  exact (conj Hmot' (conj Hbase Hstep)).
Qed.

Lemma valid_nat_elimination G x h A A' Z Z' K K' i : x <> h ->
  terms_valid ((x,nat_type)::G) (typ i) A A -> terms_valid ((x,nat_type)::G) (typ i) A A' ->
  terms_valid G (inst A x zero) Z Z' ->
  terms_valid ((h,A)::(x,nat_type)::G) (nat_step_type A x) K K' ->
  forall r r', environments_related G r r' -> forall n n', natural_values n n' ->
  exists a a' R v v', eval_exp A ((x,n)::r) a /\ eval_exp A' ((x,n')::r') a' /\ type_at i a a' R /\
    eval_natrec x A Z x h K n r v /\ eval_natrec x A' Z' x h K' n' r' v' /\ R v v'.
Proof.
  intros Hneq HA HAA' HZ HK r r' Hr.
  destruct (valid_nat_inputs _ _ _ _ _ _ _ _ _ _ Hneq HA HAA' HZ HK _ _ Hr) as (Hm & Hb & Hk).
  now apply eval_natrec_related.
Qed.

Lemma valid_at_natrec G x h A A' Z Z' K K' M M' i : x <> h ->
  terms_valid ((x,nat_type)::G) (typ i) A A -> terms_valid ((x,nat_type)::G) (typ i) A A' ->
  terms_valid G (inst A x zero) Z Z' ->
  terms_valid ((h,A)::(x,nat_type)::G) (nat_step_type A x) K K' ->
  terms_valid G nat_type M M' -> terms_valid_at i G (inst A x M)
    (natrec x A Z x h K M) (natrec x A' Z' x h K' M').
Proof.
  intros Hneq HA HAA' HZ HK HM r r' Hr.
  destruct (HM _ _ Hr) as (a & a' & j & R & m & m' & Ea & Ea' & HT & Em & Em' & Hm).
  inversion Ea; inversion Ea'; subst. inversion HT; subst.
  destruct (valid_nat_elimination _ _ _ _ _ _ _ _ _ _ Hneq HA HAA' HZ HK _ _ Hr _ _ Hm) as
    (b & b' & S & v & v' & Eb & Eb' & HS & Ev & Ev' & Hvv).
  pose proof (environments_related_refl _ _ _ (environments_related_sym _ _ _ Hr)) as Hrr.
  destruct (HM _ _ Hrr) as (c & c' & k & T & n & n' & Ec & Ec' & HT' & En & En' & Hnn).
  inversion Ec; inversion Ec'; subst. inversion HT'; subst.
  assert (m' = n') by eauto using eval_exp_unique. subst n'.
  pose proof (value_trans _ natural_values_per _ _ _ Hm (value_sym _ natural_values_per _ _ Hnn)) as Hmn.
  destruct (valid_nat_motive _ _ _ _ _ _ _ Hr HA _ _ Hmn) as (d & d' & U & Ed & Ed' & HU).
  assert (d = b) by eauto using eval_exp_unique. subst d.
  exists b, d', U, v, v'. split; [eapply eval_inst; eassumption|].
  split; [eapply eval_inst; eassumption|]. split; [exact HU|].
  split; [eapply ee_natrec; eassumption|]. split; [eapply ee_natrec; eassumption|].
  now apply (type_at_same_left _ _ _ _ _ _ _ HS HU).
Qed.

Lemma eval_eq_ctx_type A x y r a u v : x <> y -> eval_exp A r a ->
  eval_exp (eq_ty (explicit A (compose weaken weaken)) (var x) (var y))
    ((y,v)::(x,u)::r) (d_eq a u v).
Proof.
  intros Hxy HA; apply ee_eq.
  - eapply ee_sub; [|exact HA]. eapply es_comp with (rg := (x,u)::r); apply es_wk.
  - apply ee_var. simpl. apply Nat.eqb_neq in Hxy. now rewrite Hxy, Nat.eqb_refl.
  - apply ee_var. simpl. now rewrite Nat.eqb_refl.
Qed.

Lemma valid_eq_context G A x y q i a a' R r r' u u' v v' p p' : x <> y ->
  environments_related G r r' -> eval_exp A r a -> eval_exp A r' a' -> type_at i a a' R ->
  R u u' -> R v v' -> equality_values R u v u' v' p p' ->
  environments_related (eq_ctx G A x y q)
    ((q,p)::(y,v)::(x,u)::r) ((q,p')::(y,v')::(x,u')::r').
Proof.
  intros Hxy Hr EA EA' HT HU HV HP. unfold eq_ctx.
  assert (HX : environments_related ((x,A)::G) ((x,u)::r) ((x,u')::r')) by
    (eapply er_cons; eassumption).
  assert (HY : environments_related ((y,explicit A weaken)::(x,A)::G)
    ((y,v)::(x,u)::r) ((y,v')::(x,u')::r')).
  { eapply er_cons; [exact HX|eapply ee_sub; [apply es_wk|exact EA]|
      eapply ee_sub; [apply es_wk|exact EA']|exact HT|exact HV]. }
  eapply er_cons; [exact HY | apply eval_eq_ctx_type; eassumption |
    apply eval_eq_ctx_type; eassumption | apply st_eq; eassumption | exact HP].
Qed.

Lemma eval_eq_branch A B x y q r m c :
  eval_exp B ((q,d_refl m)::(y,m)::(x,m)::r) c ->
  eval_exp (eq_branch_type A B x y q) ((x,m)::r) c.
Proof.
  intro EB. unfold eq_branch_type. eapply ee_sub; [|exact EB].
  apply es_ext.
  - apply es_ext; [apply es_id|]. apply ee_var. simpl. now rewrite Nat.eqb_refl.
  - apply ee_refl, ee_var. simpl. now rewrite Nat.eqb_refl.
Qed.

Lemma eval_eq_result B x y q U V P r u v p b :
  eval_exp U r u -> eval_exp V r v -> eval_exp P r p ->
  eval_exp B ((q,p)::(y,v)::(x,u)::r) b -> eval_exp (eq_result B identity x y q U V P) r b.
Proof.
  intros EU EV EP EB. unfold eq_result.
  eapply ee_sub; [|exact EB]. apply es_ext; [|exact EP].
  apply es_ext; [|exact EV]. apply es_ext; [apply es_id|exact EU].
Qed.

Lemma valid_eq_branch_evaluation G A x y q B BR BR' j r r' a a' i R m m' :
  environments_related G r r' -> eval_exp A r a -> eval_exp A r' a' -> type_at i a a' R -> R m m' ->
  terms_valid ((x,A)::G) (eq_branch_type A B x y q) BR BR' ->
  terms_valid (eq_ctx G A x y q) (typ j) B B -> x <> y ->
  exists b b' S v v',
    eval_exp B ((q,d_refl m)::(y,m)::(x,m)::r) b /\
    eval_exp B ((q,d_refl m')::(y,m')::(x,m')::r') b' /\ type_at j b b' S /\
    eval_exp BR ((x,m)::r) v /\ eval_exp BR' ((x,m')::r') v' /\ S v v'.
Proof.
  intros Hr Ea Ea' HT Hm HBR HB Hxy.
  assert (Hx : environments_related ((x,A)::G) ((x,m)::r) ((x,m')::r')) by
    (eapply er_cons; eassumption).
  destruct (HBR _ _ Hx) as (c & c' & l & T & v & v' & Ec & Ec' & HU & Ev & Ev' & Hvv).
  assert (Hq : environments_related (eq_ctx G A x y q)
      ((q,d_refl m)::(y,m)::(x,m)::r) ((q,d_refl m')::(y,m')::(x,m')::r')).
  { eapply valid_eq_context; try eassumption. now apply ev_refl. }
  destruct (valid_type_evaluations _ _ _ _ _ _ HB Hq) as (b & b' & S & Eb & Eb' & HS).
  pose proof (eval_exp_unique _ _ _ _ (eval_eq_branch A B x y q r m b Eb) Ec) as Heq. subst c.
  exists b, b', S, v, v'. repeat split; try assumption.
  now apply (type_at_same_left _ _ _ _ _ _ _ HU HS).
Qed.

Lemma valid_neutral_eq_readback G A x y q B B' BR BR' i j h r r' a a' b' R R0 u u' v v' k k' :
  x <> y -> environments_related G r r' -> eval_exp A r a -> eval_exp A r' b' ->
  type_at i a a' R -> type_at h a b' R0 -> R u u' -> R v v' -> neutral_relation k k' ->
  terms_valid (eq_ctx G A x y q) (typ j) B B' ->
  terms_valid ((x,A)::G) (eq_branch_type A B x y q) BR BR' ->
  neutral_relation (d_eqrec r a x y q B x BR u v k) (d_eqrec r' a' x y q B' x BR' u' v' k').
Proof.
  intros Hxy Hr Ea Ea' HT HT0 Hu Hv Hk HB HBR s.
  destruct (type_at_readback _ _ _ _ HT) as [Hty [Hnf Href]].
  destruct (Hty s) as (TA & RA & RA').
  destruct (Hnf _ _ Hu s) as (U & RU & RU'). destruct (Hnf _ _ Hv s) as (V & RV & RV').
  destruct (Hk s) as (N & RN & RN').
  set (l := reflect_at a s). set (l' := reflect_at a' s).
  set (m := reflect_at a (under s)). set (m' := reflect_at a' (under s)).
  assert (Hrel : related_relations R R0) by eauto using type_at_same_left.
  assert (Hl : R0 l l') by (apply Hrel, Href, neutral_var_related).
  assert (Hm : R0 m m') by (apply Hrel, Href, neutral_var_related).
  set (e := reflect_at (d_eq a l m) (under (under s))).
  set (e' := reflect_at (d_eq a' l' m') (under (under s))).
  assert (He : equality_values R0 l m l' m' e e') by (apply ev_neut, neutral_value_intro, neutral_var_related).
  pose proof (valid_eq_context _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hr Ea Ea' HT0 Hl Hm He) as Henv.
  destruct (valid_type_evaluations _ _ _ _ _ _ HB Henv) as (c & c' & T & Ec & Ec' & HC).
  destruct (proj1 (type_at_readback _ _ _ _ HC) (under (under (under s)))) as (C & RC & RC').
  assert (Hrefl : equality_values R0 l l l' l' (d_refl l) (d_refl l')) by now apply ev_refl.
  pose proof (valid_eq_context _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hr Ea Ea' HT0 Hl Hl Hrefl) as Henvb.
  destruct (valid_type_evaluations _ _ _ _ _ _ HB Henvb) as (b & c0' & S & Eb & Eb' & HS).
  pose proof (er_cons _ _ _ x _ _ _ _ _ _ _ Hr Ea Ea' HT0 Hl) as Hx.
  destruct (HBR _ _ Hx) as (d & d' & j' & F & w & w' & Ed & Ed' & HF & Ew & Ew' & Hw).
  pose proof (eval_exp_unique _ _ _ _ (eval_eq_branch A B x y q r l b Eb) Ed) as Heq. subst d.
  apply (type_at_same_left _ _ _ _ _ _ _ HF HS) in Hw.
  destruct (proj1 (proj2 (type_at_readback _ _ _ _ HS)) _ _ Hw (under s)) as (W & RW & RW').
  exists (ne_eqrec TA (fresh s) (fresh (under s)) (fresh (under (under s))) C (fresh s) W U V N).
  split; eapply re_eqrec; eassumption.
Qed.

Lemma valid_at_eqrec G A x y q B BR U V P i j : x <> y ->
  terms_valid (eq_ctx G A x y q) (typ j) B B ->
  terms_valid ((x,A)::G) (eq_branch_type A B x y q) BR BR ->
  terms_valid_at i G (eq_ty A U V) P P ->
  terms_valid_at j G (eq_result B identity x y q U V P)
    (eqrec A x y q B x BR U V P) (eqrec A x y q B x BR U V P).
Proof.
  intros Hxy HB HBR HP r r' Hr.
  destruct (HP _ _ Hr) as (d & d' & T & p & p' & Ed & Ed' & HT & Ep & Ep' & Hp).
  inversion Ed as [ | | | | | | | | | | | | | A0 U0 V0 r0 a u v Ea Eu Ev | | | ];
    inversion Ed' as [ | | | | | | | | | | | | | A1 U1 V1 r1 a' u' v' Ea' Eu' Ev' | | | ]; subst.
  assert (Hbase : exists R, T = equality_values R u v u' v' /\ type_at i a a' R /\ R u u' /\ R v v').
  { inversion HT; subst. eauto 10. }
  destruct Hbase as (R & -> & HR & Hu & Hv).
  pose proof (valid_eq_context _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hr Ea Ea' HR Hu Hv Hp) as Henv.
  destruct (valid_type_evaluations _ _ _ _ _ _ HB Henv) as (b & b' & S & Eb & Eb' & HS).
  destruct Hp as [w w' Hww Huw Hvw Hwu Hwv | p p' Hn].
  - destruct (valid_eq_branch_evaluation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hr Ea Ea' HR Hww HBR HB Hxy) as (c & c' & X & z & z' & Ec & Ec' & HX & Ez & Ez' & Hzz).
    assert (Hw : equality_values R w w u' v' (d_refl w) (d_refl w')) by now apply ev_refl.
    pose proof (valid_eq_context _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hr Ea Ea' HR Hwu Hwv Hw) as Henv'.
    destruct (valid_type_evaluations _ _ _ _ _ _ HB Henv') as (c0 & b0' & Y & Ec0 & Eb0' & HY).
    assert (c0 = c) by eauto using eval_exp_unique. subst c0.
    assert (b0' = b') by eauto using eval_exp_unique. subst b0'.
    exists b, b', S, z, z'.
    split; [eapply eval_eq_result; eassumption|]. split; [eapply eval_eq_result; eassumption|].
    split; [exact HS|].
    split; [eapply ee_eqrec; try eassumption; now apply eqr_refl|].
    split; [eapply ee_eqrec; try eassumption; now apply eqr_refl|].
    apply (type_at_same_right _ _ _ _ _ _ _ HY HS). now apply (type_at_same_left _ _ _ _ _ _ _ HX HY).
  - destruct Hn as (t & t' & k & k' & -> & -> & Hk).
    exists b, b', S, (d_neut b (d_eqrec r a x y q B x BR u v k)),
      (d_neut b' (d_eqrec r' a' x y q B x BR u' v' k')).
    split; [eapply eval_eq_result; eassumption|]. split; [eapply eval_eq_result; eassumption|].
    split; [exact HS|].
    split; [eapply ee_eqrec; try eassumption; now apply eqr_neut|].
    split; [eapply ee_eqrec; try eassumption; now apply eqr_neut|].
    apply (proj2 (proj2 (type_at_readback _ _ _ _ HS))).
    eapply valid_neutral_eq_readback; eassumption.
Qed.

Definition fixed_valid G A M N := exists i, terms_valid_at i G A M N.

Lemma fixed_to_valid G A M N : fixed_valid G A M N -> terms_valid G A M N.
Proof. intros (i & H). now apply valid_at_to_valid with (i := i). Qed.

Definition context_valid G := forall x A, ctx_lookup x A G -> fixed_valid G A (var x) (var x).

Lemma context_valid_nil : context_valid [].
Proof. intros x A H; inversion H. Qed.

Lemma context_valid_cons G x A i : context_valid G -> terms_valid G (typ i) A A ->
  context_valid ((x,A)::G).
Proof.
  intros HG HA y B H. inversion H; subst.
  - exists i. intros r r' Hr. inversion Hr; subst.
    match goal with
    | Htail : environments_related G ?t ?t',
      HT : type_at ?j ?a ?a' ?R, HM : ?R ?m ?m' |- _ =>
      destruct (valid_type_evaluations _ _ _ _ _ _ HA Htail) as (b & b' & Q & Eb & Eb' & HQ);
      assert (a = b) by eauto using eval_exp_unique; subst a;
      exists b, b', Q, m, m'; repeat split; try assumption;
      first [eapply ee_sub; [constructor|eassumption]
            |apply ee_var; simpl; now rewrite Nat.eqb_refl
            |apply (type_at_same_left _ _ _ _ _ _ _ HT HQ); exact HM]
    end.
  - match goal with Hlookup : ctx_lookup _ _ G |- _ =>
      destruct (HG _ _ Hlookup) as (j & HH)
    end.
    exists j. intros r r' Hr. inversion Hr; subst.
    match goal with Htail : environments_related G _ _ |- _ =>
      destruct (HH _ _ Htail) as (b & b' & Q & z & z' & Eb & Eb' & HQ & Ez & Ez' & Hzz)
    end.
    inversion Ez; inversion Ez'; subst.
    exists b, b', Q, z, z'.
    split; [eapply ee_sub; [apply es_wk|eassumption]|].
    split; [eapply ee_sub; [apply es_wk|eassumption]|].
    split; [exact HQ|].
    match goal with Hneq : _ <> _ |- _ => apply Nat.eqb_neq in Hneq; split;
      [apply ee_var; simpl; rewrite Hneq; assumption|
       split; [apply ee_var; simpl; rewrite Hneq; assumption|exact Hzz]]
    end.
Qed.

Definition context_sub_valid G D := forall r r', environments_related G r r' -> environments_related D r r'.

Lemma context_sub_valid_nil : context_sub_valid [] [].
Proof. firstorder. Qed.

Lemma context_sub_valid_cons G D x A B : context_sub_valid G D -> subtype_valid G A B ->
  context_sub_valid ((x,A)::G) ((x,B)::D).
Proof.
  intros HD (j & k & HAB) r r' Hr; inversion Hr; subst.
  match goal with Htail : environments_related G ?t ?t',
    HT : type_at _ ?a ?a' ?R, HM : ?R ?m ?m' |- _ =>
    destruct (HAB _ _ Htail) as (b & b' & c & c' & Q & S & Eb & Eb' & Ec & Ec' & HQ & HS & Hinc);
    assert (a = b) by eauto using eval_exp_unique; subst b;
    eapply er_cons; [exact (HD _ _ Htail)|exact Ec|exact Ec'|exact HS|apply Hinc];
    exact (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HQ _ _) HM)
  end.
Qed.

Lemma substitutions_valid_subtyp G D D' f g : substitutions_valid G D f g ->
  context_sub_valid D D' -> substitutions_valid G D' f g.
Proof.
  intros H HD r r' Hr. destruct (H _ _ Hr) as (t & t' & Ef & Eg & Ht).
  exists t, t'. repeat split; auto.
Qed.

Lemma substitutions_valid_sym G D f g : substitutions_valid G D f g -> substitutions_valid G D g f.
Proof.
  intros H r r' Hr. destruct (H _ _ (environments_related_sym _ _ _ Hr)) as (t & t' & Ef & Eg & Ht).
  exists t', t. repeat split; eauto using environments_related_sym.
Qed.

Lemma eval_sub_unique f r s s' : eval_sub f r s -> eval_sub f r s' -> s = s'.
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 (proj2 evaluation_unique)))) _ _ _ H _). Qed.

Lemma substitutions_valid_trans G D f g h : substitutions_valid G D f g -> substitutions_valid G D g h ->
  substitutions_valid G D f h.
Proof.
  intros H H' r r' Hr.
  destruct (H _ _ Hr) as (t & t' & Ef & Eg & Ht).
  pose proof (environments_related_refl _ _ _ (environments_related_sym _ _ _ Hr)) as Hrr.
  destruct (H' _ _ Hrr) as (u & u' & Eg' & Eh & Hu).
  assert (t' = u) by eauto using eval_sub_unique. subst u.
  exists t, u'. repeat split; eauto using environments_related_trans.
Qed.

Lemma valid_at_pair G A A' x B B' M M' N N' i j k :
  terms_valid G (typ i) A A -> terms_valid ((x,A)::G) (typ i) B B ->
  terms_valid_at j G A M M' -> terms_valid_at k G (inst B x M) N N' ->
  terms_valid_at i G (sigma A x B) (pair M A N x B) (pair M' A' N' x B').
Proof.
  intros HA HB HM HN r r' Hr.
  destruct (valid_type_family _ _ _ _ _ _ _ _ _ Hr HA HA HB) as (a & a' & R & S & Ea & Ea' & HR & HS).
  destruct (HM _ _ Hr) as (c & c' & T & m & m' & Ec & Ec' & HT & Em & Em' & Hm).
  assert (c = a) by eauto using eval_exp_unique. subst c.
  apply (type_at_same_left _ _ _ _ _ _ _ HT HR) in Hm.
  destruct (HS _ _ Hm) as (b & b' & U & Eb & Eb' & HU & Hrel).
  destruct (HN _ _ Hr) as (d & d' & V & n & n' & Ed & Ed' & HV & En & En' & Hn).
  assert (d = b) by (eapply eval_exp_unique; [exact Ed|eapply eval_inst; eassumption]). subst d.
  exists (d_sigma a r x B), (d_sigma a' r' x B), (pair_values R S), (d_pair m n), (d_pair m' n').
  split; [now constructor|]. split; [now constructor|]. split; [now apply st_sigma|].
  split; [now constructor|]. split; [now constructor|].
  exists m, m', n, n'. repeat split; try constructor; try assumption.
  apply Hrel. now apply (type_at_same_left _ _ _ _ _ _ _ HV HU).
Qed.

Definition same_evaluation M N := forall r v, eval_exp M r v -> eval_exp N r v.

Lemma fixed_rewrite G A B M N M' N' : fixed_valid G A M N ->
  same_evaluation A B -> same_evaluation M M' -> same_evaluation N N' -> fixed_valid G B M' N'.
Proof.
  intros (i & H) HA HM HN. exists i. intros r r' Hr.
  destruct (H _ _ Hr) as (a & a' & R & m & n & Ea & Ea' & HT & Em & En & Hmn).
  exists a, a', R, m, n. repeat split; auto.
Qed.

Lemma same_evaluation_refl M : same_evaluation M M.
Proof. firstorder. Qed.

Lemma eval_id_backward M : same_evaluation M (explicit M identity).
Proof. intros r v H; eapply ee_sub; [constructor|exact H]. Qed.

Lemma eval_comp_backward M f g : same_evaluation (explicit (explicit M f) g) (explicit M (compose f g)).
Proof.
  intros r v H. inversion H; subst.
  match goal with Hs : eval_exp (explicit M f) _ _ |- _ => inversion Hs; subst end.
  eapply ee_sub; [eapply es_comp; eassumption|eassumption].
Qed.

Lemma eval_inst_sub_forward B x N f :
  same_evaluation (explicit (inst B x N) f) (explicit B (extend f x (explicit N f))).
Proof.
  intros r v H. unfold inst in H. inversion H; subst.
  match goal with HB : eval_exp (explicit B _) _ _ |- _ => inversion HB; subst end.
  match goal with Hs : eval_sub (extend identity _ _) _ _ |- _ => inversion Hs; subst end.
  match goal with Hs : eval_sub identity _ _ |- _ => inversion Hs; subst end.
  eapply ee_sub; [eapply es_ext; [eassumption|eapply ee_sub; eassumption]|eassumption].
Qed.

Lemma eval_app_sub_forward M N f : same_evaluation
  (explicit (NamedSurface.app M N) f) (NamedSurface.app (explicit M f) (explicit N f)).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (NamedSurface.app _ _) _ _ |- _ => inversion H0; subst end.
  eapply ee_app; [eapply ee_sub; eassumption |eapply ee_sub; eassumption|eassumption].
Qed.

Lemma eval_fst_sub_forward M f : same_evaluation (explicit (fst_tm M) f) (fst_tm (explicit M f)).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (fst_tm _) _ _ |- _ => inversion H0; subst end.
  eapply ee_fst; [eapply ee_sub; eassumption|eassumption].
Qed.

Lemma eval_snd_sub_forward M f : same_evaluation (explicit (snd_tm M) f) (snd_tm (explicit M f)).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (snd_tm _) _ _ |- _ => inversion H0; subst end.
  eapply ee_snd; [eapply ee_sub; eassumption|eassumption].
Qed.

Lemma eval_snd_type_sub_forward B x M f : same_evaluation
  (explicit (inst B x (fst_tm M)) f) (explicit B (extend f x (fst_tm (explicit M f)))).
Proof.
  intros r v H. apply eval_inst_sub_forward in H. inversion H; subst.
  match goal with Hs : eval_sub (extend _ _ _) _ _ |- _ => inversion Hs; subst end.
  eapply ee_sub; [eapply es_ext; [eassumption|apply eval_fst_sub_forward; eassumption]|eassumption].
Qed.

Lemma eval_eq_sub_forward A U V f : same_evaluation
  (explicit (eq_ty A U V) f) (eq_ty (explicit A f) (explicit U f) (explicit V f)).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (eq_ty _ _ _) _ _ |- _ => inversion H0; subst end.
  eapply ee_eq; eapply ee_sub; eassumption.
Qed.

Lemma eval_refl_sub_forward A U f : same_evaluation
  (explicit (refl_tm A U) f) (refl_tm (explicit A f) (explicit U f)).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (refl_tm _ _) _ _ |- _ => inversion H0; subst end.
  eapply ee_refl. eapply ee_sub; eassumption.
Qed.

Lemma eval_pair_sub_forward A x B M N f : same_evaluation
  (explicit (pair M A N x B) f) (pair (explicit M f) (explicit A f) (explicit N f) x (explicit B (lift_sub f x))).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (pair _ _ _ _ _) _ _ |- _ => inversion H0; subst end.
  eapply ee_pair; eapply ee_sub; eassumption.
Qed.

Lemma eval_succ_sub_forward M f : same_evaluation (explicit (succ M) f) (succ (explicit M f)).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (succ _) _ _ |- _ => inversion H0; subst end.
  eapply ee_succ. eapply ee_sub; eassumption.
Qed.

Lemma eval_univ_sub_forward i f : same_evaluation (explicit (typ i) f) (typ i).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (typ _) _ _ |- _ => inversion H0; subst; constructor end.
Qed.

Lemma eval_nat_sub_forward f : same_evaluation (explicit nat_type f) nat_type.
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp nat_type _ _ |- _ => inversion H0; subst; constructor end.
Qed.

Lemma eval_zero_sub_forward f : same_evaluation (explicit zero f) zero.
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp zero _ _ |- _ => inversion H0; subst; constructor end.
Qed.

Lemma eval_beta_forward A x M N : same_evaluation (NamedSurface.app (fn A x M) N) (inst M x N).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (fn _ _ _) _ _ |- _ => inversion H0; subst end.
  match goal with H0 : eval_app (d_fn _ _ _) _ _ |- _ => inversion H0; subst end.
  eapply eval_inst; eassumption.
Qed.

Lemma eval_fst_beta_forward A x B M N : same_evaluation (fst_tm (pair M A N x B)) M.
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (pair _ _ _ _ _) _ _ |- _ => inversion H0; subst end.
  match goal with H0 : eval_fst (d_pair _ _) _ |- _ => inversion H0; subst; assumption end.
Qed.

Lemma eval_snd_beta_forward A x B M N : same_evaluation (snd_tm (pair M A N x B)) N.
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (pair _ _ _ _ _) _ _ |- _ => inversion H0; subst end.
  match goal with H0 : eval_snd (d_pair _ _) _ |- _ => inversion H0; subst; assumption end.
Qed.

Lemma eval_nat_beta_zero_forward x A Z h K : same_evaluation (natrec x A Z x h K zero) Z.
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp zero _ _ |- _ => inversion H0; subst end.
  match goal with H0 : eval_natrec _ _ _ _ _ _ d_zero _ _ |- _ => inversion H0; subst; assumption end.
Qed.

Lemma eval_nat_beta_succ_forward x A Z h K M : same_evaluation
  (natrec x A Z x h K (succ M)) (explicit K (extend (extend identity x M) h (natrec x A Z x h K M))).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (succ M) _ _ |- _ => inversion H0; subst end.
  match goal with H0 : eval_natrec _ _ _ _ _ _ (d_succ _) _ _ |- _ => inversion H0; subst end.
  eapply ee_sub; [|eassumption]. eapply es_ext; [|eapply ee_natrec; eassumption].
  eapply es_ext; [constructor|eassumption].
Qed.

Lemma eval_eqrec_beta_forward A x y q B BR U : same_evaluation
  (eqrec A x y q B x BR U U (refl_tm A U)) (inst BR x U).
Proof.
  intros r v H; inversion H; subst.
  match goal with H0 : eval_exp (refl_tm _ _) _ _ |- _ => inversion H0; subst end.
  match goal with H0 : eval_eqrec _ _ _ _ _ _ _ _ _ (d_refl _) _ _ |- _ => inversion H0; subst end.
  eapply eval_inst; eassumption.
Qed.

Definition same_sub_evaluation f g := forall r s, eval_sub f r s -> eval_sub g r s.

Lemma subst_valid_rewrite G D f g f' g' : substitutions_valid G D f g ->
  same_sub_evaluation f f' -> same_sub_evaluation g g' -> substitutions_valid G D f' g'.
Proof.
  intros H Hf Hg r r' Hr. destruct (H _ _ Hr) as (u & u' & Ef & Eg & Hu).
  exists u, u'. split; [apply Hf, Ef|]. split; [apply Hg, Eg|exact Hu].
Qed.

Lemma same_sub_refl f : same_sub_evaluation f f.
Proof. firstorder. Qed.

Lemma eval_sub_id_l_backward f : same_sub_evaluation f (compose f identity).
Proof. intros r s H; eapply es_comp; [constructor|exact H]. Qed.

Lemma eval_sub_id_r_backward f : same_sub_evaluation f (compose identity f).
Proof. intros r s H; eapply es_comp; [exact H|constructor]. Qed.

Lemma eval_sub_assoc_forward f g h : same_sub_evaluation
  (compose (compose f g) h) (compose f (compose g h)).
Proof.
  intros r s H; inversion H; subst.
  match goal with H0 : eval_sub (compose f g) _ _ |- _ => inversion H0; subst end.
  eapply es_comp; [eapply es_comp; eassumption|eassumption].
Qed.

Lemma eval_sub_ext_comp_forward f x M g : same_sub_evaluation
  (compose (extend f x M) g) (extend (compose f g) x (explicit M g)).
Proof.
  intros r s H; inversion H; subst.
  match goal with H0 : eval_sub (extend f x M) _ _ |- _ => inversion H0; subst end.
  eapply es_ext; [eapply es_comp; eassumption|eapply ee_sub; eassumption].
Qed.

Lemma eval_sub_drop_forward f x M : same_sub_evaluation (compose weaken (extend f x M)) f.
Proof.
  intros r s H; inversion H; subst.
  match goal with H0 : eval_sub (extend f x M) _ _ |- _ => inversion H0; subst end.
  match goal with H0 : eval_sub weaken _ _ |- _ => inversion H0; subst; assumption end.
Qed.

Lemma subst_valid_eta G D x A f : substitutions_valid G ((x,A)::D) f f ->
  substitutions_valid G ((x,A)::D) f (extend (compose weaken f) x (explicit (var x) f)).
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (u & u' & Ef & Ef' & Hu).
  inversion Hu; subst.
  eexists _, _; split; [exact Ef|]. split; [|exact Hu].
  apply es_ext.
  - eapply es_comp; [exact Ef'|apply es_wk].
  - eapply ee_sub; [exact Ef'|]. apply ee_var. simpl. now rewrite Nat.eqb_refl.
Qed.

Lemma lookup_name_in_context G x A : ctx_lookup x A G -> In x (names G).
Proof. intro H; induction H; simpl; auto. Qed.

Lemma eval_here_backward G D f x A M : substitutions_valid G D f f -> fixed_valid G (explicit A f) M M ->
  fixed_valid G (explicit A f) (explicit (var x) (extend f x M)) M.
Proof.
  intros Hf (i & H); exists i; intros r r' Hr.
  destruct (H _ _ Hr) as (a & a' & R & m & m' & Ea & Ea' & HT & Em & Em' & Hm).
  destruct (Hf _ _ Hr) as (t & t' & Ef & Ef' & Ht).
  exists a, a', R, m, m'. repeat split; try assumption.
  eapply ee_sub; [eapply es_ext; eassumption|]. apply ee_var; simpl; now rewrite Nat.eqb_refl.
Qed.

Lemma eval_there_backward G D f x y A M B : x <> y -> substitutions_valid G D f f ->
  fixed_valid G (explicit A f) M M -> fixed_valid G (explicit B f) (explicit (var y) f) (explicit (var y) f) ->
  fixed_valid G (explicit B f) (explicit (var y) (extend f x M)) (explicit (var y) f).
Proof.
  intros Hxy Hf (j & HM) (i & H); exists i; intros r r' Hr.
  destruct (H _ _ Hr) as (a & a' & R & m & m' & Ea & Ea' & HT & Em & Em' & Hm).
  destruct (HM _ _ Hr) as (b & b' & Q & n & n' & Eb & Eb' & HU & En & En' & Hn).
  inversion Em; subst.
  exists a, a', R, m, m'. repeat split; try assumption.
  eapply ee_sub; [eapply es_ext; eassumption|]. apply ee_var. simpl.
  assert (y <> x) by congruence. apply Nat.eqb_neq in H0. rewrite H0.
  match goal with H0 : eval_exp (var _) _ _ |- _ => inversion H0; assumption end.
Qed.

Lemma eval_wk_backward G x y A B : x <> y -> fixed_valid ((x,B)::G) (explicit A weaken) (var y) (var y) ->
  fixed_valid ((x,B)::G) (explicit A weaken) (explicit (var y) weaken) (var y).
Proof.
  intros Hxy (i & H); exists i; intros r r' Hr.
  destruct (H _ _ Hr) as (a & a' & R & m & m' & Ea & Ea' & HT & Em & Em' & Hm).
  inversion Hr; subst. inversion Em; subst.
  exists a, a', R, m, m'. repeat split; try assumption.
  eapply ee_sub; [apply es_wk|]. apply ee_var.
  assert (y <> x) by congruence.
  match goal with Hneq : y <> x, E : lookup_name y ((x,_)::_) = _ |- _ =>
    apply Nat.eqb_neq in Hneq; simpl in E; now rewrite Hneq in E
  end.
Qed.

Lemma valid_at_eta G A x B M i : terms_valid_at i G (pi A x B) M M ->
  terms_valid_at i G (pi A x B) M (fn A x (NamedSurface.app (explicit M weaken) (var x))).
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (p & p' & T & m & m' & Ep & Ep' & HT & Em & Em' & Hm).
  inversion Ep; inversion Ep'; subst.
  destruct (type_at_pi_inv _ _ _ _ _ _ _ _ _ _ HT) as (R & S & -> & HR & HS).
  eexists _, _, _, m, (d_fn r' x (NamedSurface.app (explicit M weaken) (var x))).
  repeat split; try eassumption; [constructor|].
  intros u u' Hu. destruct (Hm _ _ Hu) as (v & v' & E & E' & Hv).
  exists v, v'. split; [exact E|]. split; [|exact Hv].
  apply ea_fn. eapply ee_app; [eapply ee_sub; [apply es_wk|exact Em']| |exact E'].
  apply ee_var; simpl; now rewrite Nat.eqb_refl.
Qed.

Lemma valid_at_sigma_eta G A x B M i : terms_valid_at i G (sigma A x B) M M ->
  terms_valid_at i G (sigma A x B) M (pair (fst_tm M) A (snd_tm M) x B).
Proof.
  intros H r r' Hr. destruct (H _ _ Hr) as (p & p' & T & m & m' & Ep & Ep' & HT & Em & Em' & Hm).
  inversion Ep; inversion Ep'; subst.
  destruct (type_at_sigma_inv _ _ _ _ _ _ _ _ _ _ HT) as (R & S & -> & HR & HS).
  destruct Hm as (u & u' & v & v' & Fu & Fu' & Hu & Fv & Fv' & Hv).
  eexists _, _, _, m, (d_pair u' v'). repeat split; try eassumption.
  - eapply ee_pair; [eapply ee_fst | eapply ee_snd]; eassumption.
  - exists u, u', v, v'. repeat split; try assumption; constructor.
Qed.

Lemma eval_sub_lift f r s x u : eval_sub f r s ->
  eval_sub (lift_sub f x) ((x,u)::r) ((x,u)::s).
Proof.
  intro E. unfold lift_sub. apply es_ext.
  - eapply es_comp; [apply es_wk|exact E].
  - apply ee_var; simpl; now rewrite Nat.eqb_refl.
Qed.

Lemma semantic_family_lift_right L i r r' s' x y B B' f R S :
  eval_sub f r' s' ->
  semantic_family L i (fun m b => eval_exp B ((x,m)::r) b) (fun m b => eval_exp B' ((y,m)::s') b) R S ->
  semantic_family L i (fun m b => eval_exp B ((x,m)::r) b)
    (fun m b => eval_exp (explicit B' (lift_sub f y)) ((y,m)::r') b) R S.
Proof.
  intros E H m m' Hm. destruct (H _ _ Hm) as (b & b' & T & Eb & Eb' & HT & Hrel).
  exists b, b', T. split; [exact Eb|]. split; [|tauto].
  eapply ee_sub; [apply eval_sub_lift; exact E|exact Eb'].
Qed.

Lemma valid_at_pi_sub G D f A x B i : substitutions_valid G D f f -> terms_valid D (typ i) A A ->
  terms_valid ((x,A)::D) (typ i) B B ->
  terms_valid_at (S i) G (typ i) (explicit (pi A x B) f) (pi (explicit A f) x (explicit B (lift_sub f x))).
Proof.
  intros Hf HA HB. apply make_valid_universe. intros r r' Hr.
  destruct (Hf _ _ Hr) as (s & s' & Es & Es' & Hs).
  destruct (valid_type_family _ _ _ _ _ _ _ _ _ Hs HA HA HB) as (a & a' & R & S & Ea & Ea' & HR & HS).
  exists (d_pi a s x B), (d_pi a' r' x (explicit B (lift_sub f x))), (function_values R S).
  split; [eapply ee_sub; [exact Es|now constructor]|].
  split; [apply ee_pi; eapply ee_sub; [exact Es'|exact Ea']|].
  apply st_pi; [exact HR|eapply semantic_family_lift_right; eassumption].
Qed.

Lemma valid_at_sigma_sub G D f A x B i : substitutions_valid G D f f -> terms_valid D (typ i) A A ->
  terms_valid ((x,A)::D) (typ i) B B ->
  terms_valid_at (S i) G (typ i) (explicit (sigma A x B) f) (sigma (explicit A f) x (explicit B (lift_sub f x))).
Proof.
  intros Hf HA HB. apply make_valid_universe. intros r r' Hr.
  destruct (Hf _ _ Hr) as (s & s' & Es & Es' & Hs).
  destruct (valid_type_family _ _ _ _ _ _ _ _ _ Hs HA HA HB) as (a & a' & R & S & Ea & Ea' & HR & HS).
  exists (d_sigma a s x B), (d_sigma a' r' x (explicit B (lift_sub f x))), (pair_values R S).
  split; [eapply ee_sub; [exact Es|now constructor]|].
  split; [apply ee_sigma; eapply ee_sub; [exact Es'|exact Ea']|].
  apply st_sigma; [exact HR|eapply semantic_family_lift_right; eassumption].
Qed.

Lemma valid_at_fn_sub G D f A x B M i : substitutions_valid G D f f ->
  terms_valid_at i D (pi A x B) (fn A x M) (fn A x M) ->
  terms_valid_at i G (explicit (pi A x B) f)
    (explicit (fn A x M) f) (fn (explicit A f) x (explicit M (lift_sub f x))).
Proof.
  intros Hf HF r r' Hr. destruct (Hf _ _ Hr) as (s & s' & Es & Es' & Hs).
  destruct (HF _ _ Hs) as (p & p' & T & m & m' & Ep & Ep' & HT & Em & Em' & Hm).
  inversion Ep; inversion Ep'; inversion Em; inversion Em'; subst.
  destruct (type_at_pi_inv _ _ _ _ _ _ _ _ _ _ HT) as (R & S & -> & HR & HS).
  eexists _, _, _, (d_fn s x M), (d_fn r' x (explicit M (lift_sub f x))).
  split; [eapply ee_sub; eassumption|]. split; [eapply ee_sub; eassumption|]. split; [exact HT|].
  split; [eapply ee_sub; [exact Es|constructor]|]. split; [constructor|].
  intros u u' Hu. destruct (Hm _ _ Hu) as (v & v' & E & E' & Hv).
  exists v, v'. split; [exact E|]. split; [|exact Hv].
  inversion E'; subst. apply ea_fn. eapply ee_sub;
    [exact (eval_sub_lift _ _ _ _ _ Es')|eassumption].
Qed.

Lemma new_context_head_distinct G A x y : new ((x,A)::G) y -> x <> y.
Proof. unfold new, names; simpl; tauto. Qed.

Lemma new_distinct_lookup G x y A : new G x -> ctx_lookup y A G -> x <> y.
Proof. intros Hnew Hvar ->. apply Hnew. now apply lookup_name_in_context in Hvar. Qed.

Lemma fixed_at i G A M N : terms_valid_at i G A M N -> fixed_valid G A M N.
Proof. intro H; now exists i. Qed.

Lemma fixed_valid_sub G D f g A M N : substitutions_valid G D f g -> fixed_valid D A M N ->
  fixed_valid G (explicit A f) (explicit M f) (explicit N g).
Proof. intros Hf (i & H); exists i; eauto using valid_at_sub. Qed.

Lemma fixed_valid_subtyp G A B M N : fixed_valid G A M N -> subtype_valid G A B -> fixed_valid G B M N.
Proof. intros (i & H) (j & k & Hsub); exists k; eauto using valid_at_subtyp. Qed.

Lemma fixed_valid_sub_univ G D f M N i : substitutions_valid G D f f -> fixed_valid D (typ i) M N ->
  fixed_valid G (typ i) (explicit M f) (explicit N f).
Proof.
  intros Hf H. eapply fixed_rewrite;
    [eapply fixed_valid_sub; eassumption|apply eval_univ_sub_forward|
      apply same_evaluation_refl|apply same_evaluation_refl].
Qed.

Lemma eval_nat_type_with_sub G D f M N : substitutions_valid G D f f -> fixed_valid D nat_type M N ->
  fixed_valid G nat_type (explicit M f) (explicit N f).
Proof.
  intros Hf H. eapply fixed_rewrite;
    [eapply fixed_valid_sub; eassumption|apply eval_nat_sub_forward|
      apply same_evaluation_refl|apply same_evaluation_refl].
Qed.

Lemma fixed_valid_sym G A M N : fixed_valid G A M N -> fixed_valid G A N M.
Proof. intros (i & H); exists i; now apply valid_at_sym. Qed.

Lemma fixed_valid_trans G A M N O : fixed_valid G A M N -> fixed_valid G A N O -> fixed_valid G A M O.
Proof. intros (i & H) (j & H'); exists i; eauto using valid_at_trans. Qed.

Lemma fixed_valid_self_l G A M N : fixed_valid G A M N -> fixed_valid G A M M.
Proof. intro H; eauto using fixed_valid_trans, fixed_valid_sym. Qed.

Lemma fixed_valid_alpha G A B M M' N N' : fixed_valid G A M N ->
  alpha [] A B -> alpha [] M M' -> alpha [] N N' -> fixed_valid G B M' N'.
Proof. intros (i & H) HA HM HN; exists i; eauto using valid_at_alpha. Qed.

Lemma valid_eq_elimination G A x y q B B' BR BR' j i h
    r r' a a' a0' R R0 u u' v v' p p' :
  x <> y -> environments_related G r r' -> eval_exp A r a -> eval_exp A r' a0' ->
  type_at i a a' R -> type_at h a a0' R0 ->
  R0 u u' -> R0 v v' -> equality_values R0 u v u' v' p p' ->
  terms_valid (eq_ctx G A x y q) (typ j) B B ->
  terms_valid (eq_ctx G A x y q) (typ j) B B' ->
  terms_valid ((x,A)::G) (eq_branch_type A B x y q) BR BR' ->
  exists b b' S z z', eval_exp B ((q,p)::(y,v)::(x,u)::r) b /\
    eval_exp B' ((q,p')::(y,v')::(x,u')::r') b' /\ type_at j b b' S /\
    eval_eqrec a x y q B x BR u v p r z /\
    eval_eqrec a' x y q B' x BR' u' v' p' r' z' /\ S z z'.
Proof.
  intros Hxy Hr Ea Ea' HT HT0 Hu Hv Hp HB HBB' HBR.
  pose proof (valid_eq_context _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hr Ea Ea' HT0 Hu Hv Hp) as Henv.
  destruct (valid_type_evaluations _ _ _ _ _ _ HBB' Henv) as (b & b' & S & Eb & Eb' & HS).
  destruct Hp as [w w' Hww Huw Hvw Hwu Hwv | p p' Hn].
  - destruct (valid_eq_branch_evaluation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hr Ea Ea' HT0 Hww HBR HB Hxy) as (c & c' & X & z & z' & Ec & Ec' & HX & Ez & Ez' & Hzz).
    assert (Hw : equality_values R0 w w u' v' (d_refl w) (d_refl w')) by now apply ev_refl.
    pose proof (valid_eq_context _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hr Ea Ea' HT0 Hwu Hwv Hw) as Henv'.
    destruct (valid_type_evaluations _ _ _ _ _ _ HBB' Henv') as (c0 & b0' & Y & Ec0 & Eb0' & HY).
    assert (c0 = c) by eauto using eval_exp_unique. subst c0.
    assert (b0' = b') by eauto using eval_exp_unique. subst b0'.
    exists b, b', S, z, z'. split; [exact Eb|]. split; [exact Eb'|]. split; [exact HS|].
    split; [now apply eqr_refl|]. split; [now apply eqr_refl|].
    apply (type_at_same_right _ _ _ _ _ _ _ HY HS). now apply (type_at_same_left _ _ _ _ _ _ _ HX HY).
  - destruct Hn as (t & t' & k & k' & -> & -> & Hk).
    exists b, b', S, (d_neut b (d_eqrec r a x y q B x BR u v k)),
      (d_neut b' (d_eqrec r' a' x y q B' x BR' u' v' k')).
    split; [exact Eb|]. split; [exact Eb'|]. split; [exact HS|].
    split; [now apply eqr_neut|]. split; [now apply eqr_neut|].
    apply (proj2 (proj2 (type_at_readback _ _ _ _ HS))).
    eapply valid_neutral_eq_readback; try eassumption;
      apply (type_at_same_left _ _ _ _ _ _ _ HT0 HT); assumption.
Qed.

Lemma type_at_eq_inv i a a' u v u' v' T :
  type_at i (d_eq a u v) (d_eq a' u' v') T ->
  exists R, T = equality_values R u v u' v' /\ type_at i a a' R /\ R u u' /\ R v v'.
Proof. unfold type_at at 1. intro H; inversion H; subst; eauto 10. Qed.

Lemma valid_eq_arguments G A U V P P' i r r' : environments_related G r r' ->
  terms_valid_at i G (eq_ty A U V) P P' ->
  exists a a' u u' v v' p p' R,
    eval_exp A r a /\ eval_exp A r' a' /\
    eval_exp U r u /\ eval_exp U r' u' /\ eval_exp V r v /\ eval_exp V r' v' /\
    eval_exp P r p /\ eval_exp P' r' p' /\ type_at i a a' R /\ R u u' /\ R v v' /\
    equality_values R u v u' v' p p'.
Proof.
  intros Hr H. destruct (H _ _ Hr) as (b & b' & T & p & p' & Eb & Eb' & HT & Ep & Ep' & Hp).
  inversion Eb as [ | | | | | | | | | | | | | A0 U0 V0 r0 a u v Ea Eu Ev | | | ];
    inversion Eb' as [ | | | | | | | | | | | | | A1 U1 V1 r1 a' u' v' Ea' Eu' Ev' | | | ]; subst.
  destruct (type_at_eq_inv _ _ _ _ _ _ _ _ HT) as (R & -> & HR & Hu & Hv).
  exists a, a', u, u', v, v', p, p', R; tauto.
Qed.

Lemma valid_at_eqrec_cong G A A' x y q B B' BR BR' U U' V V' P P' i j h : x <> y ->
  terms_valid G (typ i) A A' -> terms_valid G A U U' -> terms_valid G A V V' ->
  terms_valid (eq_ctx G A x y q) (typ j) B B' ->
  terms_valid ((x,A)::G) (eq_branch_type A B x y q) BR BR' ->
  terms_valid_at h G (eq_ty A U V) P P' ->
  terms_valid (eq_ctx G A x y q) (typ j) B B ->
  terms_valid_at h G (eq_ty A U V) P P ->
  terms_valid_at j G (eq_result B identity x y q U V P)
    (eqrec A x y q B x BR U V P) (eqrec A' x y q B' x BR' U' V' P').
Proof.
  intros Hxy HAA' HUU' HVV' HBB' HBR HPP' HB HP r r' Hr.
  destruct (valid_eq_arguments _ _ _ _ _ _ _ _ _ Hr HPP') as
    (a & a0' & u & u0' & v & v0' & p & p' & R0 & Ea & Ea0' & Eu & Eu0' & Ev & Ev0' & Ep & Ep' & HR0 & Hu & Hv & Hp).
  destruct (valid_type_evaluations _ _ _ _ _ _ HAA' Hr) as (a0 & a' & R & Ea0 & Ea' & HR).
  assert (a0 = a) by eauto using eval_exp_unique. subst a0.
  destruct (HUU' _ _ Hr) as (a1 & a1' & k & S & u1 & u' & Ea1 & Ea1' & HS & Eu1 & Eu' & Huu').
  destruct (HVV' _ _ Hr) as (a2 & a2' & l & T & v1 & v' & Ea2 & Ea2' & HT & Ev1 & Ev' & Hvv').
  assert (a1 = a) by eauto using eval_exp_unique. subst a1.
  assert (a2 = a) by eauto using eval_exp_unique. subst a2.
  assert (u1 = u) by eauto using eval_exp_unique. subst u1.
  assert (v1 = v) by eauto using eval_exp_unique. subst v1.
  apply (type_at_same_left _ _ _ _ _ _ _ HS HR0) in Huu'.
  apply (type_at_same_left _ _ _ _ _ _ _ HT HR0) in Hvv'.
  pose proof (type_at_value_per _ _ _ _ HR0) as Hper.
  assert (Hp' : equality_values R0 u v u' v' p p').
  { apply (equality_values_compat R0 R0 u v u0' v0' u v u' v');
      [exact Hper | intros m n; tauto | | | | | exact Hp].
    - eapply value_refl_l; eassumption.
    - eapply value_refl_l; eassumption.
    - exact (value_trans _ Hper _ _ _ (value_sym _ Hper _ _ Hu) Huu').
    - exact (value_trans _ Hper _ _ _ (value_sym _ Hper _ _ Hv) Hvv'). }
  destruct (valid_eq_elimination _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hxy Hr Ea Ea0' HR HR0 Huu' Hvv' Hp' HB HBB' HBR) as
    (b & b' & S0 & z & z' & Eb & Eb' & HS0 & Ez & Ez' & Hzz).
  destruct (valid_eq_arguments _ _ _ _ _ _ _ _ _ Hr HP) as
    (c & c' & U0 & U1 & V0 & V1 & p0 & p1 & W & Ec & Ec' & EU0 & EU1 & EV0 & EV1 & Ep0 & Ep1 & HW & HU & HV & HP0).
  pose proof (valid_eq_context _ _ _ _ q _ _ _ _ _ _ _ _ _ _ _ _ Hxy Hr Ec Ec' HW HU HV HP0) as Henv0.
  destruct (valid_type_evaluations _ _ _ _ _ _ HB Henv0) as (d & d' & Q & Ed & Ed' & HQ).
  assert (U0 = u) by eauto using eval_exp_unique. subst U0.
  assert (V0 = v) by eauto using eval_exp_unique. subst V0.
  assert (p0 = p) by eauto using eval_exp_unique. subst p0.
  assert (d = b) by eauto using eval_exp_unique. subst d.
  exists b, d', Q, z, z'.
  split; [eapply eval_eq_result; eassumption|]. split; [eapply eval_eq_result; eassumption|].
  split; [exact HQ|]. split; [exact (ee_eqrec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ea Eu Ev Ep Ez)|].
  split; [exact (ee_eqrec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ea' Eu' Ev' Ep' Ez')|].
  now apply (type_at_same_left _ _ _ _ _ _ _ HS0 HQ).
Qed.

Lemma eval_closure_lift f x M r s m v : eval_sub f r s ->
  eval_exp M ((x,m)::s) v -> eval_exp (explicit M (lift_sub f x)) ((x,m)::r) v.
Proof. intros Ef Em. exact (ee_sub _ _ _ _ _ (eval_sub_lift _ _ _ _ _ Ef) Em). Qed.

Lemma eval_eq_motive_lift f x y q B r s u v p b : eval_sub f r s ->
  eval_exp B ((q,p)::(y,v)::(x,u)::s) b ->
  eval_exp (explicit B (lift_sub (lift_sub (lift_sub f x) y) q)) ((q,p)::(y,v)::(x,u)::r) b.
Proof.
  intros Ef EB. eapply eval_closure_lift; [apply eval_sub_lift, eval_sub_lift; exact Ef|exact EB].
Qed.

Lemma read_ne_eqrec_lift f a x y q B BR u v k r s G W :
  eval_sub f r s -> read_ne G (d_eqrec s a x y q B x BR u v k) W ->
  read_ne G (d_eqrec r a x y q (explicit B (lift_sub (lift_sub (lift_sub f x) y) q))
    x (explicit BR (lift_sub f x)) u v k) W.
Proof.
  intros Ef H. inversion H; subst. eapply re_eqrec; try eassumption.
  - eapply eval_eq_motive_lift; eassumption.
  - eapply eval_eq_motive_lift; eassumption.
  - eapply eval_closure_lift; eassumption.
Qed.

Lemma eval_eq_result_sub f B x y q U V P r s u v p b : eval_sub f r s ->
  eval_exp U s u -> eval_exp V s v -> eval_exp P s p ->
  eval_exp B ((q,p)::(y,v)::(x,u)::s) b ->
  eval_exp (eq_result B f x y q (explicit U f) (explicit V f) (explicit P f)) r b.
Proof.
  intros Ef EU EV EP EB. unfold eq_result. eapply ee_sub; [|exact EB].
  apply es_ext; [|eapply ee_sub; eassumption]. apply es_ext; [|eapply ee_sub; eassumption].
  apply es_ext; [exact Ef|eapply ee_sub; eassumption].
Qed.

Lemma valid_at_eqrec_sub G D f A x y q B BR U V P i j : x <> y -> substitutions_valid G D f f ->
  terms_valid (eq_ctx D A x y q) (typ j) B B ->
  terms_valid ((x,A)::D) (eq_branch_type A B x y q) BR BR ->
  terms_valid_at i D (eq_ty A U V) P P ->
  terms_valid_at j G (eq_result B f x y q (explicit U f) (explicit V f) (explicit P f))
    (explicit (eqrec A x y q B x BR U V P) f)
    (eqrec (explicit A f) x y q (explicit B (lift_sub (lift_sub (lift_sub f x) y) q))
      x (explicit BR (lift_sub f x)) (explicit U f) (explicit V f) (explicit P f)).
Proof.
  intros Hxy Hf HB HBR HP r r' Hr.
  destruct (Hf _ _ Hr) as (s & s' & Ef & Ef' & Hs).
  destruct (valid_eq_arguments _ _ _ _ _ _ _ _ _ Hs HP) as
    (a & a' & u & u' & v & v' & p & p' & R & Ea & Ea' & Eu & Eu' & Ev & Ev' & Ep & Ep' & HR & Hu & Hv & Hp).
  destruct (valid_eq_elimination _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hxy Hs Ea Ea' HR HR Hu Hv Hp HB HB HBR) as (b & b' & S & z & z' & Eb & Eb' & HS & Ez & Ez' & Hzz).
  set (B' := explicit B (lift_sub (lift_sub (lift_sub f x) y) q)).
  set (BR' := explicit BR (lift_sub f x)).
  assert (Hout : exists w', eval_eqrec a' x y q B' x BR' u' v' p' r' w' /\ S z w').
  { destruct Hp as [m m' Hm _ _ _ _ | p p' Hn].
    - inversion Ez'; subst. exists z'. split; [|exact Hzz]. apply eqr_refl.
      eapply eval_closure_lift; eassumption.
    - destruct Hn as (c & c' & k & k' & -> & -> & Hk).
      inversion Ez; inversion Ez'; subst.
      assert (E1 : b = out) by eauto using eval_exp_unique.
      assert (E2 : b' = out0) by eauto using eval_exp_unique.
      subst out out0.
      exists (d_neut b' (d_eqrec r' a' x y q B' x BR' u' v' k')).
      split; [apply eqr_neut; exact (eval_eq_motive_lift _ _ _ _ _ _ _ _ _ _ _ Ef' Eb')|].
      apply (proj2 (proj2 (type_at_readback _ _ _ _ HS))).
      pose proof (valid_neutral_eq_readback D A x y q B B BR BR i j i s s' a a' a' R R u u' v v' k k'
         Hxy Hs Ea Ea' HR HR Hu Hv Hk HB HBR) as Hne.
      intro scope. destruct (Hne scope) as (W & HL & HH).
      exists W. split; [exact HL|now apply read_ne_eqrec_lift with (s := s')]. }
  destruct Hout as (w' & Ew' & Hw').
  exists b, b', S, z, w'. split; [eapply eval_eq_result_sub; eassumption|].
  split; [eapply eval_eq_result_sub; eassumption|]. split; [exact HS|].
  split; [eapply ee_sub; [exact Ef|eapply ee_eqrec; eassumption]|].
  split; [|exact Hw'].
  eapply ee_eqrec; [eapply ee_sub; [exact Ef'|exact Ea']|eapply ee_sub; [exact Ef'|exact Eu']|
    eapply ee_sub; [exact Ef'|exact Ev']|eapply ee_sub; [exact Ef'|exact Ep']|exact Ew'].
Qed.

Lemma valid_nat_inputs_lift r s s' f x h A Z K i : eval_sub f r s' ->
  related_nat_motive s s' x A A i -> base_values s s' x A A Z Z i -> step_values s s' x h A A K K i ->
  related_nat_motive s r x A (explicit A (lift_sub f x)) i /\
  base_values s r x A (explicit A (lift_sub f x)) Z (explicit Z f) i /\
  step_values s r x h A (explicit A (lift_sub f x)) K (explicit K (lift_sub (lift_sub f x) h)) i.
Proof.
  intros Ef HA HZ HK; split; [|split].
  - intros m m' Hm. destruct (HA _ _ Hm) as (a & a' & R & Ea & Ea' & HR).
    exists a, a', R. split; [exact Ea|]. split; [eapply eval_closure_lift; eassumption|exact HR].
  - destruct HZ as (a & a' & R & z & z' & Ea & Ea' & HR & Ez & Ez' & Hz).
    exists a, a', R, z, z'. split; [exact Ea|].
    split; [eapply eval_closure_lift; eassumption|]. split; [exact HR|].
    split; [exact Ez|]. split; [eapply ee_sub; eassumption|exact Hz].
  - intros n n' a a' R ih ih' Hn Ea HR Hih.
    destruct (HK _ _ _ _ _ _ _ Hn Ea HR Hih) as (b & b' & T & z & z' & Eb & Eb' & HT & Ez & Ez' & Hz).
    exists b, b', T, z, z'. split; [exact Eb|].
    split; [eapply eval_closure_lift; eassumption|]. split; [exact HT|].
    split; [exact Ez|]. split; [|exact Hz].
    eapply eval_closure_lift; [apply eval_sub_lift; exact Ef|exact Ez'].
Qed.

Lemma eval_inst_under_sub B x M f r s m b : eval_sub f r s -> eval_exp M s m ->
  eval_exp B ((x,m)::s) b -> eval_exp (explicit B (extend f x (explicit M f))) r b.
Proof.
  intros Ef Em Eb. eapply ee_sub; [|exact Eb].
  apply es_ext; [exact Ef|eapply ee_sub; eassumption].
Qed.

Lemma valid_at_natrec_sub G D f x h A Z K M i : x <> h -> substitutions_valid G D f f ->
  terms_valid ((x,nat_type)::D) (typ i) A A -> terms_valid D (inst A x zero) Z Z ->
  terms_valid ((h,A)::(x,nat_type)::D) (nat_step_type A x) K K -> terms_valid D nat_type M M ->
  terms_valid_at i G (explicit A (extend f x (explicit M f)))
    (explicit (natrec x A Z x h K M) f)
    (natrec x (explicit A (lift_sub f x)) (explicit Z f) x h
      (explicit K (lift_sub (lift_sub f x) h)) (explicit M f)).
Proof.
  intros Hxy Hf HA HZ HK HM r r' Hr.
  destruct (Hf _ _ Hr) as (s & s' & Ef & Ef' & Hs).
  destruct (valid_nat_inputs _ _ _ _ _ _ _ _ _ _ Hxy HA HA HZ HK _ _ Hs) as (Hmot & Hb & Hk).
  destruct (valid_nat_inputs_lift _ _ _ _ _ _ _ _ _ _ Ef' Hmot Hb Hk) as (Hmot' & Hb' & Hk').
  destruct (HM _ _ Hs) as (a0 & a0' & j & T & m & m' & Ea0 & Ea0' & HT & Em & Em' & Hm).
  inversion Ea0; inversion Ea0'; subst. inversion HT; subst.
  destruct (eval_natrec_related _ _ _ _ _ _ _ _ _ _ _ Hmot' Hb' Hk' _ _ Hm) as
    (a & a' & R & v & v' & Ea & Ea' & HR & Ev & Ev' & Hvv).
  assert (EA0 : exists b, eval_exp A ((x,m')::s') b /\ b = a').
  { destruct (Hmot _ _ Hm) as (b & b' & Q & Eb & Eb' & HQ).
    exists b'. split; [exact Eb'|].
    exact (eval_exp_unique _ _ _ _ (eval_closure_lift _ _ _ _ _ _ _ Ef' Eb') Ea'). }
  destruct EA0 as (b' & EB & Heq). subst b'.
  exists a, a', R, v, v'.
  split; [eapply eval_inst_under_sub; eassumption|].
  split; [eapply eval_inst_under_sub; eassumption|]. split; [exact HR|].
  split; [eapply ee_sub; [exact Ef|eapply ee_natrec; eassumption]|].
  split; [eapply ee_natrec; [eapply ee_sub; eassumption|exact Ev']|exact Hvv].
Qed.

Inductive declarations_valid : context -> Prop :=
| dv_nil : declarations_valid []
| dv_cons G x A i : declarations_valid G -> terms_valid G (typ i) A A -> declarations_valid ((x,A)::G).

Lemma declarations_valid_lookup G : declarations_valid G -> context_valid G.
Proof. intro H; induction H; eauto using context_valid_nil, context_valid_cons. Qed.

Lemma declarations_valid_tail G x A : declarations_valid ((x,A)::G) -> declarations_valid G.
Proof. intro H; inversion H; subst; assumption. Qed.

Lemma eval_inst_map B x M N : same_evaluation M N -> same_evaluation (inst B x M) (inst B x N).
Proof.
  intros H r v E. unfold inst in E. inversion E; subst.
  match goal with ES : eval_sub (extend _ _ _) _ _ |- _ => inversion ES; subst end.
  match goal with ES : eval_sub identity _ _ |- _ => inversion ES; subst end.
  eapply eval_inst; [apply H; eassumption|eassumption].
Qed.

Lemma subst_valid_comp_refl G D E f g : substitutions_valid G D g g -> substitutions_valid D E f f ->
  substitutions_valid G E (compose f g) (compose f g).
Proof. eauto using substitutions_valid_comp. Qed.

Lemma subst_valid_id_l G D f : substitutions_valid G D f f -> substitutions_valid G D (compose f identity) f.
Proof.
  intro H; eapply subst_valid_rewrite; [exact H|apply eval_sub_id_l_backward|apply same_sub_refl].
Qed.

Lemma subst_valid_id_r G D f : substitutions_valid G D f f -> substitutions_valid G D (compose identity f) f.
Proof.
  intro H; eapply subst_valid_rewrite; [exact H|apply eval_sub_id_r_backward|apply same_sub_refl].
Qed.

Lemma subst_valid_assoc G D E F f g h : substitutions_valid E F f f -> substitutions_valid D E g g ->
  substitutions_valid G D h h -> substitutions_valid G F (compose (compose f g) h) (compose f (compose g h)).
Proof.
  intros Hf Hg Hh. eapply subst_valid_rewrite with (f := compose (compose f g) h) (g := compose (compose f g) h).
  - exact (subst_valid_comp_refl G D F (compose f g) h Hh (subst_valid_comp_refl D E F f g Hg Hf)).
  - apply same_sub_refl.
  - apply eval_sub_assoc_forward.
Qed.

Lemma subst_valid_ext_comp G D E x A f M g i : substitutions_valid D E f f ->
  terms_valid E (typ i) A A -> fixed_valid D (explicit A f) M M -> substitutions_valid G D g g ->
  substitutions_valid G ((x,A)::E) (compose (extend f x M) g) (extend (compose f g) x (explicit M g)).
Proof.
  intros Hf HA HM Hg. eapply subst_valid_rewrite with (f := compose (extend f x M) g) (g := compose (extend f x M) g).
  - eapply subst_valid_comp_refl; [exact Hg|]. eapply substitutions_valid_ext;
      [exact Hf|exact HA|now apply fixed_to_valid].
  - apply same_sub_refl.
  - apply eval_sub_ext_comp_forward.
Qed.

Lemma subst_valid_drop G D x A f M i : substitutions_valid G D f f -> terms_valid D (typ i) A A ->
  fixed_valid G (explicit A f) M M -> substitutions_valid G D (compose weaken (extend f x M)) f.
Proof.
  intros Hf HA HM. eapply subst_valid_rewrite with (f := compose weaken (extend f x M)) (g := compose weaken (extend f x M)).
  - eapply subst_valid_comp_refl with (D := (x,A)::D); [|apply substitutions_valid_weaken].
    eapply substitutions_valid_ext; [exact Hf|exact HA|now apply fixed_to_valid].
  - apply same_sub_refl.
  - apply eval_sub_drop_forward.
Qed.

Local Ltac semantic_rewrite_right rule :=
  match goal with |- fixed_valid ?ctx ?ty ?lhs ?rhs =>
    eapply fixed_rewrite with (A := ty) (M := lhs) (N := lhs);
      [ |apply same_evaluation_refl|apply same_evaluation_refl|apply rule]
  end.
Local Ltac unpack_valid := repeat match goal with H : fixed_valid _ _ _ _ |- _ => destruct H end.
Local Ltac sem_premise :=
  solve [eassumption | eapply valid_at_to_valid; eassumption | eapply fixed_to_valid; eassumption |
    eapply new_context_head_distinct; eassumption |
    eapply fixed_to_valid, fixed_valid_self_l; eassumption |
    eapply new_distinct_lookup; eassumption |
    match goal with H : terms_valid_at ?i ?G ?A ?M ?N |- terms_valid_at _ ?G ?A ?M ?M =>
      exact (valid_at_trans _ _ _ _ _ _ _ H (valid_at_sym _ _ _ _ _ H))
    end | match goal with H : terms_valid_at ?i ?G ?A ?M ?N |- terms_valid ?G ?A ?M ?M =>
      exact (valid_at_to_valid _ _ _ _ _ (valid_at_trans _ _ _ _ _ _ _ H (valid_at_sym _ _ _ _ _ H)))
    end].
Local Ltac indexed_sem rule :=
  repeat match goal with H : fixed_valid _ _ _ _ |- _ => destruct H end;
  eapply fixed_at; eapply rule; sem_premise.
Local Ltac fixed_sem rule := eapply rule; sem_premise.
Lemma syntax_validity :
  (forall G, wf_ctx G -> declarations_valid G) /\
  (forall G D, wf_ctx_sub G D -> context_sub_valid G D) /\
  (forall G A M, wf_exp G A M -> fixed_valid G A M M) /\
  (forall G D f, wf_sub G D f -> substitutions_valid G D f f /\ declarations_valid G /\ declarations_valid D) /\
  (forall G A M N, wf_exp_eq G A M N -> fixed_valid G A M N) /\
  (forall G D f g, wf_sub_eq G D f g -> substitutions_valid G D f g) /\
  (forall G A B, wf_subtyp G A B -> subtype_valid G A B).
Proof.
  apply typing_ind; intros; unfold new_triple in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (match goal with |- substitutions_valid _ _ _ _ /\ _ /\ _ => split; [|split] end);
  try assumption;
  try solve [first
  [fixed_sem dv_nil | fixed_sem dv_cons | fixed_sem declarations_valid_tail | fixed_sem context_sub_valid_nil | fixed_sem context_sub_valid_cons
  |fixed_sem substitutions_valid_id |fixed_sem substitutions_valid_weaken |fixed_sem substitutions_valid_comp
  |fixed_sem substitutions_valid_ext |fixed_sem substitutions_valid_subtyp
  |fixed_sem substitutions_valid_sym |fixed_sem substitutions_valid_trans |fixed_sem subst_valid_eta
  |fixed_sem fixed_valid_sub |fixed_sem fixed_valid_subtyp |fixed_sem fixed_valid_alpha
  |fixed_sem fixed_valid_sym |fixed_sem fixed_valid_trans
  |fixed_sem eval_here_backward | fixed_sem subst_valid_id_l |fixed_sem subst_valid_id_r |fixed_sem subst_valid_assoc |fixed_sem subst_valid_ext_comp |fixed_sem subst_valid_drop
  |match goal with H : declarations_valid ?G |- fixed_valid ?G _ (var _) (var _) => eapply declarations_valid_lookup; [exact H|eassumption] end
  |match goal with |- fixed_valid _ _ (typ _) (typ _) => indexed_sem valid_at_univ end
  |match goal with |- fixed_valid _ _ nat_type nat_type => indexed_sem valid_at_nat end
  |match goal with |- fixed_valid _ _ zero zero => indexed_sem valid_at_zero end
  |match goal with |- fixed_valid _ _ (succ _) (succ _) => indexed_sem valid_at_succ end
  |match goal with |- fixed_valid _ _ (natrec _ _ _ _ _ _ _) (natrec _ _ _ _ _ _ _) => indexed_sem valid_at_natrec end
  |match goal with |- fixed_valid _ _ (pi _ _ _) (pi _ _ _) => indexed_sem valid_at_pi end
  |match goal with |- fixed_valid _ _ (fn _ _ _) (fn _ _ _) => indexed_sem valid_at_fn end
  |match goal with |- fixed_valid _ _ (NamedSurface.app _ _) (NamedSurface.app _ _) => indexed_sem valid_at_app end
  |match goal with |- fixed_valid _ _ (sigma _ _ _) (sigma _ _ _) => indexed_sem valid_at_sigma end
  |match goal with |- fixed_valid _ _ (pair _ _ _ _ _) (pair _ _ _ _ _) => indexed_sem valid_at_pair end
  |match goal with |- fixed_valid _ _ (fst_tm _) (fst_tm _) => indexed_sem valid_at_fst end
  |match goal with |- fixed_valid _ _ (snd_tm _) (snd_tm _) => indexed_sem valid_at_snd end
  |match goal with |- fixed_valid _ _ (eq_ty _ _ _) (eq_ty _ _ _) => indexed_sem valid_at_eq end
  |match goal with |- fixed_valid _ _ (refl_tm _ _) (refl_tm _ _) => indexed_sem valid_at_refl end
  |match goal with |- fixed_valid _ _ (eqrec _ _ _ _ _ _ _ _ _ _) (eqrec _ _ _ _ _ _ _ _ _ _) => first [indexed_sem valid_at_eqrec|indexed_sem valid_at_eqrec_cong] end
  |match goal with |- fixed_valid _ _ _ (fn _ _ _) => indexed_sem valid_at_eta end
  |match goal with |- fixed_valid _ _ _ (pair _ _ _ _ _) => indexed_sem valid_at_sigma_eta end
  |match goal with |- fixed_valid _ _ (explicit (pi _ _ _) _) (pi _ _ _) => indexed_sem valid_at_pi_sub end
  |match goal with |- fixed_valid _ _ (explicit (sigma _ _ _) _) (sigma _ _ _) => indexed_sem valid_at_sigma_sub end
  |match goal with |- fixed_valid _ _ (explicit (natrec _ _ _ _ _ _ _) _) (natrec _ _ _ _ _ _ _) => indexed_sem valid_at_natrec_sub end
  |match goal with |- fixed_valid _ _ (explicit (eqrec _ _ _ _ _ _ _ _ _ _) _) (eqrec _ _ _ _ _ _ _ _ _ _) => indexed_sem valid_at_eqrec_sub end
  ]];
  try solve [
    repeat match goal with H : subtype_valid _ _ _ |- _ => destruct H as (? & ? & ?) end; eexists _, _;
    first [eapply subtype_valid_at_univ|eapply subtype_valid_at_eq|eapply subtype_valid_at_trans|
      eapply subtype_valid_at_pi|eapply subtype_valid_at_sigma]; sem_premise
  ].

  - semantic_rewrite_right eval_nat_beta_zero_forward.
    eapply fixed_at, valid_at_natrec; try sem_premise.
    exact (valid_at_to_valid _ _ _ _ _ (valid_at_zero G)).
  - semantic_rewrite_right eval_nat_beta_succ_forward.
    unpack_valid. eapply fixed_at, valid_at_natrec; try sem_premise.
    eapply valid_at_to_valid, valid_at_succ; eassumption.
  - semantic_rewrite_right eval_eq_sub_forward. eapply fixed_valid_sub_univ; [eassumption|].
    indexed_sem valid_at_eq.
  - semantic_rewrite_right eval_refl_sub_forward. eapply fixed_valid_sub; [eassumption|].
    indexed_sem valid_at_refl.
  - assert (HA : terms_valid G (typ i) A A) by
      (eapply fixed_to_valid, fixed_valid_self_l; eassumption).
    indexed_sem valid_at_refl.
  - semantic_rewrite_right eval_eqrec_beta_forward.
    unpack_valid. eapply fixed_at, valid_at_eqrec; try sem_premise.
    eapply valid_at_refl; sem_premise.
  - semantic_rewrite_right eval_pair_sub_forward. eapply fixed_valid_sub; [eassumption|].
    indexed_sem valid_at_pair.
  - semantic_rewrite_right eval_fst_sub_forward. eapply fixed_valid_sub; [eassumption|].
    indexed_sem valid_at_fst.
  - semantic_rewrite_right eval_fst_beta_forward.
    unpack_valid. eapply fixed_at, valid_at_fst. eapply valid_at_pair; sem_premise.
  - eapply fixed_rewrite with
      (A := explicit (inst B x (fst_tm M)) f) (M := explicit (snd_tm M) f) (N := explicit (snd_tm M) f);
      [ |apply eval_snd_type_sub_forward|apply same_evaluation_refl|apply eval_snd_sub_forward].
    eapply fixed_valid_sub; [eassumption|]. indexed_sem valid_at_snd.

  - eapply fixed_rewrite with
      (A := inst B x (fst_tm (pair M A N x B)))
      (M := snd_tm (pair M A N x B)) (N := snd_tm (pair M A N x B));
      [ |apply eval_inst_map, eval_fst_beta_forward|apply same_evaluation_refl|apply eval_snd_beta_forward].
    unpack_valid. eapply fixed_at, valid_at_snd. eapply valid_at_pair; sem_premise.
  - semantic_rewrite_right eval_univ_sub_forward. eapply fixed_valid_sub_univ; [eassumption|].
    eapply fixed_at, valid_at_univ.
  - semantic_rewrite_right eval_nat_sub_forward. eapply fixed_valid_sub_univ; [eassumption|].
    eapply fixed_at, valid_at_nat.
  - semantic_rewrite_right eval_zero_sub_forward.
    eapply eval_nat_type_with_sub; [eassumption|]. eapply fixed_at, valid_at_zero.
  - semantic_rewrite_right eval_succ_sub_forward.
    eapply eval_nat_type_with_sub; [eassumption|]. indexed_sem valid_at_succ.
  - unpack_valid. eapply fixed_at, valid_at_fn_sub; [eassumption|].
    eapply valid_at_fn; sem_premise.
  - eapply fixed_rewrite with
      (A := explicit (inst B x N) f) (M := explicit (NamedSurface.app M N) f) (N := explicit (NamedSurface.app M N) f);
      [ |apply eval_inst_sub_forward|apply same_evaluation_refl|apply eval_app_sub_forward].
    eapply fixed_valid_sub; [eassumption|]. indexed_sem valid_at_app.
  - semantic_rewrite_right eval_beta_forward.
    unpack_valid. eapply fixed_at, valid_at_app; [eapply valid_at_fn; sem_premise|eassumption].
  - eapply eval_there_backward; [sem_premise|eassumption|eassumption|].
    eapply fixed_valid_sub; [eassumption|].
    eapply declarations_valid_lookup; eassumption.
  - eapply eval_wk_backward; [sem_premise|].
    eapply declarations_valid_lookup; [eassumption|]. apply lookup_there; [|eassumption].
    apply not_eq_sym. eapply new_distinct_lookup; eassumption.
  - eapply fixed_rewrite with (M := M) (N := M) (A := A);
      [eassumption|apply same_evaluation_refl|apply eval_id_backward|apply same_evaluation_refl].
  - eapply fixed_rewrite with
      (A := explicit (explicit A f) g) (M := explicit (explicit M f) g) (N := explicit (explicit M f) g);
      [ |apply eval_comp_backward|apply eval_comp_backward|apply same_evaluation_refl].
    eapply fixed_valid_sub; [eassumption|]. eapply fixed_valid_sub; eassumption.
  - match goal with Hsub : subtype_valid _ _ _ |- _ => destruct Hsub as (? & ? & ?) end.
    exists i, i. eapply subtype_valid_at_pi; sem_premise.
  - match goal with Hsub : subtype_valid _ _ _ |- _ => destruct Hsub as (? & ? & ?) end.
    exists i, i. eapply subtype_valid_at_sigma; sem_premise.
  - repeat match goal with Hsub : subtype_valid _ _ _ |- _ => destruct Hsub as (? & ? & ?) end.
    eexists _, _. eapply subtype_valid_at_trans with (B := B); eassumption.
Qed.

Lemma well_typed_terms_are_valid G A M : wf_exp G A M -> terms_valid G A M M.
Proof.
  intro H. apply fixed_to_valid. exact (proj1 (proj2 (proj2 syntax_validity)) _ _ _ H).
Qed.

(* Typed lifting and renaming for comparing terms under quoted binders. *)
Lemma wf_sub_lift G D f A x i : new G x -> new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_sub ((x,explicit A f)::G) ((x,A)::D) (lift_sub f x).
Proof.
  intros Hx Hx' Hf HA. unfold lift_sub.
  assert (HG : wf_ctx ((x,explicit A f)::G)).
  { eapply wc_cons; [exact Hx|exact (proj1 (wf_sub_ctx _ _ _ Hf))|eapply wf_type_sub; eassumption]. }
  pose proof (ws_weaken _ _ _ HG) as Hwk.
  pose proof (ws_comp _ _ _ _ _ Hwk Hf) as Hcomp.
  eapply ws_ext; [exact Hx'|exact Hcomp|exact HA|].
  eapply wf_exp_conv with (A := explicit (explicit A f) weaken).
  - apply wt_var; [exact HG|constructor].
  - eapply wf_type_sub; eassumption.
  - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hwk Hf HA).
Qed.

Definition rename_head x y := extend weaken x (var y).

Lemma wf_sub_rename_head G A x y i : new G x -> new G y -> wf_exp G (typ i) A ->
  wf_sub ((y,A)::G) ((x,A)::G) (rename_head x y).
Proof.
  intros Hx Hy HA.
  assert (HY : wf_ctx ((y,A)::G)) by (eapply wc_cons; eauto using wf_exp_ctx).
  unfold rename_head. eapply ws_ext; [exact Hx|now apply ws_weaken|exact HA|].
  apply wt_var; [exact HY|constructor].
Qed.

Lemma wf_sub_eq_rename_head_same G A x i : new G x -> wf_exp G (typ i) A ->
  wf_sub_eq ((x,A)::G) ((x,A)::G) (rename_head x x) identity.
Proof.
  intros Hx HA. set (D := (x,A)::G).
  assert (HD : wf_ctx D) by (eapply wc_cons; eauto using wf_exp_ctx).
  pose proof (ws_weaken _ _ _ HD) as Hwk.
  pose proof (wt_var D x (explicit A weaken) HD (lookup_here _ _ _)) as Hvar.
  pose proof (wse_eta D G x A identity (ws_id _ HD)) as HEta.
  eapply wse_trans; [|apply wse_sym; exact HEta].
  apply (wse_ext D G x A weaken (compose weaken identity) (var x) (explicit (var x) identity) i Hx).
  - apply wse_sym. apply wse_id_l. exact Hwk.
  - exact HA.
  - apply we_sym, we_id, Hvar.
Qed.

Lemma wf_type_eq_rename_head_same G A x B i j : new G x -> wf_exp G (typ i) A ->
  wf_exp ((x,A)::G) (typ j) B ->
  wf_exp_eq ((x,A)::G) (typ j) B (explicit B (rename_head x x)).
Proof.
  intros Hx HA HB. apply we_sym. eapply we_trans; [|now apply we_id].
  eapply wf_type_eq_sub; [eapply wf_sub_rename_head; eassumption|eapply wf_sub_eq_rename_head_same; eassumption|
    now apply exp_eq_refl].
Qed.

Lemma rename_head_alpha x y M :
  alpha [(x,y)] (explicit M (rename_head x x)) (explicit M (rename_head x y)).
Proof.
  simpl. split.
  - split; [exact I|now rewrite !Nat.eqb_refl].
  - exact (proj1 alpha_reflexive M [x]).
Qed.

Lemma wf_exp_eq_pi_rename G A x y B i : new G x -> wf_exp G (typ i) A ->
  wf_exp ((x,A)::G) (typ i) B -> wf_exp_eq G (typ i) (pi A x B) (pi A y (explicit B (rename_head x y))).
Proof.
  intros Hx HA HB. eapply we_alpha with (N := pi A x (explicit B (rename_head x x)));
    [|apply exp_alpha_refl|apply exp_alpha_refl|simpl; split; [apply exp_alpha_refl|apply rename_head_alpha]].
  apply we_pi; [exact Hx|exact HA|now apply exp_eq_refl|eapply wf_type_eq_rename_head_same; eassumption].
Qed.

Lemma wf_exp_eq_sigma_rename G A x y B i : new G x -> wf_exp G (typ i) A ->
  wf_exp ((x,A)::G) (typ i) B -> wf_exp_eq G (typ i) (sigma A x B) (sigma A y (explicit B (rename_head x y))).
Proof.
  intros Hx HA HB. eapply we_alpha with (N := sigma A x (explicit B (rename_head x x)));
    [|apply exp_alpha_refl|apply exp_alpha_refl|simpl; split; [apply exp_alpha_refl|apply rename_head_alpha]].
  apply we_sigma; [exact Hx|exact HA|now apply exp_eq_refl|eapply wf_type_eq_rename_head_same; eassumption].
Qed.

Lemma wf_exp_eq_rename_head_same G A x B M i : new G x -> wf_exp G (typ i) A ->
  wf_exp ((x,A)::G) B M -> wf_exp_eq ((x,A)::G) B M (explicit M (rename_head x x)).
Proof.
  intros Hx HA HM. destruct (wf_exp_type _ _ _ HM) as (j & HB).
  eapply we_sym, we_trans; [|exact (we_id _ _ _ HM)].
  eapply wf_exp_eq_conv with (i := j); [|exact HB|].
  - eapply we_sub; [exact (exp_eq_refl _ _ _ HM)|eapply wf_sub_eq_rename_head_same; eassumption].
  - eapply we_trans; [|exact (we_id _ _ _ HB)].
    eapply wf_type_eq_sub; [eapply wf_sub_rename_head; eassumption|
      eapply wf_sub_eq_rename_head_same; eassumption|exact (exp_eq_refl _ _ _ HB)].
Qed.

Lemma wf_exp_eq_fn_rename G A x y B M i : new G x -> wf_exp G (typ i) A ->
  wf_exp ((x,A)::G) B M -> wf_exp_eq G (pi A x B) (fn A x M) (fn A y (explicit M (rename_head x y))).
Proof.
  intros Hx HA HM. eapply we_alpha with (N := fn A x (explicit M (rename_head x x)));
    [|apply exp_alpha_refl|apply exp_alpha_refl|simpl; split; [apply exp_alpha_refl|apply rename_head_alpha]].
  eapply we_fn; [exact Hx|exact HA|now apply exp_eq_refl|eapply wf_exp_eq_rename_head_same; eassumption].
Qed.

Definition rename_lift f x y := extend (compose f weaken) x (var y).

Lemma wf_sub_rename_lift G D f A x y i : new G y -> new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_sub ((y,explicit A f)::G) ((x,A)::D) (rename_lift f x y).
Proof.
  intros Hy Hx Hf HA. unfold rename_lift.
  assert (HG : wf_ctx ((y,explicit A f)::G)).
  { eapply wc_cons; [exact Hy|exact (proj1 (wf_sub_ctx _ _ _ Hf))|eapply wf_type_sub; eassumption]. }
  pose proof (ws_weaken _ _ _ HG) as Hwk.
  pose proof (ws_comp _ _ _ _ _ Hwk Hf) as Hcomp.
  eapply ws_ext; [exact Hx|exact Hcomp|exact HA|].
  eapply wf_exp_conv with (A := explicit (explicit A f) weaken).
  - apply wt_var; [exact HG|constructor].
  - eapply wf_type_sub; eassumption.
  - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hwk Hf HA).
Qed.

Lemma rename_lift_decompose G D f A x y i : new G y -> new D x -> new D y ->
  wf_sub G D f -> wf_exp D (typ i) A ->
  wf_sub_eq ((y,explicit A f)::G) ((x,A)::D)
    (compose (rename_head x y) (lift_sub f y)) (rename_lift f x y).
Proof.
  intros Hy Hx Hy' Hf HA.
  set (G' := (y,explicit A f)::G). set (D' := (y,A)::D).
  pose proof (wf_sub_lift _ _ _ _ _ _ Hy Hy' Hf HA) as HL.
  destruct (wf_sub_ctx _ _ _ HL) as (HG' & HD').
  pose proof (ws_weaken _ _ _ HG') as Hw.
  pose proof (ws_weaken _ _ _ HD') as Hw'.
  pose proof (ws_comp _ _ _ _ _ Hw Hf) as HF.
  assert (HV : wf_exp G' (explicit A (compose f weaken)) (var y)).
  { eapply wf_exp_conv with (A := explicit (explicit A f) weaken).
    - apply wt_var; [exact HG'|constructor].
    - eapply wf_type_sub; eassumption.
    - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hw Hf HA). }
  assert (HE : wf_sub_eq G' D (compose weaken (lift_sub f y)) (compose f weaken)).
  { unfold lift_sub. eapply wse_drop; eassumption. }
  unfold rename_head, rename_lift. eapply wse_trans.
  - eapply wse_ext_comp; [exact Hx|exact Hw'|exact HA|apply wt_var; [exact HD'|constructor]|exact HL].
  - eapply wse_ext; [exact Hx|exact HE|exact HA|].
    eapply wf_exp_eq_conv with (A := explicit A (compose f weaken)) (i := i).
    + unfold lift_sub. eapply we_here; eassumption.
    + eapply wf_type_sub; [eapply ws_comp; [exact HL|exact Hw']|exact HA].
    + apply we_sym. eapply wf_type_eq_sub;
        [exact (ws_comp _ _ _ _ _ HL Hw')|exact HE|now apply exp_eq_refl].
Qed.

Lemma wf_type_rename_lift_comp G D f A x y B i j : new G y -> new D x -> new D y ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ j) B ->
  wf_exp_eq ((y,explicit A f)::G) (typ j)
    (explicit (explicit B (rename_head x y)) (lift_sub f y)) (explicit B (rename_lift f x y)).
Proof.
  intros Hy Hx Hy' Hf HA HB.
  pose proof (wf_sub_lift _ _ _ _ _ _ Hy Hy' Hf HA) as HL.
  pose proof (wf_sub_rename_head _ _ _ _ _ Hx Hy' HA) as HR.
  eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HL HR HB)|].
  eapply wf_type_eq_sub; [eapply ws_comp; eassumption| |exact (exp_eq_refl _ _ _ HB)].
  eapply rename_lift_decompose; eassumption.
Qed.

Lemma wf_exp_eq_pi_sub_renamed G D f A x y B i : new G y -> new D x -> new D y ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp_eq G (typ i) (explicit (pi A x B) f) (pi (explicit A f) y (explicit B (rename_lift f x y))).
Proof.
  intros Hy Hx Hy' Hf HA HB.
  pose proof (wf_sub_rename_head _ _ _ _ _ Hx Hy' HA) as HR.
  pose proof (wf_type_sub _ _ _ _ _ HR HB) as HB'.
  eapply we_trans.
  - eapply wf_type_eq_sub; [exact Hf|now apply sub_eq_refl|].
    eapply wf_exp_eq_pi_rename; eassumption.
  - eapply we_trans.
    + eapply we_pi_sub; eassumption.
    + apply we_pi; [exact Hy|eapply wf_type_sub; eassumption| |].
      * apply exp_eq_refl. eapply wf_type_sub; eassumption.
      * eapply wf_type_rename_lift_comp; eassumption.
Qed.

Lemma wf_exp_eq_sigma_sub_renamed G D f A x y B i : new G y -> new D x -> new D y ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp_eq G (typ i) (explicit (sigma A x B) f) (sigma (explicit A f) y (explicit B (rename_lift f x y))).
Proof.
  intros Hy Hx Hy' Hf HA HB.
  pose proof (wf_sub_rename_head _ _ _ _ _ Hx Hy' HA) as HR.
  pose proof (wf_type_sub _ _ _ _ _ HR HB) as HB'.
  eapply we_trans.
  - eapply wf_type_eq_sub; [exact Hf|now apply sub_eq_refl|].
    eapply wf_exp_eq_sigma_rename; eassumption.
  - eapply we_trans.
    + eapply we_sigma_sub; eassumption.
    + apply we_sigma; [exact Hy|eapply wf_type_sub; eassumption| |].
      * apply exp_eq_refl. eapply wf_type_sub; eassumption.
      * eapply wf_type_rename_lift_comp; eassumption.
Qed.

Lemma name_bounded_by_scope x s : In x s -> x <= fold_right Nat.max 0 s.
Proof.
  induction s as [|y s IH]; simpl; [contradiction|].
  intros [->|H]; [apply Nat.le_max_l|eapply Nat.le_trans; [now apply IH|apply Nat.le_max_r]].
Qed.

Lemma fresh_outside_scope s : ~ In (fresh s) s.
Proof. intro H. apply name_bounded_by_scope in H. unfold fresh in H; lia. Qed.

Lemma fresh_for_contexts G D : exists y, new G y /\ new D y.
Proof.
  exists (fresh (names G ++ names D)). unfold new.
  pose proof (fresh_outside_scope (names G ++ names D)) as H.
  rewrite in_app_iff in H. tauto.
Qed.

Lemma wf_subtyp_under_sub D A B : wf_subtyp D A B -> forall G f,
  wf_sub G D f -> wf_subtyp G (explicit A f) (explicit B f).
Proof.
  intro H. induction H as
      [D A A' x B B' i Hx HA HA' HAA' HB HB' HBB' IH
      |D A A' x B B' i Hx HA HA' HAA' HB HB' HBB' IH
      |D A B i HB HAB|D A B C HAB IH1 HBC IH2|D i j HD Hij]; intros G f Hf.
  - destruct (fresh_for_contexts G D) as (y & Hy & Hy').
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HL.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA') as HR.
    pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HAf.
    pose proof (wf_type_sub _ _ _ _ _ Hf HA') as HAf'.
    pose proof (wf_type_sub _ _ _ _ _ HL HB) as HBf.
    pose proof (wf_type_sub _ _ _ _ _ HR HB') as HBf'.
    pose proof (wf_exp_eq_pi_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB) as Heq.
    pose proof (wf_exp_eq_pi_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA' HB') as Heq'.
    eapply wst_trans; [exact (wst_eq _ _ _ _ (wt_pi _ _ _ _ _ Hy HAf HBf) Heq)|].
    eapply wst_trans with (B := pi (explicit A' f) y (explicit B' (rename_lift f x y))).
    + exact (wst_pi _ _ _ _ _ _ _ Hy HAf HAf'
        (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) HAA') HBf HBf' (IH _ _ HR)).
    + exact (wst_eq _ _ _ _ (wf_type_sub _ _ _ _ _ Hf (wt_pi _ _ _ _ _ Hx HA' HB')) (we_sym _ _ _ _ Heq')).
  - destruct (fresh_for_contexts G D) as (y & Hy & Hy').
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HL.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA') as HR.
    pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HAf.
    pose proof (wf_type_sub _ _ _ _ _ Hf HA') as HAf'.
    pose proof (wf_type_sub _ _ _ _ _ HL HB) as HBf.
    pose proof (wf_type_sub _ _ _ _ _ HR HB') as HBf'.
    pose proof (wf_exp_eq_sigma_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB) as Heq.
    pose proof (wf_exp_eq_sigma_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA' HB') as Heq'.
    eapply wst_trans; [exact (wst_eq _ _ _ _ (wt_sigma _ _ _ _ _ Hy HAf HBf) Heq)|].
    eapply wst_trans with (B := sigma (explicit A' f) y (explicit B' (rename_lift f x y))).
    + exact (wst_sigma _ _ _ _ _ _ _ Hy HAf HAf'
        (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) HAA') HBf HBf' (IH _ _ HR)).
    + exact (wst_eq _ _ _ _ (wf_type_sub _ _ _ _ _ Hf (wt_sigma _ _ _ _ _ Hx HA' HB')) (we_sym _ _ _ _ Heq')).
  - eapply wst_eq; [exact (wf_type_sub _ _ _ _ _ Hf HB)|].
    eapply wf_type_eq_sub; eauto using sub_eq_refl.
  - eapply wst_trans; [apply IH1|apply IH2]; exact Hf.
  - pose proof (proj1 (wf_sub_ctx _ _ _ Hf)) as HG.
    eapply wst_trans with (B := typ i).
    + eapply wst_eq; [now apply wt_univ|exact (we_typ_sub _ _ _ _ Hf)].
    + eapply wst_trans with (B := typ j); [now apply wst_univ|].
      eapply wst_eq.
      * exact (wf_type_sub _ _ _ _ _ Hf (wt_univ D j HD)).
      * now apply we_sym, (we_typ_sub _ _ _ _ Hf).
Qed.

Lemma wf_eq_inst G A x B M N i j : new G x -> wf_exp G (typ i) A ->
  wf_exp ((x,A)::G) (typ j) B -> wf_exp G A M -> wf_exp_eq G A M N ->
  wf_exp_eq G (typ j) (inst B x M) (inst B x N).
Proof.
  intros Hx HA HB HM HMN.
  pose proof (wf_exp_ctx _ _ _ HM) as HG.
  pose proof (ws_inst _ _ _ _ _ Hx HA HM) as HS.
  unfold inst. eapply wf_type_eq_sub; [exact HS| |now apply exp_eq_refl].
  eapply wse_ext; [exact Hx|exact (wse_id G HG)|exact HA|].
  eapply wf_exp_eq_conv with (A := A) (i := i).
  - exact HMN.
  - exact (wf_type_sub G G identity A i (ws_id G HG) HA).
  - exact (we_sym _ _ _ _ (we_id _ _ _ HA)).
Qed.

Lemma rename_lift_inst G D A f x y M i : new G y -> new D x -> wf_sub G D f ->
  wf_exp D (typ i) A -> wf_exp G (explicit A f) M ->
  wf_sub_eq G ((x,A)::D) (compose (rename_lift f x y) (extend identity y M)) (extend f x M).
Proof.
  intros Hy Hx Hf HA HM.
  set (U := explicit A f).
  set (G' := (y,U)::G).
  set (g := extend identity y M).
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HU.
  pose proof (ws_id G (wf_exp_ctx _ _ _ HM)) as Hid.
  pose proof (ws_inst _ _ _ _ _ Hy HU HM) as Hg.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ Hg))) as Hw.
  pose proof (ws_comp _ _ _ _ _ Hw Hf) as Hfw.
  pose proof (ws_comp _ _ _ _ _ Hg Hfw) as Hfwg.
  assert (HM' : wf_exp G (explicit U identity) M).
  { eapply wf_exp_conv with (A := U) (i := i); [exact HM|eapply wf_type_sub; eassumption|].
    apply we_sym, we_id, HU. }
  assert (Hvar : wf_exp G' (explicit A (compose f weaken)) (var y)).
  { eapply wf_exp_conv with (A := explicit U weaken) (i := i).
    - apply wt_var; [exact (proj2 (wf_sub_ctx _ _ _ Hg))|constructor].
    - exact (wf_type_sub _ _ _ _ _ Hfw HA).
    - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hw Hf HA). }
  assert (Hdrop : wf_sub_eq G G (compose weaken g) identity).
  { unfold g. exact (wse_drop G G y U identity M i Hy Hid HU HM'). }
  assert (Hbase : wf_sub_eq G D (compose (compose f weaken) g) f).
  { eapply wse_trans; [exact (wse_assoc G G' G D f weaken g Hf Hw Hg)|].
    eapply wse_trans; [eapply wse_comp; [exact Hdrop|now apply sub_eq_refl]|now apply wse_id_l]. }
  unfold rename_lift. eapply wse_trans.
  - eapply wse_ext_comp; [exact Hx|exact Hfw|exact HA|exact Hvar|exact Hg].
  - eapply wse_ext; [exact Hx|exact Hbase|exact HA|].
    eapply wf_exp_eq_conv with (A := U) (i := i).
    + eapply wf_exp_eq_conv with (A := explicit U identity) (i := i).
      * exact (we_here G G y U M identity i Hy Hid HU HM').
      * exact HU.
      * exact (we_id _ _ _ HU).
    + exact (wf_type_sub _ _ _ _ _ Hfwg HA).
    + apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ Hfwg Hbase (exp_eq_refl _ _ _ HA)).
Qed.

Lemma wf_type_inst_lift G D f A B x y M i j : new G y -> new D x -> wf_sub G D f ->
  wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ j) B -> wf_exp G (explicit A f) M ->
  wf_exp_eq G (typ j) (inst (explicit B (rename_lift f x y)) y M) (explicit B (extend f x M)).
Proof.
  intros Hy Hx Hf HA HB HM.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HL.
  pose proof (ws_inst _ _ _ _ _ Hy (wf_type_sub _ _ _ _ _ Hf HA) HM) as Hinst.
  unfold inst. eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hinst HL HB)|].
  eapply wf_type_eq_sub; [eapply ws_comp; eassumption|eapply rename_lift_inst; eassumption|now apply exp_eq_refl].
Qed.

Lemma wf_fn_eta_body G A x B M i : new G x -> wf_exp G (typ i) A ->
  wf_exp ((x,A)::G) (typ i) B -> wf_exp G (pi A x B) M ->
  wf_exp ((x,A)::G) B (NamedSurface.app (explicit M weaken) (var x)).
Proof.
  intros Hx HA HB HM. set (D := (x,A)::G).
  assert (HD : wf_ctx D) by (eapply wc_cons; eauto using wf_exp_ctx).
  pose proof (ws_weaken _ _ _ HD) as Hw.
  destruct (fresh_for_contexts D G) as (y & Hy & Hy').
  set (A' := explicit A weaken). set (B' := explicit B (rename_lift weaken x y)).
  pose proof (wf_type_sub _ _ _ _ _ Hw HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hw HA) HB) as HB'.
  pose proof (wt_pi _ _ _ _ _ Hy HA' HB') as HP.
  pose proof (wt_var D x A' HD (lookup_here _ _ _)) as Hvar.
  pose proof (wf_exp_eq_pi_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hw HA HB) as Hpi.
  assert (HM' : wf_exp D (pi A' y B') (explicit M weaken)).
  { eapply wf_exp_conv; [exact (wt_sub _ _ _ _ _ Hw HM)|exact HP|exact Hpi]. }
  pose proof (wt_app _ _ _ _ _ _ _ Hy HA' HB' HM' Hvar) as HApp.
  eapply wf_exp_conv with (A := inst B' y (var x)) (i := i); [exact HApp|exact HB|].
  eapply we_trans with (N := explicit B (rename_head x x)).
  - exact (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hy Hx Hw HA HB Hvar).
  - apply we_sym. exact (wf_type_eq_rename_head_same _ _ _ _ _ _ Hx HA HB).
Qed.

Inductive context_weakening : context -> context -> sub -> Prop :=
| cw_id G : wf_ctx G -> context_weakening G G identity
| cw_cons G D f x A i : context_weakening G D f -> new G x -> wf_exp G (typ i) A ->
    context_weakening ((x,A)::G) D (compose f weaken).

Lemma context_weakening_sub G D f : context_weakening G D f -> wf_sub G D f.
Proof.
  intro H; induction H as [G HG|G D f x A i H IH Hx HA].
  - now apply ws_id.
  - eapply ws_comp; [|exact IH]. apply ws_weaken. eapply wc_cons; eauto using wf_exp_ctx.
Qed.

Lemma context_weakening_var G D f x A i : context_weakening G D f -> ctx_lookup x A D ->
  wf_exp D (typ i) A -> exists B, ctx_lookup x B G /\ wf_exp G (typ i) B /\
    wf_exp_eq G (typ i) (explicit A f) B /\ wf_exp_eq G B (explicit (var x) f) (var x).
Proof.
  intro H. induction H as [G HG|G D f y C j H IH Hy HC]; intros Hx HA.
  - exists A. repeat split; try assumption; apply we_id; [exact HA|now apply wt_var].
  - destruct (IH Hx HA) as (B & HB & HT & HE & HM).
    assert (Hxy : x <> y) by (apply not_eq_sym; eapply new_distinct_lookup; eassumption).
    assert (HG : wf_ctx ((y,C)::G)) by (eapply wc_cons; eauto using wf_exp_ctx).
    pose proof (ws_weaken _ _ _ HG) as Hwk.
    pose proof (context_weakening_sub _ _ _ H) as Hf.
    pose proof (wf_type_sub _ _ _ _ _ Hwk HT) as HT'.
    assert (HE' : wf_exp_eq ((y,C)::G) (typ i) (explicit A (compose f weaken)) (explicit B weaken)).
    { eapply we_trans; [exact (wf_type_comp _ _ _ _ _ _ _ Hwk Hf HA)|].
      eapply wf_type_eq_sub; [exact Hwk|exact (wse_wk _ _ _ HG)|exact HE]. }
    exists (explicit B weaken). split; [now apply lookup_there|].
    split; [exact HT'|]. split; [exact HE'|].
    eapply we_trans.
    + eapply wf_exp_eq_conv; [|exact HT'|exact HE'].
      apply (we_comp _ _ _ _ _ _ _ Hwk Hf).
      exact (wt_var _ _ _ (proj2 (wf_sub_ctx _ _ _ Hf)) Hx).
    + eapply we_trans; [apply (we_sub _ _ _ _ _ _ _ HM (wse_wk _ _ _ HG)) |].
      exact (we_wk _ _ _ _ _ Hy HG HB).
Qed.

Lemma context_weakening_length G D f : context_weakening G D f ->
  length (root_scope D) <= length (root_scope G).
Proof.
  intro H; induction H as [G HG|G D f x A i H IH Hx HA]; [lia|].
  change (length (root_scope D) <= S (length (root_scope G))). lia.
Qed.

Lemma weakening_preserves_level_name G D f l : context_weakening G D f -> l < length (root_scope D) ->
  nth (length (root_scope G) - l - 1) (root_scope G) (fresh (root_scope G)) =
  nth (length (root_scope D) - l - 1) (root_scope D) (fresh (root_scope D)).
Proof.
  intros H Hl. induction H as [G HG|G D f x A i H IH Hx HA]; [reflexivity|].
  pose proof (context_weakening_length _ _ _ H) as Hlength.
  change (nth (S (length (root_scope G)) - l - 1) (x::root_scope G) (fresh (x::root_scope G)) =
    nth (length (root_scope D) - l - 1) (root_scope D) (fresh (root_scope D))).
  replace (S (length (root_scope G)) - l - 1) with (S (length (root_scope G) - l - 1)) by lia.
  simpl nth. transitivity (nth (length (root_scope G) - l - 1) (root_scope G) (fresh (root_scope G)));
    [apply nth_indep; lia|exact (IH Hl)].
Qed.

Definition neutral_realizes G A M n := forall D f, context_weakening D G f -> exists N,
  read_ne (root_scope D) n N /\ wf_exp_eq D (explicit A f) (explicit M f) (ne_to_exp N).

Definition eta_free_at a :=
  match a with
  | d_pi _ _ _ _ | d_sigma _ _ _ _ => False
  | _ => True
  end.

Lemma wf_exp_eq_rename_lift_comp G D f A x y B M i : new G y -> new D x -> new D y ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) B M ->
  wf_exp_eq ((y,explicit A f)::G) (explicit B (rename_lift f x y))
    (explicit (explicit M (rename_head x y)) (lift_sub f y)) (explicit M (rename_lift f x y)).
Proof.
  intros Hy Hx Hy' Hf HA HM.
  destruct (wf_exp_type _ _ _ HM) as (j & HB).
  pose proof (wf_sub_lift _ _ _ _ _ _ Hy Hy' Hf HA) as HL.
  pose proof (wf_sub_rename_head _ _ _ _ _ Hx Hy' HA) as HR.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HL'.
  pose proof (rename_lift_decompose _ _ _ _ _ _ _ Hy Hx Hy' Hf HA) as Hsub.
  pose proof (ws_comp _ _ _ _ _ HL HR) as Hcomp.
  eapply wf_exp_eq_conv with (A := explicit B (compose (rename_head x y) (lift_sub f y))) (i := j).
  - eapply we_trans; [apply we_sym; exact (we_comp _ _ _ _ _ _ _ HL HR HM)|].
    exact (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) Hsub).
  - exact (wf_type_sub _ _ _ _ _ HL' HB).
  - exact (wf_type_eq_sub _ _ _ _ _ _ _ Hcomp Hsub (exp_eq_refl _ _ _ HB)).
Qed.

Lemma wf_exp_eq_fn_sub_renamed G D f A x y B M i : new G y -> new D x -> new D y ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A)::D) B M ->
  wf_exp_eq G (explicit (pi A x B) f)
    (explicit (fn A x M) f) (fn (explicit A f) y (explicit M (rename_lift f x y))).
Proof.
  intros Hy Hx Hy' Hf HA HB HM.
  set (B' := explicit B (rename_head x y)).
  pose proof (wf_sub_rename_head _ _ _ _ _ Hx Hy' HA) as HR.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HR HB) as HB'.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_exp_eq_pi_rename D A x y B i Hx HA HB) as Hpi.
  pose proof (wf_exp_eq_pi_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB) as Hpi'.
  pose proof (wf_type_sub _ _ _ _ _ Hf (wt_pi _ _ _ _ _ Hx HA HB)) as HT.
  eapply we_trans.
  - exact (we_sub _ _ _ _ _ _ _ (wf_exp_eq_fn_rename D A x y B M i Hx HA HM) (sub_eq_refl _ _ _ Hf)).
  - eapply we_trans.
    + eapply wf_exp_eq_conv with (A := explicit (pi A y B') f) (i := i); [|exact HT|].
      * apply (we_fn_sub G D f A y B' (explicit M (rename_head x y)) i Hy Hy' Hf HA).
        exact (wt_sub _ _ _ _ _ HR HM).
      * apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) Hpi).
    + eapply wf_exp_eq_conv with (A := pi (explicit A f) y (explicit B (rename_lift f x y))) (i := i);
        [|exact HT|now apply we_sym].
      eapply we_fn; [exact Hy|exact HA'|now apply exp_eq_refl|].
      eapply wf_exp_eq_rename_lift_comp; eassumption.
Qed.

Lemma wf_exp_eq_inst_lift G D f A B x y M N i : new G y -> new D x -> wf_sub G D f ->
  wf_exp D (typ i) A -> wf_exp ((x,A)::D) B M -> wf_exp G (explicit A f) N ->
  wf_exp_eq G (explicit B (extend f x N)) (inst (explicit M (rename_lift f x y)) y N) (explicit M (extend f x N)).
Proof.
  intros Hy Hx Hf HA HM HN.
  destruct (wf_exp_type _ _ _ HM) as (j & HB).
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HL.
  pose proof (ws_inst _ _ _ _ _ Hy (wf_type_sub _ _ _ _ _ Hf HA) HN) as Hinst.
  pose proof (ws_comp _ _ _ _ _ Hinst HL) as Hcomp.
  pose proof (rename_lift_inst _ _ _ _ _ _ _ _ Hy Hx Hf HA HN) as Hsub.
  pose proof (ws_ext _ _ _ _ _ _ _ Hx Hf HA HN) as HBf.
  unfold inst. eapply wf_exp_eq_conv with (A := explicit B (compose (rename_lift f x y) (extend identity y N))) (i := j).
  - eapply we_trans; [apply we_sym; exact (we_comp _ _ _ _ _ _ _ Hinst HL HM)|].
    exact (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) Hsub).
  - exact (wf_type_sub _ _ _ _ _ HBf HB).
  - exact (wf_type_eq_sub _ _ _ _ _ _ _ Hcomp Hsub (exp_eq_refl _ _ _ HB)).
Qed.

Lemma wf_exp_eq_beta_under_sub G D A x B M f N i : new D x -> wf_sub G D f ->
  wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A)::D) B M ->
  wf_exp G (explicit A f) N ->
  wf_exp_eq G (explicit B (extend f x N))
    (NamedSurface.app (explicit (fn A x M) f) N) (explicit M (extend f x N)).
Proof.
  intros Hx Hf HA HB HM HN.
  destruct (fresh_for_contexts G D) as (y & Hy & Hy').
  pose proof (wf_exp_eq_pi_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB) as Hpi.
  pose proof (wf_exp_eq_fn_sub_renamed _ _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB HM) as Hfn.
  pose proof (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hy Hx Hf HA HB HN) as Hinst.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_exp_eq_inst_lift _ _ _ _ _ _ _ _ _ _ Hy Hx Hf HA HM HN) as Hres.
  eapply we_trans; [|exact Hres].
  eapply wf_exp_eq_conv; [|exact (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hx Hf HA HN) HB)|exact Hinst].
  eapply we_trans.
  - eapply we_app; [exact Hy|exact HA'|exact HB'| |exact (exp_eq_refl _ _ _ HN)].
    exact (wf_exp_eq_conv _ _ _ _ _ _ Hfn (wt_pi _ _ _ _ _ Hy HA' HB') Hpi).
  - exact (we_beta _ _ _ _ _ _ _ Hy HA' HB' (wt_sub _ _ _ _ _ HL HM) HN).
Qed.

Definition value_realizes G A a M m := forall D f, context_weakening D G f -> exists W,
  read_nf (root_scope D) (d_dom a m) W /\ wf_exp_eq D (explicit A f) (explicit M f) (nf_to_exp W).

Lemma wf_type_inst_sub G D f A x B M i j : new D x -> wf_sub G D f ->
  wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ j) B -> wf_exp D A M ->
  wf_exp_eq G (typ j) (explicit (inst B x M) f) (explicit B (extend f x (explicit M f))).
Proof.
  intros Hx Hf HA HB HM. unfold inst.
  pose proof (ws_id _ (wf_exp_ctx _ _ _ HA)) as Hid.
  pose proof (ws_inst _ _ _ _ _ Hx HA HM) as Hinst.
  assert (HM' : wf_exp D (explicit A identity) M).
  { eapply wf_exp_conv with (A := A) (i := i); [exact HM|exact (wf_type_sub _ _ _ _ _ Hid HA)|].
    apply we_sym, we_id, HA. }
  assert (Hext : wf_sub_eq G ((x,A)::D) (compose (extend identity x M) f) (extend f x (explicit M f))).
  { eapply wse_trans.
    - exact (wse_ext_comp G D D x A identity M f i Hx Hid HA HM' Hf).
    - eapply wse_ext; [exact Hx|now apply wse_id_r|exact HA|].
      apply exp_eq_refl.
      eapply wf_exp_conv with (A := explicit (explicit A identity) f) (i := i).
      + exact (wt_sub _ _ _ _ _ Hf HM').
      + exact (wf_type_sub _ _ _ _ _ (ws_comp _ _ _ _ _ Hf Hid) HA).
      + apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hf Hid HA). }
  eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hf Hinst HB)|].
  exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ Hf Hinst) Hext (exp_eq_refl _ _ _ HB)).
Qed.

Lemma neutral_realizes_application G A x B M N n a m i : new G x ->
  wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B -> wf_exp G (pi A x B) M -> wf_exp G A N ->
  neutral_realizes G (pi A x B) M n -> value_realizes G A a N m ->
  neutral_realizes G (inst B x N) (NamedSurface.app M N) (d_app n (d_dom a m)).
Proof.
  intros Hx HA HB HM HN Hhead Harg D f Hweak.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  destruct (Hhead _ _ Hweak) as (F & RF & HF).
  destruct (Harg _ _ Hweak) as (W & RW & HW).
  destruct (fresh_for_contexts D G) as (y & Hy & Hy').
  pose proof (wf_exp_eq_pi_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB) as Hpi.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as Hlift.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ Hlift HB) as HB'.
  pose proof (wt_sub _ _ _ _ _ Hf HN) as HN'.
  pose proof (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hy Hx Hf HA HB HN') as Hinst.
  pose proof (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx Hf HA HB HN) as Hinst'.
  pose proof (ws_ext _ _ _ _ _ _ _ Hx Hf HA HN') as Hext.
  exists (ne_app F W); split; [now apply re_app|]. simpl.
  eapply wf_exp_eq_conv with (A := explicit B (extend f x (explicit N f))) (i := i).
  - eapply we_trans; [exact (we_app_sub _ _ _ _ _ _ _ _ _ Hx Hf HA HB HM HN)|].
    eapply wf_exp_eq_conv; [|exact (wf_type_sub _ _ _ _ _ Hext HB)|exact Hinst].
    eapply we_app; [exact Hy|exact HA'|exact HB'| |exact HW].
    exact (wf_exp_eq_conv _ _ _ _ _ _ HF (wt_pi _ _ _ _ _ Hy HA' HB') Hpi).
  - exact (wf_type_sub _ _ _ _ _ Hf (wf_type_inst _ _ _ _ _ _ _ Hx HA HB HN)).
  - now apply we_sym.
Qed.

Lemma neutral_realizes_fst G A x B M n i : new G x ->
  wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B -> wf_exp G (sigma A x B) M ->
  neutral_realizes G (sigma A x B) M n -> neutral_realizes G A (fst_tm M) (d_fst n).
Proof.
  intros Hx HA HB HM Hne D f Hweak.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  destruct (Hne _ _ Hweak) as (W & RW & HW).
  destruct (fresh_for_contexts D G) as (y & Hy & Hy').
  pose proof (wf_exp_eq_sigma_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB) as Hsigma.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as Hlift.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ Hlift HB) as HB'.
  exists (ne_fst W); split; [now apply re_fst|]. simpl.
  eapply we_trans; [exact (we_fst_sub _ _ _ _ _ _ _ _ Hx Hf HA HB HM)|].
  eapply we_fst; [exact Hy|exact HA'|exact HB'|].
  exact (wf_exp_eq_conv _ _ _ _ _ _ HW (wt_sigma _ _ _ _ _ Hy HA' HB') Hsigma).
Qed.

Lemma readback_neutral_without_eta G a a' b n N i R : type_at i a a' R -> eta_free_at a ->
  read_ne G n N -> read_nf G (d_dom a (d_neut b n)) (nf_neut N).
Proof.
  intros Htype Hbase Hn. inversion Htype; subst; simpl in Hbase; try contradiction.
  - now apply rn_type, rt_neut.
  - now apply rn_nat_neut.
  - now apply rn_neut.
  - now apply rn_eq_neut.
Qed.

Lemma neutral_realizes_value_without_eta G A a a' b M n i R : type_at i a a' R -> eta_free_at a ->
  neutral_realizes G A M n -> value_realizes G A a M (d_neut b n).
Proof.
  intros HT Hbase HM D f Hf.
  destruct (HM _ _ Hf) as (N & RN & HN).
  exists (nf_neut N). split; [eapply readback_neutral_without_eta; eassumption|exact HN].
Qed.

Lemma value_realizes_sound G A M r a m : wf_exp G A M -> initial_env G r ->
  eval_exp A r a -> eval_exp M r m -> value_realizes G A a M m ->
  exists W, nbe G M A W /\ wf_exp_eq G A M (nf_to_exp W).
Proof.
  intros HT Hr EA EM Hreal.
  destruct (wf_exp_type _ _ _ HT) as (i & HA).
  destruct (Hreal _ _ (cw_id _ (wf_exp_ctx _ _ _ HT))) as (W & RW & HW).
  exists W; split; [exact (nbe_run _ _ _ _ _ _ _ Hr EA EM RW)|].
  eapply we_trans; [exact (we_sym _ _ _ _ (we_id _ _ _ HT))|].
  exact (wf_exp_eq_conv _ _ _ _ _ _ HW HA (we_id _ _ _ HA)).
Qed.

Lemma neutral_realizes_snd G A x B M n i : new G x ->
  wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B -> wf_exp G (sigma A x B) M ->
  neutral_realizes G (sigma A x B) M n -> neutral_realizes G (inst B x (fst_tm M)) (snd_tm M) (d_snd n).
Proof.
  intros Hx HA HB HM Hne D f Hweak.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  destruct (Hne _ _ Hweak) as (W & RW & HW).
  destruct (fresh_for_contexts D G) as (y & Hy & Hy').
  set (A' := explicit A f). set (B' := explicit B (rename_lift f x y)).
  pose proof (wf_exp_eq_sigma_sub_renamed _ _ _ _ _ _ _ _ Hy Hx Hy' Hf HA HB) as Hsigma.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as Hlift.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ Hlift HB) as HB'.
  pose proof (wt_sigma _ _ _ _ _ Hy HA' HB') as Htype.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HM) Htype Hsigma) as HM'.
  pose proof (wt_fst _ _ _ _ _ _ Hy HA' HB' HM') as HF'.
  pose proof (wt_fst _ _ _ _ _ _ Hx HA HB HM) as HF.
  pose proof (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hy Hx Hf HA HB HF') as Hinst.
  pose proof (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx Hf HA HB HF) as Hinst'.
  pose proof (ws_ext _ _ _ _ _ _ _ Hx Hf HA HF') as Hext.
  assert (Hproj : wf_exp_eq D (typ i) (explicit B (extend f x (explicit (fst_tm M) f)))
      (explicit B (extend f x (fst_tm (explicit M f))))).
  { eapply wf_type_eq_sub; [| |exact (exp_eq_refl _ _ _ HB)].
    - exact (ws_ext _ _ _ _ _ _ _ Hx Hf HA (wt_sub _ _ _ _ _ Hf HF)).
    - exact (wse_ext _ _ _ _ _ _ _ _ _ Hx (sub_eq_refl _ _ _ Hf) HA
        (we_fst_sub _ _ _ _ _ _ _ _ Hx Hf HA HB HM)). }
  exists (ne_snd W); split; [now apply re_snd|]. simpl.
  eapply wf_exp_eq_conv with (A := explicit B (extend f x (fst_tm (explicit M f)))) (i := i).
  - eapply we_trans; [exact (we_snd_sub _ _ _ _ _ _ _ _ Hx Hf HA HB HM)|].
    eapply wf_exp_eq_conv; [|exact (wf_type_sub _ _ _ _ _ Hext HB)|exact Hinst].
    eapply we_snd; [exact Hy|exact HA'|exact HB'|].
    exact (wf_exp_eq_conv _ _ _ _ _ _ HW Htype Hsigma).
  - exact (wf_type_sub _ _ _ _ _ Hf (wf_type_inst _ _ _ _ _ _ _ Hx HA HB HF)).
  - apply we_sym. eapply we_trans; [exact Hinst'|exact Hproj].
Qed.

Lemma neutral_realizes_subtyp G A B M n i : neutral_realizes G A M n -> wf_exp G (typ i) B ->
  wf_subtyp G A B -> neutral_realizes G B M n.
Proof.
  intros H HB HAB D f Hwk.
  pose proof (context_weakening_sub _ _ _ Hwk) as Hf.
  destruct (H _ _ Hwk) as (W & RW & HW). exists W; split; [exact RW|].
  exact (we_subtyp _ _ _ _ _ _ HW (wf_type_sub _ _ _ _ _ Hf HB) (wf_subtyp_under_sub _ _ _ HAB _ _ Hf)).
Qed.

Lemma neutral_realizes_eq_subject G A M N n : neutral_realizes G A M n -> wf_exp_eq G A M N ->
  neutral_realizes G A N n.
Proof.
  intros H Heq D f Hwk.
  pose proof (sub_eq_refl _ _ _ (context_weakening_sub _ _ _ Hwk)) as HF.
  destruct (H _ _ Hwk) as (W & RW & HW). exists W; split; [exact RW|].
  exact (we_trans _ _ _ _ _ (we_sym _ _ _ _ (we_sub _ _ _ _ _ _ _ Heq HF)) HW).
Qed.

Lemma rename_lift_rename_head G D f A x y z i :
  new D x -> new G y -> new G z -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_sub_eq ((y,explicit A f)::G) ((x,A)::D)
    (compose (rename_lift f x z) (rename_head z y)) (rename_lift f x y).
Proof.
  intros Hx Hy Hz Hf HA.
  set (U := explicit A f).
  set (Gy := (y,U)::G). set (Gz := (z,U)::G).
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HU.
  pose proof (wf_sub_rename_head G U z y i Hz Hy HU) as HR.
  destruct (wf_sub_ctx _ _ _ HR) as [HGy HGz].
  pose proof (ws_weaken _ _ _ HGy) as HWy.
  pose proof (ws_weaken _ _ _ HGz) as HWz.
  pose proof (wt_var Gy y (explicit U weaken) HGy (lookup_here _ _ _)) as HVy.
  pose proof (wt_var Gz z (explicit U weaken) HGz (lookup_here _ _ _)) as HVz.
  pose proof (ws_comp _ _ _ _ _ HWy Hf) as HFy.
  pose proof (ws_comp _ _ _ _ _ HWz Hf) as HFz.
  pose proof (ws_comp _ _ _ _ _ HR HFz) as HFzr.
  assert (Hdrop : wf_sub_eq Gy G (compose weaken (rename_head z y)) weaken).
  { exact (wse_drop Gy G z U weaken (var y) i Hz HWy HU HVy). }
  assert (Hbase : wf_sub_eq Gy D (compose (compose f weaken) (rename_head z y)) (compose f weaken)).
  { eapply wse_trans.
    - exact (wse_assoc Gy Gz G D f weaken (rename_head z y) Hf HWz HR).
    - exact (wse_comp _ _ _ _ _ _ _ Hdrop (sub_eq_refl _ _ _ Hf)). }
  unfold rename_lift at 1 2. eapply wse_trans.
  - eapply wse_ext_comp; [exact Hx|exact HFz|exact HA| |exact HR].
    eapply wf_exp_conv with (A := explicit U weaken) (i := i).
    + exact HVz.
    + exact (wf_type_sub _ _ _ _ _ HFz HA).
    + exact (we_sym _ _ _ _ (wf_type_comp _ _ _ _ _ _ _ HWz Hf HA)).
  - eapply wse_ext; [exact Hx|exact Hbase|exact HA|].
    eapply wf_exp_eq_conv with (A := explicit U weaken) (i := i).
    + exact (we_here Gy G z U (var y) weaken i Hz HWy HU HVy).
    + exact (wf_type_sub _ _ _ _ _ HFzr HA).
    + eapply we_trans.
      * exact (we_sym _ _ _ _ (wf_type_comp _ _ _ _ _ _ _ HWy Hf HA)).
      * exact (we_sym _ _ _ _ (wf_type_eq_sub _ _ _ _ _ _ _ HFzr Hbase (exp_eq_refl _ _ _ HA))).
Qed.

Lemma rename_lift_codomain_rename G D f A B x y z i j :
  new D x -> new G y -> new G z -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp ((x,A)::D) (typ j) B -> wf_exp_eq ((y,explicit A f)::G) (typ j)
    (explicit (explicit B (rename_lift f x z)) (rename_head z y)) (explicit B (rename_lift f x y)).
Proof.
  intros Hx Hy Hz Hf HA HB.
  pose proof (wf_sub_rename_head G (explicit A f) z y i Hz Hy (wf_type_sub _ _ _ _ _ Hf HA)) as HR.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HL.
  pose proof (rename_lift_rename_head _ _ _ _ _ _ _ _ Hx Hy Hz Hf HA) as HE.
  eapply we_trans; [exact (we_sym _ _ _ _ (wf_type_comp _ _ _ _ _ _ _ HR HL HB))|].
  exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HR HL) HE (exp_eq_refl _ _ _ HB)).
Qed.

Lemma wf_exp_eq_pi_sub_fresh G D f A x y B i : new G y -> new D x ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp_eq G (typ i) (explicit (pi A x B) f) (pi (explicit A f) y (explicit B (rename_lift f x y))).
Proof.
  intros Hy Hx Hf HA HB. destruct (fresh_for_contexts G D) as (z & Hz & Hz').
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HU.
  pose proof (wf_type_sub _ _ _ _ _ (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) HB) as HBz.
  eapply we_trans; [exact (wf_exp_eq_pi_sub_renamed _ _ _ _ _ _ _ _ Hz Hx Hz' Hf HA HB)|].
  eapply we_trans; [exact (wf_exp_eq_pi_rename G _ z y _ _ Hz HU HBz)|].
  apply we_pi; [exact Hy|exact HU|now apply exp_eq_refl|].
  eapply rename_lift_codomain_rename; eassumption.
Qed.

Lemma wf_exp_eq_sigma_sub_fresh G D f A x y B i : new G y -> new D x ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp_eq G (typ i) (explicit (sigma A x B) f) (sigma (explicit A f) y (explicit B (rename_lift f x y))).
Proof.
  intros Hy Hx Hf HA HB. destruct (fresh_for_contexts G D) as (z & Hz & Hz').
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HU.
  pose proof (wf_type_sub _ _ _ _ _ (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) HB) as HBz.
  eapply we_trans; [exact (wf_exp_eq_sigma_sub_renamed _ _ _ _ _ _ _ _ Hz Hx Hz' Hf HA HB)|].
  eapply we_trans; [exact (wf_exp_eq_sigma_rename G _ z y _ _ Hz HU HBz)|].
  apply we_sigma; [exact Hy|exact HU|now apply exp_eq_refl|].
  eapply rename_lift_codomain_rename; eassumption.
Qed.

Lemma context_weakening_compose G D E f g :
  context_weakening G D g -> context_weakening D E f ->
  exists h, context_weakening G E h /\ wf_sub_eq G E (compose f g) h.
Proof.
  intro Hg. revert E f. induction Hg as [G HG|G D g x A i Hg IH Hx HA]; intros E f Hf.
  - exists f. split; [exact Hf|]. apply wse_id_l. now apply context_weakening_sub.
  - destruct (IH E f Hf) as (h & Hh & Heq).
    assert (HG : wf_ctx ((x,A)::G)) by (eapply wc_cons; eauto using wf_exp_ctx).
    pose proof (ws_weaken _ _ _ HG) as Hw.
    exists (compose h weaken). split; [econstructor; eassumption|].
    eapply wse_trans.
    + apply wse_sym. exact (wse_assoc _ _ _ _ _ _ _
        (context_weakening_sub _ _ _ Hf) (context_weakening_sub _ _ _ Hg) Hw).
    + exact (wse_comp _ _ _ _ _ _ _ (wse_wk _ _ _ HG) Heq).
Qed.

Lemma wf_eq_sub_comp_transport G D E f g h A M N i :
  wf_sub D E f -> wf_sub G D g -> wf_sub G E h ->
  wf_sub_eq G E (compose f g) h ->
  wf_exp E (typ i) A -> wf_exp E A M ->
  wf_exp_eq G (explicit A h) (explicit M h) N ->
  wf_exp_eq G (explicit (explicit A f) g) (explicit (explicit M f) g) N.
Proof.
  intros Hf Hg Hh Hsub HA HM HN.
  pose proof (ws_comp _ _ _ _ _ Hg Hf) as Hcomp.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hg Hf HA) as HAcomp.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ Hcomp Hsub (exp_eq_refl _ _ _ HA)) as HAeq.
  eapply wf_exp_eq_conv with (A := explicit A (compose f g)) (i := i).
  - eapply we_trans; [exact (we_sym _ _ _ _ (we_comp _ _ _ _ _ _ _ Hg Hf HM))|].
    eapply we_trans; [exact (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) Hsub)|].
    exact (wf_exp_eq_conv _ _ _ _ _ _ HN (wf_type_sub _ _ _ _ _ Hcomp HA) (we_sym _ _ _ _ HAeq)).
  - exact (wf_type_sub _ _ _ _ _ Hg (wf_type_sub _ _ _ _ _ Hf HA)).
  - exact HAcomp.
Qed.

Lemma value_realizes_weaken G D A a M m f : wf_exp G A M -> context_weakening D G f ->
  value_realizes G A a M m -> value_realizes D (explicit A f) a (explicit M f) m.
Proof.
  intros HM Hf HR E g Hg.
  destruct (context_weakening_compose _ _ _ _ _ Hg Hf) as (h & Hh & Hsub).
  destruct (HR _ _ Hh) as (W & RW & HW).
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  exists W; split; [exact RW|].
  exact (wf_eq_sub_comp_transport _ _ _ _ _ _ _ _ _ _
    (context_weakening_sub _ _ _ Hf) (context_weakening_sub _ _ _ Hg)
    (context_weakening_sub _ _ _ Hh) Hsub HA HM HW).
Qed.

Lemma neutral_realizes_weaken G D A M n f : wf_exp G A M -> context_weakening D G f ->
  neutral_realizes G A M n -> neutral_realizes D (explicit A f) (explicit M f) n.
Proof.
  intros HM Hf HR E g Hg.
  destruct (context_weakening_compose _ _ _ _ _ Hg Hf) as (h & Hh & Hsub).
  destruct (HR _ _ Hh) as (W & RW & HW).
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  exists W; split; [exact RW|].
  exact (wf_eq_sub_comp_transport _ _ _ _ _ _ _ _ _ _
    (context_weakening_sub _ _ _ Hf) (context_weakening_sub _ _ _ Hg)
    (context_weakening_sub _ _ _ Hh) Hsub HA HM HW).
Qed.

Lemma value_realizes_equivalent G A a a' M m m' i R : type_at i a a' R -> R m m' ->
  value_realizes G A a M m -> value_realizes G A a' M m'.
Proof.
  intros Htype Hm Hreal D f Hf.
  destruct (Hreal _ _ Hf) as (W & RW & HW).
  destruct (proj1 (proj2 (type_at_readback _ _ _ _ Htype)) _ _ Hm (root_scope D)) as (W' & RW1 & RW2).
  assert (W = W') by (eapply (proj1 readback_unique); eassumption). subst W'.
  exists W; auto.
Qed.

Lemma value_realizes_eq_subject G A M N a m : value_realizes G A a M m -> wf_exp_eq G A M N ->
  value_realizes G A a N m.
Proof.
  intros H Heq D f Hwk.
  pose proof (sub_eq_refl _ _ _ (context_weakening_sub _ _ _ Hwk)) as HF.
  destruct (H _ _ Hwk) as (W & RW & HW). exists W; split; [exact RW|].
  exact (we_trans _ _ _ _ _ (we_sym _ _ _ _ (we_sub _ _ _ _ _ _ _ Heq HF)) HW).
Qed.

Lemma value_realizes_subtyp G A B M a m i : value_realizes G A a M m -> wf_exp G (typ i) B ->
  wf_subtyp G A B -> value_realizes G B a M m.
Proof.
  intros H HB HAB D f Hwk.
  pose proof (context_weakening_sub _ _ _ Hwk) as Hf.
  destruct (H _ _ Hwk) as (W & RW & HW). exists W; split; [exact RW|].
  exact (we_subtyp _ _ _ _ _ _ HW (wf_type_sub _ _ _ _ _ Hf HB) (wf_subtyp_under_sub _ _ _ HAB _ _ Hf)).
Qed.

Definition type_realizes G A a i := forall D f, context_weakening D G f -> exists W,
  read_typ (root_scope D) a W /\ wf_exp_eq D (typ i) (explicit A f) (nf_to_exp W).

Lemma type_realizes_value G A a i : type_realizes G A a i ->
  value_realizes G (typ i) (d_univ i) A a.
Proof.
  intros H D f Hweak.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  destruct (H _ _ Hweak) as (W & RW & HW).
  exists W. split; [now constructor|].
  pose proof (wt_univ G i (proj2 (wf_sub_ctx _ _ _ Hf))) as HT.
  eapply wf_exp_eq_conv;
    [exact HW|exact (wf_type_sub _ _ _ _ _ Hf HT)|exact (we_sym _ _ _ _ (we_typ_sub _ _ _ _ Hf))].
Qed.

Lemma value_realizes_type G A a i : value_realizes G (typ i) (d_univ i) A a ->
  type_realizes G A a i.
Proof.
  intros H D f Hweak. pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  destruct (H _ _ Hweak) as (W & RW & HW). inversion RW; subst.
  exists W; split; [assumption|].
  exact (wf_exp_eq_conv _ _ _ _ _ _ HW (wt_univ D i (proj1 (wf_sub_ctx _ _ _ Hf))) (we_typ_sub _ _ _ _ Hf)).
Qed.

Lemma type_realizes_here G A a i : wf_exp G (typ i) A -> type_realizes G A a i ->
  exists W, read_typ (root_scope G) a W /\ wf_exp_eq G (typ i) A (nf_to_exp W).
Proof.
  intros HA HR. destruct (HR _ _ (cw_id _ (wf_exp_ctx _ _ _ HA))) as (W & RW & HW).
  exists W; split; [exact RW|]. eapply we_trans; [apply we_sym; now apply we_id|exact HW].
Qed.

Lemma value_realizes_here G A a M m : wf_exp G A M -> value_realizes G A a M m ->
  exists W, read_nf (root_scope G) (d_dom a m) W /\ wf_exp_eq G A M (nf_to_exp W).
Proof.
  intros HM HR. destruct (HR _ _ (cw_id _ (wf_exp_ctx _ _ _ HM))) as (W & RW & HW).
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  exists W; split; [exact RW|].
  eapply we_trans; [apply we_sym; now apply we_id|].
  exact (wf_exp_eq_conv _ _ _ _ _ _ HW HA (we_id _ _ _ HA)).
Qed.

Lemma type_realizes_universe G i : type_realizes G (typ i) (d_univ i) (S i).
Proof.
  intros D f Hweak. exists (nf_typ i); split; [constructor|].
  simpl. apply we_typ_sub with (D := G). now apply context_weakening_sub.
Qed.

Lemma type_realizes_nat G : type_realizes G nat_type d_nat 0.
Proof.
  intros D f Hweak. exists nf_nat; split; [constructor|].
  simpl. apply we_nat_sub with (D := G). now apply context_weakening_sub.
Qed.

Lemma type_realizes_cumul G A a i j : i <= j -> type_realizes G A a i -> type_realizes G A a j.
Proof.
  intros Hij H D f Hweak.
  destruct (Nat.eq_dec i j) as [-> | Hneq]; [now apply H|].
  pose proof (proj1 (wf_sub_ctx _ _ _ (context_weakening_sub _ _ _ Hweak))) as HD.
  destruct (H _ _ Hweak) as (W & RW & HW). exists W; split; [exact RW|].
  eapply we_subtyp with (A := typ i); [exact HW|now apply wt_univ|apply wst_univ; [exact HD|lia]].
Qed.

Lemma type_realizes_eq G A U V a u v i :
  wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  type_realizes G A a i -> value_realizes G A a U u -> value_realizes G A a V v ->
  type_realizes G (eq_ty A U V) (d_eq a u v) i.
Proof.
  intros HA HU HV HAr HUr HVr D f Hweak.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  destruct (HAr _ _ Hweak) as (WA & RA & EA).
  destruct (HUr _ _ Hweak) as (WU & RU & EU).
  destruct (HVr _ _ Hweak) as (WV & RV & EV).
  exists (nf_eq WA WU WV). split; [now apply rt_eq|].
  simpl. eapply we_trans; [exact (we_eq_sub _ _ _ _ _ _ _ Hf HA HU HV)|].
  exact (we_eq _ _ _ _ _ _ _ _ EA EU EV).
Qed.

Lemma value_realizes_zero G : value_realizes G nat_type d_nat zero d_zero.
Proof.
  intros D f Hweak. exists nf_zero; split; [constructor|].
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  eapply wf_exp_eq_conv; [exact (we_zero_sub _ _ _ Hf)| |exact (we_sym _ _ _ _ (we_nat_sub _ _ _ Hf))].
  apply wf_type_sub with (D := G); [exact Hf|].
  apply wt_nat. exact (proj2 (wf_sub_ctx _ _ _ Hf)).
Qed.

Lemma value_realizes_succ G M m : wf_exp G nat_type M -> value_realizes G nat_type d_nat M m ->
  value_realizes G nat_type d_nat (succ M) (d_succ m).
Proof.
  intros HM HR D f Hweak.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  pose proof (we_nat_sub _ _ _ Hf) as Hnat.
  pose proof (wf_sub_ctx _ _ _ Hf) as [HD HG].
  destruct (HR _ _ Hweak) as (W & RW & HW).
  exists (nf_succ W); split; [now apply rn_succ|].
  eapply wf_exp_eq_conv; [|exact (wf_type_sub _ _ _ _ _ Hf (wt_nat _ HG))|exact (we_sym _ _ _ _ Hnat)].
  eapply we_trans; [exact (we_succ_sub _ _ _ _ Hf HM)|].
  apply we_succ. exact (wf_exp_eq_conv _ _ _ _ _ _ HW (wt_nat _ HD) Hnat).
Qed.

Lemma value_realizes_refl G A M a m i : wf_exp G (typ i) A -> wf_exp G A M ->
  type_realizes G A a i -> value_realizes G A a M m ->
  value_realizes G (eq_ty A M M) (d_eq a m m) (refl_tm A M) (d_refl m).
Proof.
  intros HA HM HR HS D f Hweak.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  pose proof (we_eq_sub _ _ _ _ _ _ _ Hf HA HM HM) as Htype.
  destruct (HR _ _ Hweak) as (WA & RA & EA).
  destruct (HS _ _ Hweak) as (WM & RM & EM).
  exists (nf_refl WA WM); split; [now apply rn_refl|].
  simpl. eapply we_trans; [exact (we_refl_sub _ _ _ _ _ _ Hf HA HM)|].
  eapply wf_exp_eq_conv;
    [exact (we_refl _ _ _ _ _ _ EA EM)|exact (wf_type_sub _ _ _ _ _ Hf (wt_eq _ _ _ _ _ HA HM HM))|
      exact (we_sym _ _ _ _ Htype)].
Qed.

Lemma fresh_new G : new G (fresh (root_scope G)).
Proof. apply fresh_outside_scope. Qed.

Lemma value_realizes_function G A x B M a r y C m i : new G x ->
  wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B -> wf_exp G (pi A x B) M ->
  type_realizes G A a i ->
  (forall D f, context_weakening D G f ->
   let z := fresh (root_scope D) in
   exists b v,
     eval_exp C ((y,reflect_at a (root_scope D))::r) b /\
     eval_app m (reflect_at a (root_scope D)) v /\
     value_realizes ((z,explicit A f)::D) (explicit B (rename_lift f x z)) b
       (NamedSurface.app (explicit (explicit M f) weaken) (var z)) v) ->
  value_realizes G (pi A x B) (d_pi a r y C) M m.
Proof.
  intros Hx HA HB HM HR HS D f Hweak.
  set (z := fresh (root_scope D)).
  pose proof (fresh_new D) as Hz.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) HB) as HB'.
  pose proof (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hf HA HB) as Hpi.
  pose proof (wt_pi _ _ _ _ _ Hz HA' HB') as HP.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HM) HP Hpi) as HM'.
  pose proof (wf_fn_eta_body _ _ _ _ _ _ Hz HA' HB' HM') as Hbody.
  destruct (HR _ _ Hweak) as (WA & RA & EA).
  destruct (HS _ _ Hweak) as (b & v & Eb & Ev & Sb).
  destruct (value_realizes_here _ _ _ _ _ Hbody Sb) as (WB & RB & EB).
  exists (nf_fn WA z WB). split; [eapply rn_fn; eassumption|].
  simpl. eapply wf_exp_eq_conv;
    [|exact (wf_type_sub _ _ _ _ _ Hf (wt_pi _ _ _ _ _ Hx HA HB))|exact (we_sym _ _ _ _ Hpi)].
  eapply we_trans; [exact (we_eta _ _ _ _ _ _ Hz HA' HB' HM')|].
  exact (we_fn _ _ _ _ _ _ _ _ Hz HA' EA EB).
Qed.

Lemma wf_type_eq_cumul G A B i j :
  wf_exp_eq G (typ i) A B -> i <= j -> wf_exp_eq G (typ j) A B.
Proof.
  intros H Hij. destruct (Nat.eq_dec i j) as [->|Hne]; [exact H|].
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 typing_contexts)))) _ _ _ _ H) as HG.
  eapply we_subtyp; [exact H|exact (wt_univ _ _ HG)|].
  apply wst_univ; [exact HG|lia].
Qed.

Lemma type_realizers_agree G A B a b i j k R :
  wf_exp G (typ i) A -> wf_exp G (typ j) B ->
  type_at k a b R -> type_realizes G A a i -> type_realizes G B b j ->
  wf_exp_eq G (typ (Nat.max i j)) A B.
Proof.
  intros HA HB HT Hra Hrb.
  destruct (type_realizes_here _ _ _ _ HA Hra) as (WA & RA & EA).
  destruct (type_realizes_here _ _ _ _ HB Hrb) as (WB & RB & EB).
  destruct (proj1 (type_at_readback _ _ _ _ HT) (root_scope G)) as (W & Ra & Rb).
  assert (WA = W) by (eapply (proj2 (proj2 readback_unique)); eassumption).
  assert (WB = W) by (eapply (proj2 (proj2 readback_unique)); eassumption).
  subst WA WB. eapply we_trans.
  - exact (wf_type_eq_cumul _ _ _ _ _ EA (Nat.le_max_l _ _)).
  - apply we_sym. exact (wf_type_eq_cumul _ _ _ _ _ EB (Nat.le_max_r _ _)).
Qed.

Definition scopes_agree (G H : scope) :=
  length G = length H /\ NoDup G /\ NoDup H.

Lemma scopes_agree_under G H : scopes_agree G H -> scopes_agree (under G) (under H).
Proof.
  intros (E & HG & HH). unfold scopes_agree, under. simpl.
  repeat split; eauto using NoDup, fresh_outside_scope.
Qed.

Lemma same_var_nth G H k x y : scopes_agree G H -> k < length G ->
  same_var (combine G H) (nth k G x) (nth k H y) = true.
Proof.
  intros (E & HG & HH). revert H k E HH.
  induction HG as [|g G Hg HG IH]; intros [|h H] [|k] E HH Hk;
    simpl in *; try discriminate; try lia.
  - now rewrite !Nat.eqb_refl.
  - inversion HH as [|? ? Hh HH']; subst.
    assert (EG : (nth k G x =? g) = false).
    { apply Nat.eqb_neq. intro Eq. apply Hg. rewrite <- Eq. apply nth_In. lia. }
    assert (EH : (nth k H y =? h) = false).
    { apply Nat.eqb_neq. intro Eq. apply Hh. rewrite <- Eq. apply nth_In. lia. }
    rewrite EG, EH. apply IH; try assumption; lia.
Qed.

Lemma scope_var_alpha G H l : scopes_agree G H ->
  same_var (combine G H) (nth (length G - l - 1) G (fresh G))
    (nth (length H - l - 1) H (fresh H)) = true.
Proof.
  intros E. destruct E as (E & HG & HH).
  destruct G as [|g G], H as [|h H]; simpl in E; try discriminate.
  - reflexivity.
  - change (length (g::G) = length (h::H)) in E.
    rewrite <- E.
    apply same_var_nth; [now repeat split|].
    change (S (length G) - l - 1 < S (length G)).
    pose proof (Nat.le_sub_l (S (length G)) l).
    lia.
Qed.

Lemma reflect_agree a G H : scopes_agree G H -> reflect_at a G = reflect_at a H.
Proof. intros [E _]. unfold reflect_at. now rewrite E. Qed.

Lemma readback_across_scopes :
  (forall G d W, read_nf G d W -> forall H, scopes_agree G H ->
    exists V, read_nf H d V /\ alpha (combine G H) (nf_to_exp W) (nf_to_exp V)) /\
  (forall G d W, read_ne G d W -> forall H, scopes_agree G H ->
    exists V, read_ne H d V /\ alpha (combine G H) (ne_to_exp W) (ne_to_exp V)) /\
  (forall G a W, read_typ G a W -> forall H, scopes_agree G H ->
    exists V, read_typ H a V /\ alpha (combine G H) (nf_to_exp W) (nf_to_exp V)).
Proof.
  apply readback_ind; cbv beta.
  - intros G i a A R IH H E. destruct (IH _ E) as (A' & RA & EA).
    exists A'. split; eauto using rn_type.
  - intros G H E. exists nf_zero. split; [constructor|exact I].
  - intros G m M R IH H E. destruct (IH _ E) as (M' & RM & EM).
    exists (nf_succ M'). split; eauto using rn_succ.
  - intros G a m M R IH H E. destruct (IH _ E) as (M' & RM & EM).
    exists (nf_neut M'). split; eauto using rn_nat_neut.
  - intros G a r x B m A v b M RA IHA Ev Eb RM IHM H E.
    destruct (IHA _ E) as (A' & RA' & EA).
    destruct (IHM _ (scopes_agree_under _ _ E)) as (M' & RM' & EM).
    rewrite (reflect_agree a _ _ E) in Ev, Eb.
    exists (nf_fn A' (fresh H) M'). split; [eapply rn_fn; eassumption|now split].
  - intros G a r x B m A b W u v c M N RA IHA Eb RB IHB Eu Ev Ec RM IHM RN IHN H E.
    destruct (IHA _ E) as (A' & RA' & EA).
    destruct (IHB _ (scopes_agree_under _ _ E)) as (W' & RW' & EW).
    destruct (IHM _ E) as (M' & RM' & EM).
    destruct (IHN _ E) as (N' & RN' & EN).
    rewrite (reflect_agree a _ _ E) in Eb.
    exists (nf_pair M' A' N' (fresh H) W'). split; [eapply rn_sigma; eassumption|now repeat split].
  - intros G a u v m A M RA IHA RM IHM H E.
    destruct (IHA _ E) as (A' & RA' & EA).
    destruct (IHM _ E) as (M' & RM' & EM).
    exists (nf_refl A' M'). split; [eapply rn_refl; eassumption|now split].
  - intros G a u v b n N RN IHN H E. destruct (IHN _ E) as (N' & RN' & EN).
    exists (nf_neut N'). split; eauto using rn_eq_neut.
  - intros G a b c m M RM IHM H E. destruct (IHM _ E) as (M' & RM' & EM).
    exists (nf_neut M'). split; eauto using rn_neut.
  - intros G l H E. eexists. split; [apply re_var|apply scope_var_alpha; exact E].
  - intros G r x B mz p h K n b W bz Z bs ms K' N Eb RB IHB Ebz RZ IHZ Ebs Ems RK IHK RN IHN H E.
    pose proof (scopes_agree_under _ _ E) as E1.
    pose proof (scopes_agree_under _ _ E1) as E2.
    destruct (IHB _ E1) as (WH & RH & EH).
    destruct (IHZ _ E) as (ZH & RZH & EZH).
    destruct (IHK _ E2) as (KH & RKH & EKH).
    destruct (IHN _ E) as (NH & RNH & ENH).
    rewrite (reflect_agree d_nat _ _ E) in Eb, Ebs, Ems.
    rewrite (reflect_agree b _ _ E1) in Ems.
    exists (ne_natrec (fresh H) WH ZH (fresh H) (fresh (under H)) KH NH).
    split; [eapply re_natrec; eassumption|now repeat split].
  - intros G f a F A RF IHF RA IHA H E.
    destruct (IHF _ E) as (F' & RF' & EF).
    destruct (IHA _ E) as (A' & RA' & EA).
    exists (ne_app F' A'). split; [now constructor|now split].
  - intros G m M RM IH H E. destruct (IH _ E) as (M' & RM' & EM).
    exists (ne_fst M'). split; eauto using re_fst.
  - intros G m M RM IH H E. destruct (IH _ E) as (M' & RM' & EM).
    exists (ne_snd M'). split; eauto using re_snd.
  - intros G r a x y q B b BR u v n A U V c C cb br BR' N RA IHA RU IHU RV IHV Ec RC IHC Ecb Ebr
      RBR IHBR RN IHN H E.
    pose proof (scopes_agree_under _ _ E) as E1.
    pose proof (scopes_agree_under _ _ E1) as E2.
    pose proof (scopes_agree_under _ _ E2) as E3.
    destruct (IHA _ E) as (AH & RAH & EAH).
    destruct (IHU _ E) as (UH & RUH & EUH).
    destruct (IHV _ E) as (VH & RVH & EVH).
    destruct (IHC _ E3) as (CH & RCH & ECH).
    destruct (IHBR _ E1) as (BRH & RBRH & EBRH).
    destruct (IHN _ E) as (NH & RNH & ENH).
    rewrite (reflect_agree a _ _ E) in Ec, Ecb, Ebr.
    rewrite (reflect_agree a _ _ E1) in Ec.
    rewrite (reflect_agree _ _ _ E2) in Ec.
    exists (ne_eqrec AH (fresh H) (fresh (under H)) (fresh (under (under H))) CH
      (fresh H) BRH UH VH NH). split; [eapply re_eqrec; eassumption|now repeat split].
  - intros G i H E. exists (nf_typ i). split; [constructor|reflexivity].
  - intros G H E. exists nf_nat. split; [constructor|exact I].
  - intros G a r x B b A W RA IHA Eb RB IHB H E.
    destruct (IHA _ E) as (A' & RA' & EA).
    destruct (IHB _ (scopes_agree_under _ _ E)) as (W' & RW' & EW).
    rewrite (reflect_agree _ _ _ E) in Eb.
    exists (nf_pi A' (fresh H) W'). split; [eapply rt_pi; eassumption|now split].
  - intros G a r x B b A W RA IHA Eb RB IHB H E.
    destruct (IHA _ E) as (A' & RA' & EA).
    destruct (IHB _ (scopes_agree_under _ _ E)) as (W' & RW' & EW).
    rewrite (reflect_agree _ _ _ E) in Eb.
    exists (nf_sigma A' (fresh H) W'). split; [eapply rt_sigma; eassumption|now split].
  - intros G a u v A U V RA IHA RU IHU RV IHV H E.
    destruct (IHA _ E) as (A' & RA' & EA).
    destruct (IHU _ E) as (U' & RU' & EU).
    destruct (IHV _ E) as (V' & RV' & EV).
    exists (nf_eq A' U' V'). split; [now constructor|now repeat split].
  - intros G a n N RN IHN H E. destruct (IHN _ E) as (N' & RN' & EN).
    exists (nf_neut N'). split; eauto using rt_neut.
Qed.

Inductive natural_realizes G : exp -> domain -> Prop :=
| nr_zero M :
    wf_exp G nat_type M -> wf_exp_eq G nat_type M zero ->
    natural_realizes G M d_zero
| nr_succ M N m :
    wf_exp G nat_type M -> wf_exp_eq G nat_type M (succ N) ->
    natural_realizes G N m -> natural_realizes G M (d_succ m)
| nr_neutral M a n :
    wf_exp G nat_type M -> neutral_realizes G nat_type M n ->
    natural_realizes G M (d_neut a n).

Lemma natural_realizes_typed G M m : natural_realizes G M m -> wf_exp G nat_type M.
Proof. intro H; now inversion H. Qed.

Lemma natural_realizes_convert G M N m :
  natural_realizes G M m -> wf_exp G nat_type N ->
  wf_exp_eq G nat_type M N -> natural_realizes G N m.
Proof.
  intros H HN HE. inversion H; subst.
  - apply nr_zero; [exact HN|eauto using we_sym, we_trans].
  - eapply nr_succ; [exact HN|eauto using we_sym, we_trans|eassumption].
  - apply nr_neutral; [exact HN|eauto using neutral_realizes_eq_subject].
Qed.

Lemma natural_realizes_quote G M m :
  natural_realizes G M m -> value_realizes G nat_type d_nat M m.
Proof.
  intro H. induction H as [M HM E|M N m HM E Hr IH|M a n HM Hn].
  - eapply value_realizes_eq_subject; [apply value_realizes_zero|now apply we_sym].
  - eapply value_realizes_eq_subject; [|now apply we_sym, E].
    apply value_realizes_succ; [exact (natural_realizes_typed _ _ _ Hr)|exact IH].
  - exact (neutral_realizes_value_without_eta _ _ _ _ _ _ _ _ _
      (st_nat (lower_universes 0) 0) I Hn).
Qed.

Lemma wf_nat_under_sub G D f M : wf_sub G D f -> wf_exp D nat_type M ->
  wf_exp G nat_type (explicit M f).
Proof.
  intros Hf HM. eapply wf_exp_conv.
  - exact (wt_sub _ _ _ _ _ Hf HM).
  - exact (wt_nat _ (proj1 (wf_sub_ctx _ _ _ Hf))).
  - exact (we_nat_sub _ _ _ Hf).
Qed.

Lemma wf_eq_nat_under_sub G D f M N : wf_sub G D f -> wf_exp_eq D nat_type M N ->
  wf_exp_eq G nat_type (explicit M f) (explicit N f).
Proof.
  intros Hf HE. eapply wf_exp_eq_conv.
  - exact (we_sub _ _ _ _ _ _ _ HE (sub_eq_refl _ _ _ Hf)).
  - exact (wt_nat _ (proj1 (wf_sub_ctx _ _ _ Hf))).
  - exact (we_nat_sub _ _ _ Hf).
Qed.

Lemma natural_realizes_weaken G D f M m :
  context_weakening D G f -> natural_realizes G M m ->
  natural_realizes D (explicit M f) m.
Proof.
  intros Hweak Hr.
  pose proof (context_weakening_sub _ _ _ Hweak) as Hf.
  induction Hr as [M HM E|M N m HM E Hr IH|M a n HM Hn].
  - apply nr_zero; [now apply wf_nat_under_sub with (D := G)|].
    eauto using wf_eq_nat_under_sub, we_zero_sub, we_trans.
  - eapply nr_succ; [now apply wf_nat_under_sub with (D := G)| |exact IH].
    eapply we_trans with (N := explicit (succ N) f).
    + exact (wf_eq_nat_under_sub _ _ _ _ _ Hf E).
    + exact (we_succ_sub _ _ _ _ Hf (natural_realizes_typed _ _ _ Hr)).
  - apply nr_neutral; [now apply wf_nat_under_sub with (D := G)|].
    pose proof (neutral_realizes_weaken _ _ _ _ _ _ HM Hweak Hn) as Hne.
    pose proof (wt_nat _ (proj1 (wf_sub_ctx _ _ _ Hf))) as HT.
    exact (neutral_realizes_subtyp _ _ _ _ _ _ Hne HT (wst_eq _ _ _ _ HT (we_nat_sub _ _ _ Hf))).
Qed.

Lemma wf_natrec_argument G x h A Z K M N i :
  new G x -> new ((x,nat_type)::G) h -> wf_exp ((x,nat_type)::G) (typ i) A ->
  wf_exp G (inst A x zero) Z -> wf_exp ((h,A)::(x,nat_type)::G) (nat_step_type A x) K ->
  wf_exp_eq G nat_type M N ->
  wf_exp_eq G (inst A x M) (natrec x A Z x h K M) (natrec x A Z x h K N).
Proof. intros; eapply we_natrec; eauto using exp_eq_refl. Qed.

Lemma wf_eq_result_congruence G A x y q B U U' V V' P P' i j :
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  wf_exp (eq_ctx G A x y q) (typ j) B -> wf_exp G (eq_ty A U V) P ->
  wf_exp_eq G A U U' -> wf_exp_eq G A V V' -> wf_exp_eq G (eq_ty A U V) P P' ->
  wf_exp_eq G (typ j) (eq_result B identity x y q U V P) (eq_result B identity x y q U' V' P').
Proof.
  intros Hnew HA HU HV HB HP EU EV EP.
  destruct (wf_eq_result_prefix _ _ _ _ _ _ _ _ Hnew HA HU HV) as (Hg & EY & HQ & EQ).
  pose proof (wf_eq_result_substitution _ _ _ _ _ _ _ _ _ Hnew HA HU HV HP) as HS.
  pose proof (wf_exp_ctx _ _ _ HA) as HG.
  pose proof (ws_inst _ _ _ _ _ (proj1 Hnew) HA HU) as Hf.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ Hf))) as Hw.
  unfold eq_result. eapply wf_type_eq_sub; [exact HS| |now apply exp_eq_refl].
  eapply wse_ext; [exact (proj2 (proj2 Hnew))| |exact HQ|].
  - eapply wse_ext; [exact (proj1 (proj2 Hnew))| |eapply wf_type_sub; eassumption|].
    + apply wse_ext with (i := i); [exact (proj1 Hnew)|exact (wse_id _ HG)|exact HA|].
      eapply wf_exp_eq_conv; [exact EU|exact (wf_type_sub _ _ _ _ _ (ws_id _ HG) HA)|].
      exact (we_sym _ _ _ _ (we_id _ _ _ HA)).
    + eapply wf_exp_eq_conv; [exact EV|eapply wf_type_sub; [exact Hf|]|exact (we_sym _ _ _ _ EY)].
      exact (wf_type_sub _ _ _ _ _ Hw HA).
  - eapply wf_exp_eq_conv; [exact EP|exact (wf_type_sub _ _ _ _ _ Hg HQ)|exact (we_sym _ _ _ _ EQ)].
Qed.

Lemma wf_eqrec_beta_congr G A x y q B BR U V P M i j :
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  wf_exp G A M -> wf_exp (eq_ctx G A x y q) (typ j) B ->
  wf_exp ((x,A)::G) (eq_branch_type A B x y q) BR -> wf_exp G (eq_ty A U V) P ->
  wf_exp_eq G A U M -> wf_exp_eq G A V M ->
  wf_exp_eq G (eq_ty A U V) P (refl_tm A M) ->
  wf_exp_eq G (eq_result B identity x y q U V P) (eqrec A x y q B x BR U V P) (inst BR x M).
Proof.
  intros Hnew HA HU HV HM HB HBR HP EU EV EP.
  eapply we_trans.
  - exact (we_eqrec G A A x y q B B BR BR U M V M P (refl_tm A M) i j Hnew HA HU HV
      (exp_eq_refl _ _ _ HA) EU EV (exp_eq_refl _ _ _ HB) (exp_eq_refl _ _ _ HBR) EP).
  - eapply wf_exp_eq_conv.
    + exact (we_eqrec_beta _ _ _ _ _ _ _ _ _ _ Hnew HA HM HB HBR).
    + exact (wf_eq_result _ _ _ _ _ _ _ _ _ _ _ Hnew HA HU HV HB HP).
    + apply we_sym. eapply wf_eq_result_congruence; eassumption.
Qed.

Lemma value_realizers_agree G A a b M N m n i R :
  wf_exp G A M -> wf_exp G A N -> type_at i a b R -> R m n ->
  value_realizes G A a M m -> value_realizes G A b N n ->
  wf_exp_eq G A M N.
Proof.
  intros HM HN HT Hmn HR HS.
  pose proof (value_realizes_equivalent _ _ _ _ _ _ _ _ _ HT Hmn HR) as HR'.
  destruct (value_realizes_here _ _ _ _ _ HM HR') as (W & RW & EW).
  destruct (value_realizes_here _ _ _ _ _ HN HS) as (V & RV & EV).
  assert (V = W) by (eapply (proj1 readback_unique); eassumption). subst V.
  eauto using we_trans, we_sym.
Qed.

Ltac remove_alpha_suffix :=
  match goal with
  | H : alpha _ ?s ?t, IH : forall _ _ _, alpha (_ ++ matching_names _) ?s _ -> _
      |- alpha ?rho ?s ?t => eapply (IH t rho); exact H
  | H : alpha_sub _ ?s ?t, IH : forall _ _ _, alpha_sub (_ ++ matching_names _) ?s _ -> _
      |- alpha_sub ?rho ?s ?t => eapply (IH t rho); exact H
  end.

Lemma alpha_remove_matching_names :
  (forall M N rho ns, alpha (rho ++ matching_names ns) M N -> alpha rho M N) /\
  (forall f g rho ns, alpha_sub (rho ++ matching_names ns) f g -> alpha_sub rho f g).
Proof.
  apply exp_sub_ind; intros;
    match goal with
    | H : alpha _ _ ?M |- _ => destruct M
    | H : alpha_sub _ _ ?s |- _ => destruct s
    end; cbn in *; try contradiction; try assumption;
    try (rewrite same_var_matching_names in *; assumption);
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try solve [repeat split; first [assumption | remove_alpha_suffix]];
    match goal with H : context [paired_subject (?rho ++ matching_names ?ns) ?s ?t] |- _ =>
      destruct (paired_subject_matching_names s t rho ns) as (ns' & Hns);
      rewrite Hns in H
    end; split; remove_alpha_suffix.
Qed.

Lemma combine_same_scope G : combine G G = matching_names G.
Proof. induction G; simpl; congruence. Qed.

Lemma wf_ctx_scope_nodup G : wf_ctx G -> NoDup (root_scope G).
Proof. intro H; induction H; simpl; now constructor. Qed.

Lemma neutral_realizes_here G A M n :
  wf_exp G A M -> neutral_realizes G A M n ->
  exists N, read_ne (root_scope G) n N /\ wf_exp_eq G A M (ne_to_exp N).
Proof.
  intros HM HR. destruct (HR _ _ (cw_id _ (wf_exp_ctx _ _ _ HM))) as (N & RN & HN).
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  exists N; split; [exact RN|].
  eapply we_trans; [apply we_sym; now apply we_id|].
  exact (wf_exp_eq_conv _ _ _ _ _ _ HN HA (we_id _ _ _ HA)).
Qed.

Lemma neutral_natrec_quote G x h A Z K M i r n mz b bz bs ms sx sh SA SK :
  new G x -> new ((x,nat_type)::G) h ->
  wf_exp ((x,nat_type)::G) (typ i) A -> wf_exp G (inst A x zero) Z ->
  wf_exp ((h,A)::(x,nat_type)::G) (nat_step_type A x) K ->
  wf_exp G nat_type M ->
  eval_exp SA ((sx,reflect_at d_nat (root_scope G))::r) b ->
  eval_exp SA ((sx,d_zero)::r) bz ->
  eval_exp SA ((sx,d_succ (reflect_at d_nat (root_scope G)))::r) bs ->
  eval_exp SK ((sh,reflect_at b (x::root_scope G))::(sx,reflect_at d_nat (root_scope G))::r) ms ->
  type_realizes ((x,nat_type)::G) A b i ->
  value_realizes G (inst A x zero) bz Z mz ->
  value_realizes ((h,A)::(x,nat_type)::G) (nat_step_type A x) bs K ms ->
  neutral_realizes G nat_type M n ->
  exists N, read_ne (root_scope G) (d_natrec r sx SA mz sx sh SK n) N /\
    wf_exp_eq G (inst A x M) (natrec x A Z x h K M) (ne_to_exp N).
Proof.
  intros Hx Hh HA HZ HK HM Eb Ebz Ebs Ems HRA HRZ HRK HRM.
  destruct (type_realizes_here _ _ _ _ HA HRA) as (WA & RA & EA).
  destruct (value_realizes_here _ _ _ _ _ HZ HRZ) as (WZ & RZ & EZ).
  destruct (value_realizes_here _ _ _ _ _ HK HRK) as (WK & RK & EK).
  destruct (neutral_realizes_here _ _ _ _ HM HRM) as (NM & RM & EM).
  set (s := root_scope G) in *.
  assert (Hs : NoDup s) by exact (wf_ctx_scope_nodup _ (wf_exp_ctx _ _ _ HM)).
  assert (Hscope1 : scopes_agree (x::s) (under s)).
  { repeat split; [apply NoDup_cons; assumption|apply NoDup_cons; auto using fresh_outside_scope]. }
  assert (Hscope2 : scopes_agree (h::x::s) (under (under s))).
  { repeat split.
    - apply NoDup_cons; [exact Hh|exact (proj1 (proj2 Hscope1))].
    - apply NoDup_cons; [exact (fresh_outside_scope (under s))|exact (proj2 (proj2 Hscope1))]. }
  destruct (proj2 (proj2 readback_across_scopes) _ _ _ RA _ Hscope1) as (VA & QA & XA).
  destruct (proj1 readback_across_scopes _ _ _ RK _ Hscope2) as (VK & QK & XK).
  rewrite (reflect_agree b _ _ Hscope1) in Ems.
  exists (ne_natrec (fresh s) VA WZ (fresh s) (fresh (under s)) VK NM).
  split; [eapply re_natrec; eassumption|].
  eapply we_alpha with (N := natrec x (nf_to_exp WA) (nf_to_exp WZ) x h (nf_to_exp WK) (ne_to_exp NM)).
  - exact (we_natrec _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh HA EA EZ EK EM).
  - apply exp_alpha_refl.
  - apply exp_alpha_refl.
  - simpl. repeat split; try apply exp_alpha_refl.
    + apply (proj1 alpha_remove_matching_names _ _ [(x,fresh s)] s).
      simpl in XA. now rewrite combine_same_scope in XA.
    + apply (proj1 alpha_remove_matching_names _ _ [(h,fresh (under s));(x,fresh s)] s).
      simpl in XK. now rewrite combine_same_scope in XK.
Qed.

Lemma neutral_eqrec_quote G A x y q B BR U V P i j r a u v n c cb br sx sy sq SB SBR :
  let s := root_scope G in
  let l := reflect_at a s in
  let t := reflect_at a (under s) in
  let p := reflect_at (d_eq a l t) (under (under s)) in
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  wf_exp (eq_ctx G A x y q) (typ j) B ->
  wf_exp ((x,A)::G) (eq_branch_type A B x y q) BR -> wf_exp G (eq_ty A U V) P ->
  eval_exp SB ((sq,p)::(sy,t)::(sx,l)::r) c ->
  eval_exp SB ((sq,d_refl l)::(sy,l)::(sx,l)::r) cb ->
  eval_exp SBR ((sx,l)::r) br ->
  type_realizes G A a i -> value_realizes G A a U u -> value_realizes G A a V v ->
  type_realizes (eq_ctx G A x y q) B c j ->
  value_realizes ((x,A)::G) (eq_branch_type A B x y q) cb BR br ->
  neutral_realizes G (eq_ty A U V) P n ->
  exists N, read_ne s (d_eqrec r a sx sy sq SB sx SBR u v n) N /\
    wf_exp_eq G (eq_result B identity x y q U V P) (eqrec A x y q B x BR U V P) (ne_to_exp N).
Proof.
  cbv zeta.
  intros Hnew HA HU HV HB HBR HP Ec Ecb Ebr HRA HRU HRV HRB HRBR HRP.
  destruct (type_realizes_here _ _ _ _ HA HRA) as (WA & RA & EA).
  destruct (value_realizes_here _ _ _ _ _ HU HRU) as (WU & RU & EU).
  destruct (value_realizes_here _ _ _ _ _ HV HRV) as (WV & RV & EV).
  destruct (type_realizes_here _ _ _ _ HB HRB) as (WB & RB & EB).
  destruct (value_realizes_here _ _ _ _ _ HBR HRBR) as (WBR & RBR & EBR).
  destruct (neutral_realizes_here _ _ _ _ HP HRP) as (NP & RP & EP).
  set (s := root_scope G) in *.
  assert (Hs : NoDup s) by exact (wf_ctx_scope_nodup _ (wf_exp_ctx _ _ _ HA)).
  assert (Hscope1 : scopes_agree (x::s) (under s)).
  { repeat split; [exact (NoDup_cons _ (proj1 Hnew) Hs)|apply NoDup_cons; auto using fresh_outside_scope]. }
  assert (Hscope3 : scopes_agree (q::y::x::s) (under (under (under s)))).
  { repeat split.
    - apply NoDup_cons; [exact (proj2 (proj2 Hnew))|].
      exact (NoDup_cons _ (proj1 (proj2 Hnew)) (proj1 (proj2 Hscope1))).
    - repeat apply NoDup_cons; auto using fresh_outside_scope. }
  change (read_typ (q::y::x::s) c WB) in RB.
  change (read_nf (x::s) (d_dom cb br) WBR) in RBR.
  destruct (proj2 (proj2 readback_across_scopes) _ _ _ RB _ Hscope3) as (VB & QB & XB).
  destruct (proj1 readback_across_scopes _ _ _ RBR _ Hscope1) as (VBR & QBR & XBR).
  exists (ne_eqrec WA (fresh s) (fresh (under s)) (fresh (under (under s))) VB (fresh s) VBR WU WV NP).
  split; [eapply re_eqrec; eassumption|].
  eapply we_alpha with (N := eqrec (nf_to_exp WA) x y q (nf_to_exp WB) x
    (nf_to_exp WBR) (nf_to_exp WU) (nf_to_exp WV) (ne_to_exp NP)).
  - exact (we_eqrec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hnew HA HU HV EA EU EV EB EBR EP).
  - apply exp_alpha_refl.
  - apply exp_alpha_refl.
  - simpl. repeat split; try apply exp_alpha_refl.
    + apply (proj1 alpha_remove_matching_names _ _
        [(q,fresh (under (under s)));(y,fresh (under s));(x,fresh s)] s).
      simpl in XB. now rewrite combine_same_scope in XB.
    + apply (proj1 alpha_remove_matching_names _ _ [(x,fresh s)] s).
      simpl in XBR. now rewrite combine_same_scope in XBR.
Qed.

Lemma eqrec_realizer_beta G A x y q B BR U V P M i j k R a u v m :
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  wf_exp G A M -> wf_exp (eq_ctx G A x y q) (typ j) B ->
  wf_exp ((x,A)::G) (eq_branch_type A B x y q) BR -> wf_exp G (eq_ty A U V) P ->
  type_at k a a R -> R u m -> R v m ->
  type_realizes G A a i -> value_realizes G A a U u -> value_realizes G A a V v ->
  value_realizes G A a M m ->
  value_realizes G (eq_ty A U V) (d_eq a u v) P (d_refl m) ->
  wf_exp_eq G (eq_result B identity x y q U V P) (eqrec A x y q B x BR U V P) (inst BR x M).
Proof.
  intros Hnew HA HU HV HM HB HBR HP HT Hum Hvm HRA HRU HRV HRM HRP.
  pose proof (value_realizers_agree _ _ _ _ _ _ _ _ _ _ HU HM HT Hum HRU HRM) as EU.
  pose proof (value_realizers_agree _ _ _ _ _ _ _ _ _ _ HV HM HT Hvm HRV HRM) as EV.
  eapply wf_eqrec_beta_congr; try eassumption.
  destruct (value_realizes_here _ _ _ _ _ HP HRP) as (W & RW & EW).
  pose proof (wt_refl _ _ _ _ HA HM) as HTm.
  pose proof (value_realizes_refl _ _ _ _ _ _ HA HM HRA HRM) as HR'.
  destruct (value_realizes_here _ _ _ _ _ HTm HR') as (W' & RW' & EW').
  assert (RW'' : read_nf (root_scope G) (d_dom (d_eq a u v) (d_refl m)) W').
  { inversion RW'; subst. now apply rn_refl. }
  assert (W = W') by (eapply (proj1 readback_unique); eassumption). subst W'.
  eapply we_trans; [exact EW|apply we_sym].
  eapply wf_exp_eq_conv; [exact EW'|exact (wt_eq _ _ _ _ _ HA HU HV)|].
  exact (we_eq _ _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HA) (we_sym _ _ _ _ EU) (we_sym _ _ _ _ EV)).
Qed.

Definition realization_relation :=
  context -> exp -> domain -> exp -> domain -> Prop.

Definition realization_respects_equations (P : realization_relation) :=
  forall G A B a M N m i,
    wf_exp G (typ i) B -> wf_exp_eq G (typ i) A B -> wf_exp_eq G B M N ->
    P G A a M m -> P G B a N m.

Definition realization_respects_weakening (P : realization_relation) :=
  forall G D f A a M m,
    wf_exp G A M -> context_weakening D G f ->
    P G A a M m -> P D (explicit A f) a (explicit M f) m.

Lemma value_realizes_respects_equations : realization_respects_equations value_realizes.
Proof.
  intros G A B a M N m i HB HAB HMN HP.
  exact (value_realizes_eq_subject _ _ _ _ _ _
    (value_realizes_subtyp _ _ _ _ _ _ _ HP HB (wst_eq _ _ _ _ HB HAB)) HMN).
Qed.

Definition realizing_substitution (P : realization_relation) G D f r :=
  wf_sub G D f /\ environments_related D r r /\
  forall x A m, ctx_lookup x A D -> lookup_name x r = Some m ->
    exists a, eval_exp A r a /\ P G (explicit A f) a (explicit (var x) f) m.

Lemma realizing_substitution_change P G D f g r :
  realization_respects_equations P ->
  realizing_substitution P G D f r -> wf_sub G D g -> wf_sub_eq G D f g ->
  realizing_substitution P G D g r.
Proof.
  intros Hconv (Hf & Hr & Hvar) Hg Hfg.
  split; [exact Hg|]. split; [exact Hr|].
  intros x A m HX EX.
  pose proof (proj2 (wf_sub_ctx _ _ _ Hf)) as HD.
  destruct (wf_lookup_type _ _ _ HD HX) as (i & HA).
  destruct (Hvar _ _ _ HX EX) as (a & EA & HR).
  exists a. split; [exact EA|].
  pose proof (wf_type_sub _ _ _ _ _ Hg HA) as HB.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ Hf Hfg (exp_eq_refl _ _ _ HA)) as HE.
  eapply Hconv; [exact HB|exact HE| |exact HR].
  eapply wf_exp_eq_conv; [|exact HB|exact HE].
  exact (we_sub _ _ _ _ _ _ _ (we_var _ _ _ HD HX) Hfg).
Qed.

Lemma realizing_substitution_weaken P G D E f g r :
  realization_respects_equations P -> realization_respects_weakening P ->
  realizing_substitution P D E f r -> context_weakening G D g ->
  realizing_substitution P G E (compose f g) r.
Proof.
  intros Hconv Hweak (Hf & Hr & Hvar) Hgd.
  pose proof (context_weakening_sub _ _ _ Hgd) as Hg.
  pose proof (ws_comp _ _ _ _ _ Hg Hf) as Hfg.
  split; [exact Hfg|]. split; [exact Hr|].
  intros x A m HX EX.
  pose proof (proj2 (wf_sub_ctx _ _ _ Hf)) as HE.
  destruct (wf_lookup_type _ _ _ HE HX) as (i & HA).
  destruct (Hvar _ _ _ HX EX) as (a & EA & HR).
  exists a. split; [exact EA|].
  pose proof (wt_var _ _ _ HE HX) as HX'.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hg Hf HA) as HC.
  eapply Hconv with (A := explicit (explicit A f) g).
  - exact (wf_type_sub _ _ _ _ _ Hfg HA).
  - now apply we_sym.
  - apply we_sym. exact (we_comp _ _ _ _ _ _ _ Hg Hf HX').
  - exact (Hweak _ _ _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HX') Hgd HR).
Qed.

Lemma wf_type_drop_under_extension G D x A B f M i j :
  new D x -> wf_exp D (typ i) A -> wf_exp D (typ j) B -> wf_sub G D f ->
  wf_exp G (explicit A f) M ->
  wf_exp_eq G (typ j) (explicit (explicit B weaken) (extend f x M)) (explicit B f).
Proof.
  intros Hx HA HB Hf HM.
  pose proof (ws_ext _ _ _ _ _ _ _ Hx Hf HA HM) as He.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ He))) as Hw.
  eapply we_trans.
  - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ He Hw HB).
  - eapply wf_type_eq_sub; [exact (ws_comp _ _ _ _ _ He Hw)| |now apply exp_eq_refl].
    exact (wse_drop _ _ _ _ _ _ _ Hx Hf HA HM).
Qed.

Lemma realizing_substitution_extend P G D f r x A a M m i j R :
  realization_respects_equations P ->
  realizing_substitution P G D f r ->
  new D x -> wf_exp D (typ i) A -> wf_exp G (explicit A f) M ->
  eval_exp A r a -> type_at j a a R -> R m m -> P G (explicit A f) a M m ->
  realizing_substitution P G ((x,A)::D) (extend f x M) ((x,m)::r).
Proof.
  intros Hconv (Hf & Hr & Hvar) Hx HA HM Ea HT Hm HP.
  pose proof (ws_ext _ _ _ _ _ _ _ Hx Hf HA HM) as He.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ He))) as Hw.
  split; [exact He|]. split; [eapply er_cons; eassumption|].
  intros y B n HY EY. inversion HY; subst.
  - simpl in EY. rewrite Nat.eqb_refl in EY. injection EY as ->.
    exists a. split; [eapply ee_sub; [apply es_wk|exact Ea]|].
    pose proof (wf_type_sub _ _ _ _ _ He (wf_type_sub _ _ _ _ _ Hw HA)) as HB.
    pose proof (wf_type_drop_under_extension _ _ _ _ _ _ _ _ _ Hx HA HA Hf HM) as HE.
    eapply Hconv; [exact HB|exact (we_sym _ _ _ _ HE)| |exact HP].
    eapply wf_exp_eq_conv; [apply we_sym; exact (we_here _ _ _ _ _ _ _ Hx Hf HA HM)|exact HB|
      exact (we_sym _ _ _ _ HE)].
  - match goal with HY' : ctx_lookup y ?C D, Hneq : y <> x |- _ =>
      rename HY' into Hlookup; apply Nat.eqb_neq in Hneq; simpl in EY; rewrite Hneq in EY
    end.
    destruct (Hvar _ _ _ Hlookup EY) as (b & Eb & HR).
    exists b. split; [eapply ee_sub; [apply es_wk|exact Eb]|].
    destruct (wf_lookup_type _ _ _ (proj2 (wf_sub_ctx _ _ _ Hf)) Hlookup) as (k & HC).
    pose proof (wf_type_sub _ _ _ _ _ He (wf_type_sub _ _ _ _ _ Hw HC)) as HB.
    pose proof (wf_type_drop_under_extension _ _ _ _ _ _ _ _ _ Hx HA HC Hf HM) as HE.
    eapply Hconv; [exact HB|exact (we_sym _ _ _ _ HE)| |exact HR].
    eapply wf_exp_eq_conv;
      [apply we_sym; exact (we_there _ _ _ _ _ _ _ _ _ Hx Hf HA HM Hlookup)|exact HB|
      exact (we_sym _ _ _ _ HE)].
Qed.

Lemma realizing_substitution_tail P G D f r x A m :
  realization_respects_equations P ->
  realizing_substitution P G ((x,A)::D) f ((x,m)::r) ->
  realizing_substitution P G D (compose weaken f) r.
Proof.
  intros Hconv (Hf & Hr & Hvar).
  pose proof (proj2 (wf_sub_ctx _ _ _ Hf)) as HDx.
  inversion HDx as [|? ? ? i Hx HD HA]; subst.
  pose proof (ws_weaken _ _ _ HDx) as Hw.
  pose proof (ws_comp _ _ _ _ _ Hf Hw) as Hwf.
  split; [exact Hwf|]. split; [now inversion Hr|].
  intros y B n HY EY.
  assert (Hneq : y <> x) by (apply not_eq_sym; eapply new_distinct_lookup; eassumption).
  assert (EY' : lookup_name y ((x,m)::r) = Some n).
  { simpl. apply Nat.eqb_neq in Hneq. now rewrite Hneq. }
  destruct (Hvar _ _ _ (lookup_there _ _ _ _ _ Hneq HY) EY') as (b & Ewb & HR).
  exists b. split; [inversion Ewb; subst; match goal with H : eval_sub weaken _ _ |- _ =>
      inversion H; subst; assumption end|].
  destruct (wf_lookup_type _ _ _ HD HY) as (j & HB).
  pose proof (wf_type_sub _ _ _ _ _ Hwf HB) as HT.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hf Hw HB) as HC.
  pose proof (wt_var _ _ _ HD HY) as HTy.
  eapply Hconv; [exact HT|exact (we_sym _ _ _ _ HC)| |exact HR].
  eapply we_trans; [|exact (we_sym _ _ _ _ (we_comp _ _ _ _ _ _ _ Hf Hw HTy))].
  eapply wf_exp_eq_conv; [|exact HT|exact (we_sym _ _ _ _ HC)].
  exact (we_sub _ _ _ _ _ _ _ (we_sym _ _ _ _ (we_wk _ _ _ _ _ Hx HDx HY)) (sub_eq_refl _ _ _ Hf)).
Qed.

Lemma context_weakening_head_eq G A x i :
  new G x -> wf_exp G (typ i) A ->
  context_weakening ((x,A)::G) G (compose identity weaken) /\
  wf_sub_eq ((x,A)::G) G (compose identity weaken) weaken.
Proof.
  intros Hx HA. pose proof (wf_exp_ctx _ _ _ HA) as HG.
  split.
  - exact (cw_cons _ _ _ _ _ _ (cw_id _ HG) Hx HA).
  - exact (wse_id_r _ _ _ (ws_weaken _ _ _ (wc_cons _ _ _ _ Hx HG HA))).
Qed.

Lemma realization_weaken_head P G A a M m x C i :
  realization_respects_equations P -> realization_respects_weakening P ->
  new G x -> wf_exp G (typ i) C -> wf_exp G A M -> P G A a M m ->
  P ((x,C)::G) (explicit A weaken) a (explicit M weaken) m.
Proof.
  intros Hconv Hweak Hx HC HM HR.
  destruct (context_weakening_head_eq _ _ _ _ Hx HC) as (Hw & E).
  destruct (wf_exp_type _ _ _ HM) as (j & HA).
  pose proof (context_weakening_sub _ _ _ Hw) as Hf.
  pose proof (ws_weaken _ _ _ (wc_cons _ _ _ i Hx (wf_exp_ctx _ _ _ HC) HC)) as Hg.
  pose proof (wf_type_sub _ _ _ _ _ Hg HA) as HT.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ Hf E (exp_eq_refl _ _ _ HA)) as HE.
  eapply Hconv; [exact HT|exact HE| |exact (Hweak _ _ _ _ _ _ _ HM Hw HR)].
  exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) E) HT HE).
Qed.

Lemma neutral_realizes_respects_equations n :
  realization_respects_equations (fun G A _ M _ => neutral_realizes G A M n).
Proof.
  intros G A B a M N m i HB HAB HMN HP.
  exact (neutral_realizes_eq_subject _ _ _ _ _
    (neutral_realizes_subtyp _ _ _ _ _ _ HP HB (wst_eq _ _ _ _ HB HAB)) HMN).
Qed.

Lemma neutral_realizes_weaken_head G A M n x C i :
  new G x -> wf_exp G (typ i) C -> wf_exp G A M -> neutral_realizes G A M n ->
  neutral_realizes ((x,C)::G) (explicit A weaken) (explicit M weaken) n.
Proof.
  exact (realization_weaken_head (fun G A _ M _ => neutral_realizes G A M n)
    G A d_nat M d_zero x C i (neutral_realizes_respects_equations n)
    (fun G D f A _ M _ => neutral_realizes_weaken G D A M n f)).
Qed.

Lemma neutral_realizes_head G A x i :
  new G x -> wf_exp G (typ i) A ->
  neutral_realizes ((x,A)::G) (explicit A weaken) (var x) (d_var (length (root_scope G))).
Proof.
  intros Hx HA D f Hweak.
  pose proof (wc_cons _ _ _ _ Hx (wf_exp_ctx _ _ _ HA) HA) as HG.
  pose proof (ws_weaken _ _ _ HG) as Hw.
  pose proof (wf_type_sub _ _ _ _ _ Hw HA) as HT.
  pose proof (lookup_here x A G) as HX.
  destruct (context_weakening_var _ _ _ _ _ _ Hweak HX HT) as (B & HB & HT' & HE & HM).
  exists (ne_var x). split.
  - assert (Hl : length (root_scope G) < length (root_scope ((x,A)::G))) by (simpl; lia).
    replace x with (nth (length (root_scope D) - length (root_scope G) - 1)
       (root_scope D) (fresh (root_scope D))).
    + apply re_var.
    + rewrite (weakening_preserves_level_name _ _ _ _ Hweak Hl).
      change (nth (S (length (root_scope G)) - length (root_scope G) - 1)
        (x::root_scope G) (fresh (x::root_scope G)) = x).
      replace (S (length (root_scope G)) - length (root_scope G) - 1) with 0 by lia.
      reflexivity.
  - simpl. eapply wf_exp_eq_conv; [exact HM| |exact (we_sym _ _ _ _ HE)].
    exact (wf_type_sub _ _ _ _ _ (context_weakening_sub _ _ _ Hweak) HT).
Qed.

Lemma neutral_realizes_eta_body G A x B M n a m i :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
  wf_exp G (pi A x B) M -> neutral_realizes G (pi A x B) M n ->
  value_realizes ((x,A)::G) (explicit A weaken) a (var x) m ->
  neutral_realizes ((x,A)::G) B (NamedSurface.app (explicit M weaken) (var x)) (d_app n (d_dom a m)).
Proof.
  intros Hx HA HB HM Hhead Harg.
  set (D := (x,A)::G).
  pose proof (wc_cons _ _ _ _ Hx (wf_exp_ctx _ _ _ HA) HA) as HD.
  pose proof (ws_weaken _ _ _ HD) as Hw.
  pose proof (fresh_new D) as Hy. set (y := fresh (root_scope D)) in Hy.
  pose proof (wf_type_sub _ _ _ _ _ Hw HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hw HA) HB) as HB'.
  pose proof (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hy Hx Hw HA HB) as HE.
  pose proof (wt_pi _ _ _ _ _ Hy HA' HB') as HP.
  pose proof (wt_var D x (explicit A weaken) HD (lookup_here _ _ _)) as Hvar.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hw HM) HP HE) as HM'.
  pose proof (neutral_realizes_weaken_head _ _ _ _ _ _ _ Hx HA HM Hhead) as Hweak.
  pose proof (neutral_realizes_subtyp _ _ _ _ _ _ Hweak HP (wst_eq _ _ _ _ HP HE)) as Hhead'.
  pose proof (neutral_realizes_application _ _ _ _ _ _ _ _ _ _ Hy HA' HB' HM' Hvar Hhead' Harg) as Hbody.
  eapply neutral_realizes_subtyp; [exact Hbody|exact HB|].
  apply wst_eq with (i := i); [exact HB|].
  eapply we_trans.
  - exact (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hy Hx Hw HA HB Hvar).
  - exact (we_sym _ _ _ _ (wf_type_eq_rename_head_same _ _ _ _ _ _ Hx HA HB)).
Qed.

Definition realizing_term P D A M :=
  forall G f r, realizing_substitution P G D f r ->
    exists a m, eval_exp A r a /\ eval_exp M r m /\ P G (explicit A f) a (explicit M f) m.

Definition realizing_substitution_map P D E f :=
  forall G g r, realizing_substitution P G D g r ->
    exists s, eval_sub f r s /\ realizing_substitution P G E (compose f g) s.

Lemma realizing_term_variable P D A x :
  ctx_lookup x A D -> realizing_term P D A (var x).
Proof.
  intros HX G f r (Hf & Hr & Hvar).
  destruct (valid_at_lookup _ _ _ HX _ _ Hr) as (a & a' & j & R & m & n & EA & EA' & HT & EM & EN & Hm).
  inversion EM; subst.
  match goal with EX : lookup_name x r = Some m |- _ =>
    destruct (Hvar _ _ _ HX EX) as (b & EB & HP)
  end.
  exists b, m. repeat split; eauto using ee_var.
Qed.

Lemma realizing_term_substitute P G D g A M :
  realization_respects_equations P -> wf_sub G D g -> wf_exp D A M ->
  realizing_substitution_map P G D g -> realizing_term P D A M ->
  realizing_term P G (explicit A g) (explicit M g).
Proof.
  intros Hconv Hg HM Hmap Hterm E f r Hr.
  destruct (Hmap _ _ _ Hr) as (s & Ef & Hs).
  destruct (Hterm _ _ _ Hs) as (a & m & EA & EM & HP).
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  pose proof (proj1 Hr) as Hf.
  exists a, m. split; [eapply ee_sub; eassumption|].
  split; [eapply ee_sub; eassumption|].
  eapply Hconv; [|exact (wf_type_comp _ _ _ _ _ _ _ Hf Hg HA)| |exact HP].
  - exact (wf_type_sub _ _ _ _ _ Hf (wf_type_sub _ _ _ _ _ Hg HA)).
  - eapply wf_exp_eq_conv; [exact (we_comp _ _ _ _ _ _ _ Hf Hg HM)| |].
    + exact (wf_type_sub _ _ _ _ _ Hf (wf_type_sub _ _ _ _ _ Hg HA)).
    + exact (wf_type_comp _ _ _ _ _ _ _ Hf Hg HA).
Qed.

Lemma realizing_substitution_map_id P D :
  realization_respects_equations P -> realizing_substitution_map P D D identity.
Proof.
  intros Hconv G f r HR.
  pose proof (proj1 HR) as Hf.
  exists r. split; [apply es_id|].
  eapply realizing_substitution_change; [exact Hconv|exact HR| |].
  - exact (ws_comp _ _ _ _ _ Hf (ws_id _ (proj2 (wf_sub_ctx _ _ _ Hf)))).
  - exact (wse_sym _ _ _ _ (wse_id_r _ _ _ Hf)).
Qed.

Lemma realizing_substitution_map_weaken P D A x :
  realization_respects_equations P ->
  realizing_substitution_map P ((x,A)::D) D weaken.
Proof.
  intros Hconv G f r HR. pose proof (proj1 (proj2 HR)) as Hr.
  inversion Hr; subst. eexists; split; [apply es_wk|].
  eapply realizing_substitution_tail; eassumption.
Qed.

Lemma realizing_substitution_map_compose P D E F g h :
  realization_respects_equations P -> wf_sub D E g -> wf_sub E F h ->
  realizing_substitution_map P D E g -> realizing_substitution_map P E F h ->
  realizing_substitution_map P D F (compose h g).
Proof.
  intros Hconv Hg Hh Hmapg Hmaph G f r HR.
  destruct (Hmapg _ _ _ HR) as (s & Eg & Hs).
  destruct (Hmaph _ _ _ Hs) as (t & Eh & Ht).
  pose proof (proj1 HR) as Hf.
  exists t. split; [eapply es_comp; eassumption|].
  eapply realizing_substitution_change; [exact Hconv|exact Ht| |].
  - exact (ws_comp _ _ _ _ _ Hf (ws_comp _ _ _ _ _ Hg Hh)).
  - exact (wse_sym _ _ _ _ (wse_assoc _ _ _ _ _ _ _ Hh Hg Hf)).
Qed.

Lemma realizing_substitution_map_extend P D E g x A M i :
  realization_respects_equations P ->
  new E x -> wf_sub D E g -> wf_exp E (typ i) A -> wf_exp D (explicit A g) M ->
  realizing_substitution_map P D E g -> realizing_term P D (explicit A g) M ->
  realizing_substitution_map P D ((x,A)::E) (extend g x M).
Proof.
  intros Hconv Hx Hg HA HM Hmap Hterm G f r HR.
  destruct (Hmap _ _ _ HR) as (s & Eg & Hs).
  destruct (Hterm _ _ _ HR) as (a & m & EA & EM & HP).
  pose proof (proj1 HR) as Hf.
  pose proof (proj1 (proj2 HR)) as Hrr.
  pose proof (proj1 Hs) as Hgf.
  pose proof (wf_type_sub _ _ _ _ _ Hgf HA) as HT.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hf Hg HA) as HC.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HM) HT (we_sym _ _ _ _ HC)) as HM'.
  assert (EA' : eval_exp A s a).
  { inversion EA; subst; repeat match goal with
    | E1 : eval_sub g r ?v, E2 : eval_sub g r ?w |- _ =>
        tryif constr_eq v w then fail else subst_eval E1 E2 eval_sub_unique
    end; assumption. }
  destruct (well_typed_terms_are_valid _ _ _ HM _ _ Hrr) as
    (b & b' & j & R & v & v' & Eb & Eb' & HTb & Em & Em' & Hm).
  assert (b = a) by eauto using eval_exp_unique. subst b.
  assert (b' = a) by eauto using eval_exp_unique. subst b'.
  assert (m = v) by eauto using eval_exp_unique. subst v.
  assert (m = v') by eauto using eval_exp_unique. subst v'.
  assert (HP' : P G (explicit A (compose g f)) a (explicit M f) m).
  { eapply Hconv; [exact HT|exact (we_sym _ _ _ _ HC)|now apply exp_eq_refl|exact HP]. }
  pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ Hconv Hs Hx HA HM' EA' HTb Hm HP') as Hext.
  exists ((x,m)::s). split; [eauto using es_ext|].
  eapply realizing_substitution_change; [exact Hconv|exact Hext| |].
  - exact (ws_comp _ _ _ _ _ Hf (ws_ext _ _ _ _ _ _ _ Hx Hg HA HM)).
  - exact (wse_sym _ _ _ _ (wse_ext_comp _ _ _ _ _ _ _ _ _ Hx Hg HA HM Hf)).
Qed.

Lemma realizing_beta_application P G D f r A x B M N a n i j R :
  realization_respects_equations P -> realizing_substitution P G D f r ->
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp ((x,A)::D) B M -> wf_exp G (explicit A f) N ->
  eval_exp A r a -> type_at j a a R -> R n n -> P G (explicit A f) a N n ->
  realizing_term P ((x,A)::D) B M ->
  exists b v, eval_exp B ((x,n)::r) b /\ eval_app (d_fn r x M) n v /\
    P G (explicit B (extend f x N)) b (NamedSurface.app (explicit (fn A x M) f) N) v.
Proof.
  intros Hconv Hf Hx HA HB HM HN EA HT Hn HP Hbody.
  pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ Hconv Hf Hx HA HN EA HT Hn HP) as Hext.
  destruct (Hbody _ _ _ Hext) as (b & v & EB & EM & HQ).
  exists b,v. split; [exact EB|]. split; [now apply ea_fn|].
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hext) HB) as HW.
  eapply Hconv; [exact HW|now apply exp_eq_refl| |exact HQ].
  apply we_sym. exact (wf_exp_eq_beta_under_sub _ _ _ _ _ _ _ _ _ Hx (proj1 Hf) HA HB HM HN).
Qed.

Lemma realizing_substitution_weaken_head P G D f r x A i :
  realization_respects_equations P -> realization_respects_weakening P ->
  realizing_substitution P G D f r -> new G x -> wf_exp G (typ i) A ->
  realizing_substitution P ((x,A)::G) D (compose f weaken) r.
Proof.
  intros Hconv Hstable HR Hx HA.
  destruct (context_weakening_head_eq _ _ _ _ Hx HA) as (HW & EW).
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ Hconv Hstable HR HW) as HR'.
  pose proof (ws_weaken _ _ _ (wc_cons _ _ _ _ Hx (wf_exp_ctx _ _ _ HA) HA)) as Hw.
  eapply realizing_substitution_change; [exact Hconv|exact HR'| |].
  - exact (ws_comp _ _ _ _ _ Hw (proj1 HR)).
  - exact (wse_comp _ _ _ _ _ _ _ EW (sub_eq_refl _ _ _ (proj1 HR))).
Qed.

Lemma realizing_substitution_rename_lift P G D f r A x z i j a n R :
  realization_respects_equations P -> realization_respects_weakening P ->
  realizing_substitution P G D f r -> new D x -> new G z -> wf_exp D (typ i) A ->
  eval_exp A r a -> type_at j a a R -> R n n ->
  P ((z,explicit A f)::G) (explicit (explicit A f) weaken) a (var z) n ->
  realizing_substitution P ((z,explicit A f)::G) ((x,A)::D) (rename_lift f x z) ((x,n)::r).
Proof.
  intros Hconv Hstable HR Hx Hz HA Ea HT Hn HRz.
  pose proof (proj1 HR) as Hf.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HA') HA') as HGz.
  pose proof (ws_weaken _ _ _ HGz) as Hw.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hw Hf HA) as HE.
  pose proof (ws_comp _ _ _ _ _ Hw Hf) as Hfw.
  pose proof (wf_type_sub _ _ _ _ _ Hfw HA) as HAr.
  pose proof (wt_var _ _ _ HGz (lookup_here z (explicit A f) G)) as Hvar.
  pose proof (wf_exp_conv _ _ _ _ _ Hvar HAr (we_sym _ _ _ _ HE)) as Hvar'.
  unfold rename_lift. eapply realizing_substitution_extend;
    [exact Hconv| |exact Hx|exact HA|exact Hvar'|exact Ea|exact HT|exact Hn|].
  - exact (realizing_substitution_weaken_head _ _ _ _ _ _ _ _ Hconv Hstable HR Hz HA').
  - eapply Hconv; [exact HAr|exact (we_sym _ _ _ _ HE)|exact (exp_eq_refl _ _ _ Hvar')|exact HRz].
Qed.

Lemma semantic_type_of_eval G A i r a :
  wf_exp G (typ i) A -> environments_related G r r -> eval_exp A r a ->
  exists R, type_at i a a R.
Proof.
  intros HA Hr Ea.
  destruct (valid_type_evaluations _ _ _ _ _ _ (well_typed_terms_are_valid _ _ _ HA) Hr) as
    (b & c & R & Eb & Ec & HT).
  assert (b = a) by eauto using eval_exp_unique. subst b.
  assert (c = a) by eauto using eval_exp_unique. subst c.
  eauto.
Qed.

Lemma realizing_type_universe D i : realizing_term value_realizes D (typ (S i)) (typ i).
Proof.
  intros G f r Hf.
  pose proof (type_realizes_value _ _ _ _ (type_realizes_universe G i)) as HR.
  pose proof (proj1 Hf) as HF.
  pose proof (proj1 (wf_sub_ctx _ _ _ HF)) as HG.
  pose proof (proj2 (wf_sub_ctx _ _ _ HF)) as HD.
  pose proof (wf_type_sub _ _ _ _ _ HF (wt_univ _ (S i) HD)) as HT.
  exists (d_univ (S i)), (d_univ i). split; [constructor|]. split; [constructor|].
  eapply value_realizes_respects_equations; [exact HT|exact (we_sym _ _ _ _ (we_typ_sub _ _ _ _ HF))| |exact HR].
  eapply wf_exp_eq_conv; [exact (we_sym _ _ _ _ (we_typ_sub _ _ _ _ HF))|exact HT|].
  exact (we_sym _ _ _ _ (we_typ_sub _ _ _ _ HF)).
Qed.

Lemma realizing_type_nat D : realizing_term value_realizes D (typ 0) nat_type.
Proof.
  intros G f r Hf.
  pose proof (type_realizes_value _ _ _ _ (type_realizes_nat G)) as HR.
  pose proof (proj1 Hf) as HF.
  pose proof (proj2 (wf_sub_ctx _ _ _ HF)) as HD.
  pose proof (wf_type_sub _ _ _ _ _ HF (wt_univ _ 0 HD)) as HT.
  exists (d_univ 0), d_nat. split; [constructor|]. split; [constructor|].
  eapply value_realizes_respects_equations; [exact HT|exact (we_sym _ _ _ _ (we_typ_sub _ _ _ _ HF))| |exact HR].
  exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sym _ _ _ _ (we_nat_sub _ _ _ HF)) HT
    (we_sym _ _ _ _ (we_typ_sub _ _ _ _ HF))).
Qed.

Lemma rename_lift_term_rename G D f A B M x y z i :
  new D x -> new G y -> new G z -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp ((x,A)::D) B M -> wf_exp_eq ((y,explicit A f)::G) (explicit B (rename_lift f x y))
    (explicit (explicit M (rename_lift f x z)) (rename_head z y)) (explicit M (rename_lift f x y)).
Proof.
  intros Hx Hy Hz Hf HA HM.
  destruct (wf_exp_type _ _ _ HM) as (j & HB).
  pose proof (wf_sub_rename_head G (explicit A f) z y i Hz Hy (wf_type_sub _ _ _ _ _ Hf HA)) as HR.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HzL.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hy Hx Hf HA) as HyL.
  pose proof (rename_lift_rename_head _ _ _ _ _ _ _ _ Hx Hy Hz Hf HA) as HE.
  pose proof (wf_type_sub _ _ _ _ _ HyL HB) as HT.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HR HzL) HE (exp_eq_refl _ _ _ HB)) as HE'.
  eapply wf_exp_eq_conv; [|exact HT|exact HE'].
  eapply we_trans; [exact (we_sym _ _ _ _ (we_comp _ _ _ _ _ _ _ HR HzL HM))|].
  exact (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) HE).
Qed.

Lemma wf_exp_eq_fn_sub_fresh G D f A x y B M i :
  new G y -> new D x -> wf_sub G D f ->
  wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A)::D) B M ->
  wf_exp_eq G (explicit (pi A x B) f)
    (explicit (fn A x M) f) (fn (explicit A f) y (explicit M (rename_lift f x y))).
Proof.
  intros Hy Hx Hf HA HB HM.
  destruct (fresh_for_contexts G D) as (z & Hz & Hz').
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HzL.
  pose proof (wf_type_sub _ _ _ _ _ Hf (wt_pi _ _ _ _ _ Hx HA HB)) as HT.
  eapply we_trans; [exact (wf_exp_eq_fn_sub_renamed _ _ _ _ _ _ _ _ _ Hz Hx Hz' Hf HA HB HM)|].
  eapply we_trans.
  - eapply wf_exp_eq_conv; [|exact HT|].
    + exact (wf_exp_eq_fn_rename G _ z y _ _ i Hz HA' (wt_sub _ _ _ _ _ HzL HM)).
    + exact (we_sym _ _ _ _ (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hf HA HB)).
  - eapply wf_exp_eq_conv; [|exact HT|].
    + apply we_fn with (i := i); [exact Hy|exact HA'|now apply exp_eq_refl|].
      exact (rename_lift_term_rename _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hf HA HM).
    + exact (we_sym _ _ _ _ (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hy Hx Hf HA HB)).
Qed.

Definition applies_realizers P G A x B f a r F m :=
  forall N n, wf_exp G (explicit A f) N ->
    (exists i R, type_at i a a R /\ R n n) -> P G (explicit A f) a N n ->
    exists b v, eval_exp B ((x,n)::r) b /\ eval_app m n v /\
      P G (explicit B (extend f x N)) b (NamedSurface.app F N) v.

Lemma realizing_term_application P D A x B F N i :
  realization_respects_equations P ->
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp D (pi A x B) F -> wf_exp D A N -> realizing_term P D A N ->
  (forall G f r a m, realizing_substitution P G D f r -> eval_exp A r a ->
    eval_exp F r m -> applies_realizers P G A x B f a r (explicit F f) m) ->
  realizing_term P D (inst B x N) (NamedSurface.app F N).
Proof.
  intros Hconv Hx HA HB HF HN HRN Happ G f r Hf.
  pose proof (proj1 Hf) as HFsub.
  pose proof (proj1 (proj2 Hf)) as Hrr.
  destruct (HRN _ _ _ Hf) as (a & n & Ea & EN & HRn).
  destruct (well_typed_terms_are_valid _ _ _ HN _ _ Hrr) as
    (a1 & a2 & j & R & n1 & n2 & Ea1 & Ea2 & HT & EN1 & EN2 & Hnn).
  assert (a1 = a) by eauto using eval_exp_unique. subst a1.
  assert (a2 = a) by eauto using eval_exp_unique. subst a2.
  assert (n1 = n) by eauto using eval_exp_unique. subst n1.
  assert (n2 = n) by eauto using eval_exp_unique. subst n2.
  destruct (well_typed_terms_are_valid _ _ _ HF _ _ Hrr) as
    (c & c' & k & S & m & m' & Ec & Ec' & HTc & EF & EF' & Hmm).
  assert (HRpure : exists j R, type_at j a a R /\ R n n) by eauto.
  destruct (Happ _ _ _ _ _ Hf Ea EF _ _ (wt_sub _ _ _ _ _ HFsub HN) HRpure HRn) as
    (b & v & Eb & Ev & Hv).
  exists b,v. split; [exact (eval_inst _ _ _ _ _ _ EN Eb)|].
  split; [exact (ee_app _ _ _ _ _ _ EF EN Ev)|].
  pose proof (wf_type_sub _ _ _ _ _ HFsub (wf_type_inst _ _ _ _ _ _ _ Hx HA HB HN)) as HT'.
  pose proof (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HFsub HA HB HN) as HE.
  eapply Hconv; [exact HT'|exact (we_sym _ _ _ _ HE)| |exact Hv].
  eapply wf_exp_eq_conv; [|exact HT'|exact (we_sym _ _ _ _ HE)].
  exact (we_sym _ _ _ _ (we_app_sub _ _ _ _ _ _ _ _ _ Hx HFsub HA HB HF HN)).
Qed.

Lemma realizing_term_zero D : realizing_term value_realizes D nat_type zero.
Proof.
  intros G f r Hf. pose proof (proj1 Hf) as HF.
  pose proof (wf_type_sub _ _ _ _ _ HF (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF)))) as HT.
  exists d_nat, d_zero. split; [constructor|]. split; [constructor|].
  eapply value_realizes_respects_equations; [exact HT|exact (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))| |].
  - exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sym _ _ _ _ (we_zero_sub _ _ _ HF)) HT
      (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))).
  - apply value_realizes_zero.
Qed.

Lemma alpha_explicit_same_sub A B f :
  alpha [] A B -> alpha [] (explicit A f) (explicit B f).
Proof.
  intros E. simpl. split; [apply sub_alpha_refl|].
  change (alpha (paired_subject (matching_names []) f f) A B).
  rewrite paired_subject_diagonal.
  exact (proj1 alpha_matching_names _ _ [] _ E).
Qed.

Definition realizing_subtype P D A B :=
  forall G f r a b M m, realizing_substitution P G D f r ->
    eval_exp A r a -> eval_exp B r b -> wf_exp G (explicit A f) M ->
    (exists i R, type_at i a a R /\ R m m) -> P G (explicit A f) a M m ->
    P G (explicit B f) b M m.

Lemma well_typed_subtypes_are_valid G A B :
  wf_subtyp G A B -> subtype_valid G A B.
Proof.
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 syntax_validity))))) G A B).
Qed.

Lemma realizing_subtype_universe D i j :
  wf_ctx D -> i < j -> realizing_subtype value_realizes D (typ i) (typ j).
Proof.
  intros HD Hij G f r a b M m Hf Ea Eb HM _ H.
  inversion Ea; inversion Eb; subst.
  pose proof (proj1 Hf) as HF.
  pose proof (wf_type_sub _ _ _ _ _ HF (wt_univ _ j HD)) as HB.
  pose proof (wf_subtyp_under_sub _ _ _ (wst_univ _ _ _ HD Hij) _ _ HF) as Hsub.
  pose proof (value_realizes_subtyp _ _ _ _ _ _ _ H HB Hsub) as HR.
  intros E g Hw. destruct (HR _ _ Hw) as (W & RW & EW).
  exists W. split; [inversion RW; now apply rn_type|exact EW].
Qed.

Lemma realizing_subtype_trans P D A B C :
  wf_subtyp D A B -> (exists i, wf_exp D (typ i) B) ->
  realizing_subtype P D A B -> realizing_subtype P D B C ->
  realizing_subtype P D A C.
Proof.
  intros Hsub (i & HB) HAB HBC G f r a c M m Hf Ea Ec HM (j & R & HT & Hmm) H.
  pose proof (proj1 Hf) as HF.
  destruct (well_typed_subtypes_are_valid _ _ _ Hsub) as (k & l & HV).
  destruct (HV _ _ (proj1 (proj2 Hf))) as (a' & a'' & b & b' & S & T & Ea' & Ea'' & Eb & Eb' & HS & HTb & Hinc).
  assert (a' = a) by eauto using eval_exp_unique. subst a'.
  assert (b' = b) by eauto using eval_exp_unique. subst b'.
  pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HS _ _) Hmm) as HSmm.
  assert (HRa : exists j R, type_at j a a R /\ R m m) by eauto.
  assert (HRb : exists j R, type_at j b b R /\ R m m) by eauto.
  apply (HBC _ _ _ _ _ _ _ Hf Eb Ec).
  - exact (wt_subtyp _ _ _ _ _ HM (wf_type_sub _ _ _ _ _ HF HB) (wf_subtyp_under_sub _ _ _ Hsub _ _ HF)).
  - exact HRb.
  - exact (HAB _ _ _ _ _ _ _ Hf Ea Eb HM HRa H).
Qed.

Lemma realizing_term_subtype P D A B M :
  wf_exp D A M -> wf_subtyp D A B -> realizing_subtype P D A B ->
  realizing_term P D A M -> realizing_term P D B M.
Proof.
  intros HM Hsub Hconvert HR G f r Hf.
  pose proof (proj1 (proj2 Hf)) as Hrr.
  destruct (HR _ _ _ Hf) as (a & m & Ea & EM & H).
  destruct (well_typed_terms_are_valid _ _ _ HM _ _ Hrr) as
    (a' & a'' & j & R & m' & m'' & Ea' & Ea'' & HT & EM' & EM'' & Hmm).
  assert (a' = a) by eauto using eval_exp_unique. subst a'.
  assert (a'' = a) by eauto using eval_exp_unique. subst a''.
  assert (m' = m) by eauto using eval_exp_unique. subst m'.
  assert (m'' = m) by eauto using eval_exp_unique. subst m''.
  destruct (well_typed_subtypes_are_valid _ _ _ Hsub) as (i & k & HV).
  destruct (HV _ _ Hrr) as (c & c' & b & b' & S & T & Ec & Ec' & Eb & Eb' & HS & HTb & Hinc).
  exists b,m. split; [exact Eb|]. split; [exact EM|].
  eapply Hconvert; [exact Hf|exact Ea|exact Eb|exact (wt_sub _ _ _ _ _ (proj1 Hf) HM)| |exact H].
  exists j,R. auto.
Qed.

Definition projects_realizers (P : realization_relation) G A x B f a r F m :=
  exists u b v, eval_fst m u /\ eval_exp B ((x,u)::r) b /\ eval_snd m v /\
    P G (explicit A f) a (fst_tm F) u /\
    P G (explicit B (extend f x (fst_tm F))) b (snd_tm F) v.

Lemma realizing_term_projections P D A x B F i :
  realization_respects_equations P ->
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp D (sigma A x B) F ->
  (forall G f r a m, realizing_substitution P G D f r -> eval_exp A r a ->
    eval_exp F r m -> projects_realizers P G A x B f a r (explicit F f) m) ->
  realizing_term P D A (fst_tm F) /\
  realizing_term P D (inst B x (fst_tm F)) (snd_tm F).
Proof.
  intros Hconv Hx HA HB HF Hproj.
  split; intros G f r Hf;
    pose proof (proj1 Hf) as HFsub;
    pose proof (proj1 (proj2 Hf)) as Hrr;
    destruct (valid_type_evaluations _ _ _ _ _ _ (well_typed_terms_are_valid _ _ _ HA) Hrr)
      as (a & a' & R & Ea & Ea' & HTa);
    destruct (well_typed_terms_are_valid _ _ _ HF _ _ Hrr) as
      (c & c' & j & S & m & m' & Ec & Ec' & HT & EF & EF' & Hmm);
    destruct (Hproj _ _ _ _ _ Hf Ea EF) as (u & b & v & Eu & Eb & Ev & Hu & Hv).
  - exists a,u. split; [exact Ea|]. split; [exact (ee_fst _ _ _ _ EF Eu)|].
    pose proof (wf_type_sub _ _ _ _ _ HFsub HA) as HT'.
    eapply Hconv; [exact HT'|exact (exp_eq_refl _ _ _ HT')| |exact Hu].
    exact (we_sym _ _ _ _ (we_fst_sub _ _ _ _ _ _ _ _ Hx HFsub HA HB HF)).
  - exists b,v. split; [exact (eval_inst _ _ _ _ _ _ (ee_fst _ _ _ _ EF Eu) Eb)|].
    split; [exact (ee_snd _ _ _ _ EF Ev)|].
    pose proof (wt_fst _ _ _ _ _ _ Hx HA HB HF) as HU.
    pose proof (wt_sub _ _ _ _ _ HFsub HU) as HU'.
    pose proof (wf_type_sub _ _ _ _ _ HFsub (wf_type_inst _ _ _ _ _ _ _ Hx HA HB HU)) as HT'.
    pose proof (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HFsub HA HB HU) as HE.
    assert (HI : wf_exp_eq G (typ i) (explicit (inst B x (fst_tm F)) f)
      (explicit B (extend f x (fst_tm (explicit F f))))).
    { eapply we_trans; [exact HE|].
      eapply wf_type_eq_sub; [exact (ws_ext _ _ _ _ _ _ _ Hx HFsub HA HU')| |exact (exp_eq_refl _ _ _ HB)].
      exact (wse_ext _ _ _ _ _ _ _ _ _ Hx (sub_eq_refl _ _ _ HFsub) HA
        (we_fst_sub _ _ _ _ _ _ _ _ Hx HFsub HA HB HF)). }
    eapply Hconv; [exact HT'|exact (we_sym _ _ _ _ HI)| |exact Hv].
    exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sym _ _ _ _ (we_snd_sub _ _ _ _ _ _ _ _ Hx HFsub HA HB HF))
      HT' (we_sym _ _ _ _ HI)).
Qed.

(* Each candidate classifies both types and terms. The classification of a
   dependent type provides its fibre at every realizing argument. *)
Record quotation_candidate := {
  candidate_type : context -> exp -> Prop;
  candidate_term : context -> exp -> exp -> domain -> Prop
}.

Definition candidates_equivalent C C' :=
  (forall G A, candidate_type C G A <-> candidate_type C' G A) /\
  (forall G A M m, candidate_term C G A M m <-> candidate_term C' G A M m).

Definition readable_type G A a :=
  exists i, wf_exp G (typ i) A /\ type_realizes G A a i.

Definition inhabits_semantic_type a m :=
  exists i R, type_at i a a R /\ R m m.

Definition quotation_candidate_at (a : domain)
    (T : context -> exp -> Prop) (E : context -> exp -> exp -> domain -> Prop) :=
  {| candidate_type := fun G A => readable_type G A a /\ T G A;
     candidate_term := fun G A M m =>
       readable_type G A a /\ T G A /\
       wf_exp G A M /\ value_realizes G A a M m /\
       inhabits_semantic_type a m /\ E G A M m |}.

Definition neutral_candidate a :=
  quotation_candidate_at a (fun _ _ => True) (fun _ _ _ _ => True).

Definition nat_candidate :=
  quotation_candidate_at d_nat (fun _ _ => True)
    (fun G _ M m => natural_realizes G M m).

Definition universe_candidate (lower : domain -> quotation_candidate -> Prop) j :=
  quotation_candidate_at (d_univ j) (fun _ _ => True)
    (fun G _ M m => exists C, lower m C /\ candidate_type C G M).

Definition dependent_type_view
    (make : exp -> name -> exp -> exp) (C : quotation_candidate)
    (S : domain -> quotation_candidate) G T :=
  exists A x B i, new G x /\
    wf_exp G (typ i) A /\ wf_exp ((x,A)::G) (typ i) B /\
    wf_exp_eq G (typ i) T (make A x B) /\ candidate_type C G A /\
    forall D f N n, context_weakening D G f ->
      wf_exp D (explicit A f) N ->
      candidate_term C D (explicit A f) N n ->
      candidate_type (S n) D (explicit B (extend f x N)).

Definition function_actions C S G A y D M m :=
  forall H f N n, context_weakening H G f ->
    wf_exp H (explicit A f) N -> candidate_term C H (explicit A f) N n ->
    exists v, eval_app m n v /\
      candidate_term (S n) H (explicit D (extend f y N)) (NamedSurface.app (explicit M f) N) v.

Definition function_term_view C S G T M m :=
  exists A y D i, new G y /\
    wf_exp G (typ i) A /\ wf_exp ((y,A)::G) (typ i) D /\
    wf_exp_eq G (typ i) T (pi A y D) /\ candidate_type C G A /\
    function_actions C S G A y D M m.

Definition function_candidate a r x B C S :=
  quotation_candidate_at (d_pi a r x B) (dependent_type_view pi C S) (function_term_view C S).

Definition pair_actions C S G A y D M m :=
  forall H f, context_weakening H G f ->
    exists u v, eval_fst m u /\ eval_snd m v /\
      candidate_term C H (explicit A f) (fst_tm (explicit M f)) u /\
      candidate_term (S u) H (explicit D (extend f y (fst_tm (explicit M f)))) (snd_tm (explicit M f)) v.

Definition pair_term_view C S G T M m :=
  exists A y D i, new G y /\
    wf_exp G (typ i) A /\ wf_exp ((y,A)::G) (typ i) D /\
    wf_exp_eq G (typ i) T (sigma A y D) /\ candidate_type C G A /\
    pair_actions C S G A y D M m.

Definition pair_candidate a r x B C S :=
  quotation_candidate_at (d_sigma a r x B) (dependent_type_view sigma C S) (pair_term_view C S).

Definition identity_type_view C u v G T :=
  exists A U V i, wf_exp G (typ i) A /\ wf_exp G A U /\ wf_exp G A V /\
    wf_exp_eq G (typ i) T (eq_ty A U V) /\
    candidate_type C G A /\ candidate_term C G A U u /\ candidate_term C G A V v.

Definition identity_term_view C G T M m :=
      (exists b n, m = d_neut b n /\ neutral_realizes G T M n) \/
      (exists A N n i, wf_exp G (typ i) A /\ wf_exp G A N /\
        candidate_term C G A N n /\ m = d_refl n /\ wf_exp_eq G T M (refl_tm A N)).

Definition identity_candidate a u v C :=
  quotation_candidate_at (d_eq a u v) (identity_type_view C u v) (identity_term_view C).

(* Close a candidate under typed changes of representative and under
   context extension. A local candidate can then use the representative
   appropriate for its constructor. *)
Definition stable_type (a : domain) (C : quotation_candidate) G A :=
  readable_type G A a /\
  forall D f B i, context_weakening D G f ->
    wf_exp D (typ i) B -> wf_exp_eq D (typ i) (explicit A f) B ->
    candidate_type C D B.

Definition stable_term (a : domain) (C : quotation_candidate) G A M m :=
  stable_type a C G A /\ value_realizes G A a M m /\ inhabits_semantic_type a m /\
  forall D f B N i, context_weakening D G f ->
    wf_exp D (typ i) B -> wf_exp_eq D (typ i) (explicit A f) B ->
    wf_exp D B N -> wf_exp_eq D B (explicit M f) N ->
    candidate_term C D B N m.

Definition stable_candidate a C : quotation_candidate :=
  {| candidate_type := stable_type a C; candidate_term := stable_term a C |}.

Lemma stable_candidates_equivalent a C C' :
  candidates_equivalent C C' -> candidates_equivalent (stable_candidate a C) (stable_candidate a C').
Proof.
  intros [HT HM]. cbv [stable_candidate candidate_type candidate_term stable_type stable_term].
  split.
  - intros G A. split; intros [HR HC]; split; try exact HR;
      intros D f B i Hw HB HE.
    + exact (proj1 (HT D B) (HC D f B i Hw HB HE)).
    + exact (proj2 (HT D B) (HC D f B i Hw HB HE)).
  - intros G A M m. split; intros ((HR & HC) & HV & HP & HE);
      repeat split; try assumption.
    + intros D f B i Hw HB EQ. exact (proj1 (HT D B) (HC D f B i Hw HB EQ)).
    + intros D f B N i Hw HB EQ HN EN. exact (proj1 (HM D B N m) (HE D f B N i Hw HB EQ HN EN)).
    + intros D f B i Hw HB EQ. exact (proj2 (HT D B) (HC D f B i Hw HB EQ)).
    + intros D f B N i Hw HB EQ HN EN. exact (proj2 (HM D B N m) (HE D f B N i Hw HB EQ HN EN)).
Qed.

Lemma stable_candidate_type_here a C G A :
  candidate_type (stable_candidate a C) G A -> candidate_type C G A.
Proof.
  intros ((i & HA & HR) & HC).
  exact (HC _ _ _ _ (cw_id _ (wf_exp_ctx _ _ _ HA)) HA (we_id _ _ _ HA)).
Qed.

Lemma stable_candidate_term_here a C G A M m :
  wf_exp G A M -> candidate_term (stable_candidate a C) G A M m -> candidate_term C G A M m.
Proof.
  intros HM (((i & HA & HR) & HC) & HV & HP & HE).
  exact (HE _ _ _ _ _ (cw_id _ (wf_exp_ctx _ _ _ HA)) HA (we_id _ _ _ HA) HM (we_id _ _ _ HM)).
Qed.

Lemma readable_type_convert G A B a j :
  readable_type G A a -> wf_exp G (typ j) B -> wf_exp_eq G (typ j) A B ->
  readable_type G B a.
Proof.
  intros (i & HA & HR) HB HE. set (k := Nat.max i j).
  exists k. split; [exact (wf_type_cumul _ _ _ _ HB (Nat.le_max_r _ _))|].
  intros D f Hw. pose proof (context_weakening_sub _ _ _ Hw) as Hf.
  destruct (HR _ _ Hw) as (W & RW & EW). exists W. split; [exact RW|].
  eapply we_trans.
  - apply we_sym. apply wf_type_eq_cumul with (i := j); [|exact (Nat.le_max_r _ _)].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) HE).
  - exact (wf_type_eq_cumul _ _ _ _ _ EW (Nat.le_max_l _ _)).
Qed.

Lemma stable_type_convert a C G A B j :
  stable_type a C G A -> wf_exp G (typ j) B -> wf_exp_eq G (typ j) A B ->
  stable_type a C G B.
Proof.
  intros [HR HC] HB HE. split; [exact (readable_type_convert _ _ _ _ _ HR HB HE)|].
  intros D f T i Hw HT HT'.
  pose proof (context_weakening_sub _ _ _ Hw) as Hf. set (k := Nat.max i j).
  apply (HC D f T k Hw (wf_type_cumul _ _ _ _ HT (Nat.le_max_l _ _))).
  eapply we_trans.
  - apply wf_type_eq_cumul with (i := j); [|exact (Nat.le_max_r _ _)].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) HE).
  - exact (wf_type_eq_cumul _ _ _ _ _ HT' (Nat.le_max_l _ _)).
Qed.

Lemma stable_term_convert a C G A B M N m j :
  stable_term a C G A M m -> wf_exp G (typ j) B -> wf_exp_eq G (typ j) A B ->
  wf_exp_eq G B M N -> stable_term a C G B N m.
Proof.
  intros [HC [HR [HP HQ]]] HB HE HM.
  split; [exact (stable_type_convert _ _ _ _ _ _ HC HB HE)|].
  split; [exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HB HE HM HR)|].
  split; [exact HP|].
  intros D f T P i Hw HT HT' HP' EQ.
    pose proof (context_weakening_sub _ _ _ Hw) as Hf. set (k := Nat.max i j).
    apply (HQ D f T P k Hw (wf_type_cumul _ _ _ _ HT (Nat.le_max_l _ _))); [|exact HP'|].
    + eapply we_trans.
      * apply wf_type_eq_cumul with (i := j); [|exact (Nat.le_max_r _ _)].
        exact (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) HE).
      * exact (wf_type_eq_cumul _ _ _ _ _ HT' (Nat.le_max_l _ _)).
    + eapply we_trans; [|exact EQ].
      exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sub _ _ _ _ _ _ _ HM (sub_eq_refl _ _ _ Hf)) HT HT').
Qed.

Lemma weakening_type_comparison G D E f g h A i :
  context_weakening D G f -> context_weakening E D g -> context_weakening E G h ->
  wf_sub_eq E G (compose f g) h -> wf_exp G (typ i) A ->
  wf_exp_eq E (typ i) (explicit A h) (explicit (explicit A f) g).
Proof.
  intros Hf Hg Hh HE HA.
  pose proof (context_weakening_sub _ _ _ Hf) as HF.
  pose proof (context_weakening_sub _ _ _ Hg) as HG.
  eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ HG HF HA)].
  apply we_sym.
  exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HG HF) HE (exp_eq_refl _ _ _ HA)).
Qed.

Lemma readable_type_weaken a G D f A :
  readable_type G A a -> context_weakening D G f -> readable_type D (explicit A f) a.
Proof.
  intros (i & HA & HR) Hw.
  pose proof (context_weakening_sub _ _ _ Hw) as Hf.
  pose proof (proj1 (wf_sub_ctx _ _ _ Hf)) as HD.
  exists i. split; [exact (wf_type_sub _ _ _ _ _ Hf HA)|].
  apply value_realizes_type.
  pose proof (type_realizes_value _ _ _ _ HR) as HV.
  pose proof (value_realizes_weaken _ _ _ _ _ _ _ HA Hw HV) as HV'.
  exact (value_realizes_subtyp _ _ _ _ _ _ _ HV' (wt_univ _ _ HD)
    (wst_eq _ _ _ _ (wt_univ _ _ HD) (we_typ_sub _ _ _ i Hf))).
Qed.

Lemma stable_type_weaken a C G D f A :
  stable_type a C G A -> context_weakening D G f -> stable_type a C D (explicit A f).
Proof.
  intros [HR HC] Hw. split.
  - exact (readable_type_weaken _ _ _ _ _ HR Hw).
  - intros E g B j Hw' HB HE.
    destruct HR as (i & HA & _).
    destruct (context_weakening_compose _ _ _ _ _ Hw' Hw) as (h & Hh & Hfg).
    set (k := Nat.max j i).
    apply (HC E h B k Hh (wf_type_cumul _ _ _ _ HB (Nat.le_max_l _ _))).
    eapply we_trans.
    + exact (wf_type_eq_cumul _ _ _ _ _
        (weakening_type_comparison _ _ _ _ _ _ _ _ Hw Hw' Hh Hfg HA) (Nat.le_max_r _ _)).
    + exact (wf_type_eq_cumul _ _ _ _ _ HE (Nat.le_max_l _ _)).
Qed.

Lemma stable_term_weaken a C G D f A M m :
  stable_term a C G A M m -> context_weakening D G f -> wf_exp G A M ->
  stable_term a C D (explicit A f) (explicit M f) m.
Proof.
  intros [HC [HR [HP HQ]]] Hw HM.
  split; [exact (stable_type_weaken _ _ _ _ _ _ HC Hw)|].
  split; [exact (value_realizes_weaken _ _ _ _ _ _ _ HM Hw HR)|].
  split; [exact HP|].
  intros E g B N j Hw' HB HE HN HN'.
    destruct HC as [(i & HA & _) _].
    destruct (context_weakening_compose _ _ _ _ _ Hw' Hw) as (h & Hh & Hfg).
    set (k := Nat.max j i).
    pose proof (weakening_type_comparison _ _ _ _ _ _ _ _ Hw Hw' Hh Hfg HA) as HC.
    apply (HQ E h B N k Hh (wf_type_cumul _ _ _ _ HB (Nat.le_max_l _ _))); [|exact HN|].
    + exact (we_trans _ _ _ _ _ (wf_type_eq_cumul _ _ _ _ _ HC (Nat.le_max_r _ _))
        (wf_type_eq_cumul _ _ _ _ _ HE (Nat.le_max_l _ _))).
    + pose proof (context_weakening_sub _ _ _ Hw) as HF.
      pose proof (context_weakening_sub _ _ _ Hw') as HG.
      eapply we_trans; [|exact HN'].
      eapply wf_exp_eq_conv; [|exact HB|exact HE].
      eapply wf_exp_eq_conv; [|exact (wf_type_sub _ _ _ _ _ HG (wf_type_sub _ _ _ _ _ HF HA))|].
      * eapply we_trans; [|exact (we_comp _ _ _ _ _ _ _ HG HF HM)].
        apply we_sym. exact (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) Hfg).
      * exact (wf_type_comp _ _ _ _ _ _ _ HG HF HA).
Qed.

Inductive semantic_candidate (lower : nat -> domain -> quotation_candidate -> Prop) (i : nat) :
    domain -> quotation_candidate -> Prop :=
| sc_universe j : j < i -> semantic_candidate lower i (d_univ j)
    (stable_candidate (d_univ j) (universe_candidate (lower j) j))
| sc_natural : semantic_candidate lower i d_nat (stable_candidate d_nat nat_candidate)
| sc_neutral a n : semantic_candidate lower i (d_neut a n)
    (stable_candidate (d_neut a n) (neutral_candidate (d_neut a n)))
| sc_function a r x B C S R :
    type_at i a a R -> semantic_candidate lower i a C ->
    (forall n, R n n -> exists b T, eval_exp B ((x,n)::r) b /\
      semantic_candidate lower i b T /\ candidates_equivalent T (S n)) ->
    semantic_candidate lower i (d_pi a r x B)
      (stable_candidate (d_pi a r x B) (function_candidate a r x B C S))
| sc_pair a r x B C S R :
    type_at i a a R -> semantic_candidate lower i a C ->
    (forall n, R n n -> exists b T, eval_exp B ((x,n)::r) b /\
      semantic_candidate lower i b T /\ candidates_equivalent T (S n)) ->
    semantic_candidate lower i (d_sigma a r x B)
      (stable_candidate (d_sigma a r x B) (pair_candidate a r x B C S))
| sc_identity a u v C :
    semantic_candidate lower i a C ->
    semantic_candidate lower i (d_eq a u v)
      (stable_candidate (d_eq a u v) (identity_candidate a u v C)).

Fixpoint lower_candidates (i : nat) : nat -> domain -> quotation_candidate -> Prop :=
  match i with
  | 0 => fun _ _ _ => False
  | S k => fun j a C =>
      if Nat.eqb j k then semantic_candidate (lower_candidates k) k a C
      else lower_candidates k j a C
  end.

Definition candidate_at i := semantic_candidate (lower_candidates i) i.

Lemma lower_candidates_spec i j a C : j < i ->
  (lower_candidates i j a C <-> candidate_at j a C).
Proof.
  induction i as [|k IH]; intros Hj; [lia|].
  simpl. destruct (Nat.eqb_spec j k); [now subst|]. apply IH. lia.
Qed.

Lemma semantic_candidate_type_readable L i a C :
  semantic_candidate L i a C -> forall G A, candidate_type C G A -> readable_type G A a.
Proof. intros H. destruct H; intros G A HR; exact (proj1 HR). Qed.

Lemma semantic_candidate_term_readable L i a C :
  semantic_candidate L i a C -> forall G A M m, candidate_term C G A M m ->
    candidate_type C G A /\ value_realizes G A a M m.
Proof. intros H. destruct H; intros G A M m [HT [HR _]]; exact (conj HT HR). Qed.

Lemma semantic_candidate_term_inhabits L i a C :
  semantic_candidate L i a C -> forall G A M m, candidate_term C G A M m ->
  inhabits_semantic_type a m.
Proof. intros H. destruct H; intros G A M m [_ [_ [HP _]]]; exact HP. Qed.

Lemma semantic_inhabitant_relation i a R m :
  type_at i a a R -> inhabits_semantic_type a m -> R m m.
Proof.
  intros HT (j & S & HS & Hm).
  exact (proj1 (type_at_same_left _ _ _ _ _ _ _ HS HT _ _) Hm).
Qed.

Lemma candidates_equivalent_refl C : candidates_equivalent C C.
Proof. split; intros; reflexivity. Qed.

Lemma candidates_equivalent_sym C C' :
  candidates_equivalent C C' -> candidates_equivalent C' C.
Proof. intros [HT HM]; split; intros; symmetry; auto. Qed.

Lemma candidates_equivalent_trans C C' C'' :
  candidates_equivalent C C' -> candidates_equivalent C' C'' -> candidates_equivalent C C''.
Proof.
  intros [HT HM] [HT' HM']. split; intros.
  - rewrite HT. apply HT'.
  - rewrite HM. apply HM'.
Qed.

Lemma dependent_type_view_morphism make C C' S S' (P : domain -> Prop) :
  candidates_equivalent C C' ->
  (forall G A N n, candidate_term C' G A N n -> P n) ->
  (forall n, P n -> candidates_equivalent (S n) (S' n)) ->
  forall G T, dependent_type_view make C S G T -> dependent_type_view make C' S' G T.
Proof.
  intros [HC HN] HP HS G T (A & x & B & i & Hx & HA & HB & HE & HCA & HF).
  exists A,x,B,i. repeat split; try assumption.
  - now apply HC.
  - intros D f N n Hw Hwt HN'.
    apply (proj1 (HS _ (HP _ _ _ _ HN'))).
    exact (HF _ _ _ _ Hw Hwt (proj2 (HN _ _ _ _) HN')).
Qed.

Lemma function_candidate_morphism a r x B C C' S S' (P : domain -> Prop) :
  candidates_equivalent C C' ->
  (forall G A N n, candidate_term C' G A N n -> P n) ->
  (forall n, P n -> candidates_equivalent (S n) (S' n)) ->
  forall G A M m, candidate_term (function_candidate a r x B C S) G A M m ->
    candidate_term (function_candidate a r x B C' S') G A M m.
Proof.
  intros HC HP HS G A M m (HT & HV & HM & HR & HI & HG).
  repeat split; try assumption.
  - exact (dependent_type_view_morphism _ _ _ _ _ _ HC HP HS _ _ HV).
  - destruct HG as (U & y & D & i & Hy & HU & HD & HE & HCU & Happ).
    exists U,y,D,i. repeat split; try assumption.
    + now apply (proj1 HC).
    + intros H f N n Hw Hwt HN.
      destruct (Happ _ _ _ _ Hw Hwt (proj2 (proj2 HC _ _ _ _) HN)) as (v & Ev & Hrv).
      exists v. split; [exact Ev|].
      apply (proj2 (HS _ (HP _ _ _ _ HN))). exact Hrv.
Qed.

Lemma pair_candidate_morphism a r x B C C' S S' (P : domain -> Prop) :
  candidates_equivalent C C' ->
  (forall G A N n, candidate_term C G A N n -> P n) ->
  (forall G A N n, candidate_term C' G A N n -> P n) ->
  (forall n, P n -> candidates_equivalent (S n) (S' n)) ->
  forall G A M m, candidate_term (pair_candidate a r x B C S) G A M m ->
    candidate_term (pair_candidate a r x B C' S') G A M m.
Proof.
  intros HC HP HP' HS G A M m (HT & HV & HM & HR & HI & HG).
  repeat split; try assumption.
  - exact (dependent_type_view_morphism _ _ _ _ _ _ HC HP' HS _ _ HV).
  - destruct HG as (U & y & D & i & Hy & HU & HD & HE & HCU & Hproj).
    exists U,y,D,i. repeat split; try assumption.
    + now apply (proj1 HC).
    + intros H f Hw. destruct (Hproj _ _ Hw) as (u & v & Eu & Ev & Hru & Hrv).
      exists u,v. repeat split; try assumption.
      * now apply (proj2 HC).
      * apply (proj2 (HS _ (HP _ _ _ _ Hru))). exact Hrv.
Qed.

Lemma identity_candidate_morphism a u v C C' :
  candidates_equivalent C C' ->
  (forall G A, candidate_type (identity_candidate a u v C) G A ->
    candidate_type (identity_candidate a u v C') G A) /\
  (forall G A M m, candidate_term (identity_candidate a u v C) G A M m ->
    candidate_term (identity_candidate a u v C') G A M m).
Proof.
  intros [HC HE]. cbv [identity_candidate quotation_candidate_at identity_type_view candidate_type candidate_term].
  split.
  - intros G T (HR & A & U & V & i & HA & HU & HV & HT & HCA & HCU & HCV).
    split; [exact HR|]. exists A,U,V,i. repeat split; try assumption; [now apply HC|now apply HE|now apply HE].
  - intros G T M m (HR & (A & U & V & i & HA & HU & HV & HT & HCA & HCU & HCV) & HM & HQ & HP & H).
    repeat split; try assumption.
    + exists A,U,V,i. repeat split; try assumption; [now apply HC|now apply HE|now apply HE].
    + destruct H as [H| (A' & N & n & j & HA' & HN & HCn & Em & EM)]; [now left|].
      right. exists A',N,n,j. repeat split; try assumption. now apply HE.
Qed.

Lemma function_candidates_equivalent a r x B C C' S S' (P : domain -> Prop) :
  candidates_equivalent C C' ->
  (forall G A N n, candidate_term C G A N n -> P n) ->
  (forall G A N n, candidate_term C' G A N n -> P n) ->
  (forall n, P n -> candidates_equivalent (S n) (S' n)) ->
  candidates_equivalent (function_candidate a r x B C S) (function_candidate a r x B C' S').
Proof.
  intros HC HP HP' HS.
  pose proof (candidates_equivalent_sym _ _ HC) as HC'.
  pose proof (fun n H => candidates_equivalent_sym _ _ (HS n H)) as HS'.
  split.
  - intros G A. split; intros [HR HV]; split; [exact HR| |exact HR|].
    + exact (dependent_type_view_morphism _ _ _ _ _ _ HC HP' HS _ _ HV).
    + exact (dependent_type_view_morphism _ _ _ _ _ _ HC' HP HS' _ _ HV).
  - intros G A M m. split.
    + exact (function_candidate_morphism _ _ _ _ _ _ _ _ _ HC HP' HS _ _ _ _).
    + exact (function_candidate_morphism _ _ _ _ _ _ _ _ _ HC' HP HS' _ _ _ _).
Qed.

Lemma pair_candidates_equivalent a r x B C C' S S' (P : domain -> Prop) :
  candidates_equivalent C C' ->
  (forall G A N n, candidate_term C G A N n -> P n) ->
  (forall G A N n, candidate_term C' G A N n -> P n) ->
  (forall n, P n -> candidates_equivalent (S n) (S' n)) ->
  candidates_equivalent (pair_candidate a r x B C S) (pair_candidate a r x B C' S').
Proof.
  intros HC HP HP' HS.
  pose proof (candidates_equivalent_sym _ _ HC) as HC'.
  pose proof (fun n H => candidates_equivalent_sym _ _ (HS n H)) as HS'.
  split.
  - intros G A. split; intros [HR HV]; split; [exact HR| |exact HR|].
    + exact (dependent_type_view_morphism _ _ _ _ _ _ HC HP' HS _ _ HV).
    + exact (dependent_type_view_morphism _ _ _ _ _ _ HC' HP HS' _ _ HV).
  - intros G A M m. split.
    + exact (pair_candidate_morphism _ _ _ _ _ _ _ _ _ HC HP HP' HS _ _ _ _).
    + exact (pair_candidate_morphism _ _ _ _ _ _ _ _ _ HC' HP' HP HS' _ _ _ _).
Qed.

Lemma identity_candidates_equivalent a u v C C' :
  candidates_equivalent C C' ->
  candidates_equivalent (identity_candidate a u v C) (identity_candidate a u v C').
Proof.
  intro H.
  destruct (identity_candidate_morphism a u v C C' H) as [HT HM].
  destruct (identity_candidate_morphism a u v C' C (candidates_equivalent_sym _ _ H)) as [HT' HM'].
  split; intros; split; [apply HT|apply HT'|apply HM|apply HM'].
Qed.

Lemma semantic_candidates_equivalent_between L K i j a C C' :
  (forall k b D, k < i -> k < j -> (L k b D <-> K k b D)) ->
  semantic_candidate L i a C -> semantic_candidate K j a C' ->
  candidates_equivalent C C'.
Proof.
  intros Hlower.
  revert a C C'. fix IH 4.
  intros a C C' HC HC'.
  destruct HC as [k Hk| |a n|a r x B C S R HT HD HS|a r x B C S R HT HD HS|a u v C HD].
  - inversion HC' as [? Hk'| | | | |]; subst. apply stable_candidates_equivalent.
    split; [intros; reflexivity|].
    intros G A M m. cbn [universe_candidate quotation_candidate_at candidate_term].
    assert (Hlevel : forall D, L k m D <-> K k m D) by (intros; now apply Hlower).
    split; intros (HR & _ & HM & HQ & HP & D & HD & HT);
      repeat split; try assumption; try exact I;
      exists D; split; [now apply Hlevel|exact HT|now apply Hlevel|exact HT].
  - inversion HC'; subst; apply candidates_equivalent_refl.
  - inversion HC'; subst; apply candidates_equivalent_refl.
  - inversion HC' as [| | |? ? ? ? C1 S1 R1 HT1 HD1 HS1| |]; subst.
    apply stable_candidates_equivalent.
    apply (function_candidates_equivalent _ _ _ _ _ _ _ _ (fun n => R n n)).
    + exact (IH _ _ _ HD HD1).
    + intros G A N n HN.
      exact (semantic_inhabitant_relation _ _ _ _ HT
        (semantic_candidate_term_inhabits _ _ _ _ HD _ _ _ _ HN)).
    + intros G A N n HN.
      exact (semantic_inhabitant_relation _ _ _ _ HT
        (semantic_candidate_term_inhabits _ _ _ _ HD1 _ _ _ _ HN)).
    + intros n Hn. pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HT1 _ _) Hn) as Hn'.
      destruct (HS _ Hn) as (b & T & Eb & Hcb & EQ).
      destruct (HS1 _ Hn') as (b1 & T1 & Eb1 & Hcb1 & EQ1).
      assert (b1 = b) by eauto using eval_exp_unique. subst b1.
      eapply candidates_equivalent_trans with (C' := T); [exact (candidates_equivalent_sym _ _ EQ)|].
      exact (candidates_equivalent_trans _ _ _ (IH _ _ _ Hcb Hcb1) EQ1).
  - inversion HC' as [| | | |? ? ? ? C1 S1 R1 HT1 HD1 HS1|]; subst.
    apply stable_candidates_equivalent.
    apply (pair_candidates_equivalent _ _ _ _ _ _ _ _ (fun n => R n n)).
    + exact (IH _ _ _ HD HD1).
    + intros G A N n HN.
      exact (semantic_inhabitant_relation _ _ _ _ HT
        (semantic_candidate_term_inhabits _ _ _ _ HD _ _ _ _ HN)).
    + intros G A N n HN.
      exact (semantic_inhabitant_relation _ _ _ _ HT
        (semantic_candidate_term_inhabits _ _ _ _ HD1 _ _ _ _ HN)).
    + intros n Hn. pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HT1 _ _) Hn) as Hn'.
      destruct (HS _ Hn) as (b & T & Eb & Hcb & EQ).
      destruct (HS1 _ Hn') as (b1 & T1 & Eb1 & Hcb1 & EQ1).
      assert (b1 = b) by eauto using eval_exp_unique. subst b1.
      eapply candidates_equivalent_trans with (C' := T); [exact (candidates_equivalent_sym _ _ EQ)|].
      exact (candidates_equivalent_trans _ _ _ (IH _ _ _ Hcb Hcb1) EQ1).
  - inversion HC' as [| | | | |? ? ? C1 HD1]; subst.
    apply stable_candidates_equivalent, identity_candidates_equivalent.
    exact (IH _ _ _ HD HD1).
Qed.

Lemma semantic_candidates_equivalent L i a C C' :
  semantic_candidate L i a C -> semantic_candidate L i a C' ->
  candidates_equivalent C C'.
Proof.
  apply semantic_candidates_equivalent_between. intros. reflexivity.
Qed.

Lemma candidates_at_levels_equivalent i j a C C' :
  candidate_at i a C -> candidate_at j a C' -> candidates_equivalent C C'.
Proof.
  apply semantic_candidates_equivalent_between.
  intros k b D Hi Hj. rewrite !lower_candidates_spec by assumption. reflexivity.
Qed.

Definition candidate_union (P : quotation_candidate -> Prop) : quotation_candidate :=
  {| candidate_type := fun G A => exists C, P C /\ candidate_type C G A;
     candidate_term := fun G A M m => exists C, P C /\ candidate_term C G A M m |}.

Lemma candidate_union_equivalent (P : quotation_candidate -> Prop) C :
  P C -> (forall D, P D -> candidates_equivalent C D) ->
  candidates_equivalent C (candidate_union P).
Proof.
  intros HC H. split.
  - intros G A. split; [intro HT; exists C; auto|].
    intros (D & HD & HT). apply (proj1 (H _ HD)). exact HT.
  - intros G A M m. split; [intro HT; exists C; auto|].
    intros (D & HD & HT). apply (proj2 (H _ HD)). exact HT.
Qed.

Lemma type_at_self_left i a b R : type_at i a b R -> exists S, type_at i a a S.
Proof.
  intros HT. destruct (type_at_type_swap _ _ _ _ HT) as (T & HH & _).
  destruct (type_at_type_chain _ _ _ _ _ _ _ HT HH) as (U & HU & _).
  rewrite Nat.max_id in HU. eauto.
Qed.

Definition closure_candidate L i r x B n :=
  candidate_union (fun C => exists b, eval_exp B ((x,n)::r) b /\ semantic_candidate L i b C).

Lemma closure_candidate_equivalence L i r x B n b C :
  eval_exp B ((x,n)::r) b -> semantic_candidate L i b C ->
  candidates_equivalent C (closure_candidate L i r x B n).
Proof.
  intros Eb HC. apply candidate_union_equivalent; [eauto|].
  intros D (b' & Eb' & HD). assert (b' = b) by eauto using eval_exp_unique. subst b'.
  exact (semantic_candidates_equivalent _ _ _ _ _ HC HD).
Qed.

Lemma semantic_candidate_exists L i a b R :
  type_at i a b R -> exists C, semantic_candidate L i a C.
Proof.
  unfold type_at. revert a b R. fix IH 4.
  intros a b R H. destruct H as
    [j Hj| | a a' n n' Hn|a a' r r' x x' B B' R S HA HB
     |a a' r r' x x' B B' R S HA HB|a a' u v u' v' R HA HU HV].
  - eexists. exact (sc_universe _ _ _ Hj).
  - eexists. apply sc_natural.
  - eexists. apply sc_neutral.
  - destruct (IH _ _ _ HA) as (C & HC).
    destruct (type_at_self_left _ _ _ _ HA) as (T & HT).
    exists (stable_candidate (d_pi a r x B)
      (function_candidate a r x B C (closure_candidate L i r x B))).
    eapply sc_function; [exact HT|exact HC|].
    intros n Hn. apply (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HA _ _)) in Hn.
    destruct (HB _ _ Hn) as (b & b' & V & Eb & Eb' & HV & _).
    destruct (IH _ _ _ HV) as (W & HW).
    exists b,W. split; [exact Eb|]. split; [exact HW|].
    exact (closure_candidate_equivalence _ _ _ _ _ _ _ _ Eb HW).
  - destruct (IH _ _ _ HA) as (C & HC).
    destruct (type_at_self_left _ _ _ _ HA) as (T & HT).
    exists (stable_candidate (d_sigma a r x B)
      (pair_candidate a r x B C (closure_candidate L i r x B))).
    eapply sc_pair; [exact HT|exact HC|].
    intros n Hn. apply (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HA _ _)) in Hn.
    destruct (HB _ _ Hn) as (b & b' & V & Eb & Eb' & HV & _).
    destruct (IH _ _ _ HV) as (W & HW).
    exists b,W. split; [exact Eb|]. split; [exact HW|].
    exact (closure_candidate_equivalence _ _ _ _ _ _ _ _ Eb HW).
  - destruct (IH _ _ _ HA) as (C & HC).
    eexists. exact (sc_identity _ _ _ _ _ _ HC).
Qed.

Lemma semantic_candidate_is_stable L i a C :
  semantic_candidate L i a C -> exists D, C = stable_candidate a D.
Proof. intros H; destruct H; eexists; reflexivity. Qed.

Lemma semantic_candidate_type_weaken L i a C G D f A :
  semantic_candidate L i a C -> candidate_type C G A -> context_weakening D G f ->
  candidate_type C D (explicit A f).
Proof.
  intros HC. destruct (semantic_candidate_is_stable _ _ _ _ HC) as (W & ->).
  exact (stable_type_weaken a W G D f A).
Qed.

Lemma semantic_candidate_type_convert L i a C G A B j :
  semantic_candidate L i a C ->
  candidate_type C G A -> wf_exp G (typ j) B -> wf_exp_eq G (typ j) A B -> candidate_type C G B.
Proof.
  intros HC. destruct (semantic_candidate_is_stable _ _ _ _ HC) as (W & ->).
  exact (stable_type_convert a W G A B j).
Qed.

Lemma semantic_candidate_term_convert L i a C G A B M N m j :
  semantic_candidate L i a C -> candidate_term C G A M m ->
  wf_exp G (typ j) B -> wf_exp_eq G (typ j) A B -> wf_exp_eq G B M N ->
  candidate_term C G B N m.
Proof.
  intros HC. destruct (semantic_candidate_is_stable _ _ _ _ HC) as (W & ->).
  exact (stable_term_convert a W G A B M N m j).
Qed.

Lemma semantic_candidate_term_weaken L i a C G D f A M m :
  semantic_candidate L i a C -> candidate_term C G A M m ->
  context_weakening D G f -> wf_exp G A M ->
  candidate_term C D (explicit A f) (explicit M f) m.
Proof.
  intros HC. destruct (semantic_candidate_is_stable _ _ _ _ HC) as (W & ->).
  exact (stable_term_weaken a W G D f A M m).
Qed.

Definition glued_type G A a :=
  exists i C, candidate_at i a C /\ candidate_type C G A.

Definition glued_term : realization_relation := fun G A a M m =>
  exists i C, candidate_at i a C /\ candidate_term C G A M m.

Lemma glued_term_respects_equations : realization_respects_equations glued_term.
Proof.
  intros G A B a M N m j HB HT HE (i & C & HC & HM).
  exists i,C. split; [exact HC|].
  exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC HM HB HT HE).
Qed.

Lemma glued_term_respects_weakening : realization_respects_weakening glued_term.
Proof.
  intros G D f A a M m HM Hw (i & C & HC & H).
  exists i,C. split; [exact HC|].
  exact (semantic_candidate_term_weaken _ _ _ _ _ _ _ _ _ _ HC H Hw HM).
Qed.

Lemma glued_term_readable G A a M m : glued_term G A a M m -> value_realizes G A a M m.
Proof.
  intros (i & C & HC & HM). exact (proj2 (semantic_candidate_term_readable _ _ _ _ HC _ _ _ _ HM)).
Qed.

Lemma glued_term_inhabits G A a M m : glued_term G A a M m -> inhabits_semantic_type a m.
Proof.
  intros (i & C & HC & HM). exact (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ HM).
Qed.

Lemma glued_term_has_type G A a M m : glued_term G A a M m -> glued_type G A a.
Proof.
  intros (i & C & HC & HM). exists i,C. split; [exact HC|].
  exact (proj1 (semantic_candidate_term_readable _ _ _ _ HC _ _ _ _ HM)).
Qed.

Lemma stable_flat_type a C G A :
  (forall D B, readable_type D B a -> candidate_type C D B) ->
  readable_type G A a -> stable_type a C G A.
Proof.
  intros HC HR. split; [exact HR|].
  intros D f B i Hw HB HE. apply HC.
  exact (readable_type_convert _ _ _ _ _ (readable_type_weaken _ _ _ _ _ HR Hw) HB HE).
Qed.

Lemma readable_universe_conversion G A j :
  readable_type G A (d_univ j) ->
  exists i, wf_exp_eq G (typ i) A (typ j).
Proof.
  intros (i & HA & HR).
  destruct (type_realizes_here _ _ _ _ HA HR) as (W & RW & EQ).
  inversion RW; subst. exact (ex_intro _ i EQ).
Qed.

Lemma readable_nat_conversion G A :
  readable_type G A d_nat -> exists i, wf_exp_eq G (typ i) A nat_type.
Proof.
  intros (i & HA & HR).
  destruct (type_realizes_here _ _ _ _ HA HR) as (W & RW & EQ).
  inversion RW; subst. exact (ex_intro _ i EQ).
Qed.

Lemma universe_candidate_intro G A M a j C R :
  candidate_at j a C -> type_at j a a R -> candidate_type C G M ->
  readable_type G A (d_univ j) -> wf_exp G A M -> value_realizes G A (d_univ j) M a ->
  candidate_term (stable_candidate (d_univ j)
    (universe_candidate (lower_candidates (S j) j) j)) G A M a.
Proof.
  intros HC HT HM HA HM0 HR.
  pose proof (stable_flat_type (d_univ j) (universe_candidate (lower_candidates (S j) j) j)
    G A (fun _ _ H => conj H I) HA) as HC'.
  assert (HP : inhabits_semantic_type (d_univ j) a).
  { exists (S j), (lower_universes (S j) j). split; [apply type_at_universe; lia|].
    apply lower_universes_spec; [lia|eauto]. }
  split; [exact HC'|]. split; [exact HR|]. split; [exact HP|].
  intros D f B N i Hw HB HE HN EN.
  pose proof (readable_type_convert _ _ _ _ _ (readable_type_weaken _ _ _ _ _ HA Hw) HB HE) as Hread.
  destruct (readable_universe_conversion _ _ _ Hread) as (k & HK).
  pose proof (wf_type_cumul _ _ _ _
    (wt_univ _ j (wf_exp_ctx _ _ _ HB)) (Nat.le_max_r k (S j))) as HU.
  pose proof (wf_type_eq_cumul _ _ _ _ _ HK (Nat.le_max_l k (S j))) as HK'.
  pose proof (wf_exp_eq_conv _ _ _ _ _ _ EN HU HK') as ET.
  pose proof (wf_exp_conv _ _ _ _ _ HN HU HK') as HN'.
  pose proof (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HM Hw) as HCf.
  pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC HCf HN' ET) as HCN.
  split; [exact Hread|]. split; [exact I|]. split; [exact HN|].
  split; [|split; [exact HP|]].
  - exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HB HE EN
      (value_realizes_weaken _ _ _ _ _ _ _ HM0 Hw HR)).
  - exists C. split; [apply lower_candidates_spec; [lia|exact HC]|exact HCN].
Qed.

Definition candidate_reflects a C :=
  forall G A M n, candidate_type C G A -> wf_exp G A M ->
    neutral_realizes G A M n -> neutral_relation n n -> candidate_term C G A M (d_neut a n).

Lemma stable_candidate_reflect a C i R :
  type_at i a a R ->
  (forall G A M n, stable_type a C G A -> wf_exp G A M ->
    neutral_realizes G A M n -> neutral_relation n n ->
    value_realizes G A a M (d_neut a n) /\ candidate_term C G A M (d_neut a n)) ->
  candidate_reflects a (stable_candidate a C).
Proof.
  intros HT Hlocal G A M n HA HM Hne Hn.
  split; [exact HA|]. split; [exact (proj1 (Hlocal _ _ _ _ HA HM Hne Hn))|].
  split.
  - exists i,R. split; [exact HT|now apply (proj2 (proj2 (type_at_readback _ _ _ _ HT)))].
  - intros D f B N j Hw HB EQ HN EN.
    pose proof (stable_type_convert _ _ _ _ _ _ (stable_type_weaken _ _ _ _ _ _ HA Hw) HB EQ) as HB'.
    pose proof (neutral_realizes_weaken _ _ _ _ _ _ HM Hw Hne) as Hne'.
    pose proof (neutral_realizes_subtyp _ _ _ _ _ _ Hne' HB (wst_eq _ _ _ _ HB EQ)) as HBne.
    pose proof (neutral_realizes_eq_subject _ _ _ _ _ HBne EN) as HNne.
    exact (proj2 (Hlocal _ _ _ _ HB' HN HNne Hn)).
Qed.

Lemma neutral_candidate_reflect (i : nat) a n0 :
  neutral_relation n0 n0 ->
  candidate_reflects (d_neut a n0) (stable_candidate (d_neut a n0) (neutral_candidate (d_neut a n0))).
Proof.
  intro Hn0. pose proof (st_neut (lower_universes i) i a a n0 n0 Hn0) as HT.
  apply (stable_candidate_reflect _ _ _ _ HT).
  intros G A M n HA HM Hne Hn.
  pose proof (neutral_realizes_value_without_eta G A (d_neut a n0) (d_neut a n0)
    (d_neut a n0) M n _ _ HT I Hne) as HR.
  split; [exact HR|].
  split; [exact (proj1 HA)|]. split; [exact I|]. split; [exact HM|].
  split; [exact HR|]. split; [|exact I].
  exists i,neutral_values. split; [exact HT|]. now apply neutral_value_intro.
Qed.

Lemma natural_candidate_intro G A M m :
  readable_type G A d_nat -> wf_exp G A M -> value_realizes G A d_nat M m -> natural_realizes G M m ->
  inhabits_semantic_type d_nat m -> candidate_term (stable_candidate d_nat nat_candidate) G A M m.
Proof.
  intros HA HM HR Hm HT.
  split; [exact (stable_flat_type d_nat nat_candidate G A (fun _ _ H => conj H I) HA)|].
  split; [exact HR|]. split; [exact HT|].
  intros D f B N i Hw HB EQ HN EN.
  pose proof (readable_type_convert _ _ _ _ _ (readable_type_weaken _ _ _ _ _ HA Hw) HB EQ) as Hread.
  destruct (readable_nat_conversion _ _ Hread) as (j & HE).
  pose proof (wf_type_cumul _ _ _ _ (wt_nat _ (wf_exp_ctx _ _ _ HB)) (Nat.le_0_l j)) as Hnat.
  pose proof (wf_exp_conv _ _ _ _ _ HN Hnat HE) as HN'.
  pose proof (wf_exp_eq_conv _ _ _ _ _ _ EN Hnat HE) as EN'.
  split; [exact Hread|]. split; [exact I|]. split; [exact HN|].
  split; [|split; [exact HT|]].
  - exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HB EQ EN
      (value_realizes_weaken _ _ _ _ _ _ _ HM Hw HR)).
  - exact (natural_realizes_convert _ _ _ _
      (natural_realizes_weaken _ _ _ _ _ Hw Hm) HN' EN').
Qed.

Lemma semantic_candidate_reflect_head L i a C G A z j :
  semantic_candidate L i a C -> candidate_reflects a C ->
  candidate_type C G A -> new G z -> wf_exp G (typ j) A ->
  candidate_term C ((z,A)::G) (explicit A weaken) (var z) (reflect_at a (root_scope G)).
Proof.
  intros HC Hreflect HA Hz HA'.
  destruct (context_weakening_head_eq _ _ _ _ Hz HA') as (Hw & EQ).
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HA') HA') as HD.
  pose proof (ws_weaken _ _ _ HD) as HW.
  pose proof (wf_type_sub _ _ _ _ _ HW HA') as HT.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ (context_weakening_sub _ _ _ Hw) EQ
    (exp_eq_refl _ _ _ HA')) as HE.
  apply Hreflect.
  - exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HA Hw) HT HE).
  - exact (wt_var _ _ _ HD (lookup_here _ _ _)).
  - exact (neutral_realizes_head _ _ _ _ Hz HA').
  - apply neutral_var_related.
Qed.

Lemma neutral_application_under_weakening G D f A x B M N k a n i :
  context_weakening D G f -> new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
  wf_exp G (pi A x B) M -> neutral_realizes G (pi A x B) M k ->
  wf_exp D (explicit A f) N -> value_realizes D (explicit A f) a N n ->
  wf_exp D (explicit B (extend f x N)) (NamedSurface.app (explicit M f) N) /\
  neutral_realizes D (explicit B (extend f x N)) (NamedSurface.app (explicit M f) N)
    (d_app k (d_dom a n)).
Proof.
  intros Hw Hx HA HB HM Hne HN HR.
  pose proof (context_weakening_sub _ _ _ Hw) as Hf.
  pose proof (fresh_new D) as Hz.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wt_pi _ _ _ _ _ Hz HA' HB') as HP.
  pose proof (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hf HA HB) as HE.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HM) HP HE) as HM'.
  pose proof (neutral_realizes_subtyp _ _ _ _ _ _
    (neutral_realizes_weaken _ _ _ _ _ _ HM Hw Hne) HP (wst_eq _ _ _ _ HP HE)) as Hne'.
  pose proof (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hx Hf HA HB HN) as HI.
  pose proof (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hx Hf HA HN) HB) as HT.
  split.
  - exact (wf_exp_conv _ _ _ _ _ (wt_app _ _ _ _ _ _ _ Hz HA' HB' HM' HN) HT HI).
  - exact (neutral_realizes_subtyp _ _ _ _ _ _
      (neutral_realizes_application _ _ _ _ _ _ _ _ _ _ Hz HA' HB' HM' HN Hne' HR)
      HT (wst_eq _ _ _ _ HT HI)).
Qed.

Lemma related_neutral_application i a R k n :
  type_at i a a R -> R n n -> neutral_relation k k ->
  neutral_relation (d_app k (d_dom a n)) (d_app k (d_dom a n)).
Proof.
  intros HT Hn Hk G.
  destruct (Hk G) as (K & RK & _).
  destruct (proj1 (proj2 (type_at_readback _ _ _ _ HT)) _ _ Hn G) as (N & RN & _).
  exists (ne_app K N). split; now apply re_app.
Qed.

Lemma function_candidate_reflect L i a r x B C S R V :
  type_at i (d_pi a r x B) (d_pi a r x B) V ->
  type_at i a a R -> semantic_candidate L i a C -> candidate_reflects a C ->
  (forall n, R n n -> exists b T, eval_exp B ((x,n)::r) b /\
    semantic_candidate L i b T /\ candidates_equivalent T (S n) /\ candidate_reflects b T) ->
  candidate_reflects (d_pi a r x B) (stable_candidate (d_pi a r x B) (function_candidate a r x B C S)).
Proof.
  intros HT HR HC Hreflect HF.
  apply (stable_candidate_reflect _ _ _ _ HT).
  intros G A M k HGA HM Hne Hk.
  destruct (stable_candidate_type_here _ _ _ _ HGA) as
    (Hread & U & y & D & j & Hy & HU & HD & Epi & HCU & HCD).
  pose proof (wt_pi _ _ _ _ _ Hy HU HD) as HPi.
  pose proof (wf_exp_conv _ _ _ _ _ HM HPi Epi) as HMP.
  pose proof (neutral_realizes_subtyp _ _ _ _ _ _ Hne HPi (wst_eq _ _ _ _ HPi Epi)) as HneP.
  destruct (semantic_candidate_type_readable _ _ _ _ HC _ _ HCU) as (l & HUl & HRU).
  set (p := Nat.max j l).
  pose proof (wf_type_cumul _ _ _ _ HU (Nat.le_max_l j l)) as HUp.
  pose proof (wf_type_cumul _ _ _ _ HD (Nat.le_max_l j l)) as HDp.
  assert (HQ : value_realizes G (pi U y D) (d_pi a r x B) M (d_neut (d_pi a r x B) k)).
  { eapply value_realizes_function with (i := p); [exact Hy|exact HUp|exact HDp|exact HMP| |].
    - exact (type_realizes_cumul _ _ _ _ _ (Nat.le_max_r _ _) HRU).
    - intros E f Hw. cbv zeta. set (z := fresh (root_scope E)).
      set (n := reflect_at a (root_scope E)).
      pose proof (fresh_new E) as Hz.
      pose proof (context_weakening_sub _ _ _ Hw) as Hf.
      pose proof (wf_type_sub _ _ _ _ _ Hf HUp) as HU'.
      pose proof (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCU Hw) as HCU'.
      pose proof (semantic_candidate_reflect_head _ _ _ _ _ _ _ _ HC Hreflect HCU' Hz HU') as Harg.
      pose proof (semantic_candidate_term_readable _ _ _ _ HC _ _ _ _ Harg) as [_ HRarg].
      pose proof (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ Harg) as Hann.
      pose proof (semantic_inhabitant_relation _ _ _ _ HR Hann) as Hnn.
      destruct (HF _ Hnn) as (b & T & Eb & HCb & HTeq & Hrb).
      pose proof (cw_cons _ _ _ _ _ _ Hw Hz HU') as Hwz.
      pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HU') HU') as HEz.
      pose proof (wt_var _ _ _ HEz (lookup_here z (explicit U f) E)) as Hvar.
      pose proof (context_weakening_sub _ _ _ Hwz) as Hfw.
      pose proof (wf_type_sub _ _ _ _ _ Hfw HUp) as Hargty.
      pose proof (wf_type_comp _ _ _ _ _ _ _ (ws_weaken _ _ _ HEz) Hf HUp) as HEqarg.
      pose proof (wf_exp_conv _ _ _ _ _ Hvar Hargty (we_sym _ _ _ _ HEqarg)) as Hvar'.
      pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC Harg Hargty
        (we_sym _ _ _ _ HEqarg) (exp_eq_refl _ _ _ Hvar')) as Harg'.
      pose proof (proj2 (proj1 HTeq _ _) (HCD _ _ _ _ Hwz Hvar' Harg')) as HCbody.
      pose proof (wf_type_sub _ _ _ _ _ (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hy Hf HUp) HDp) as HB'.
      pose proof (wt_pi _ _ _ _ _ Hz HU' HB') as HP'.
      pose proof (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hy Hf HUp HDp) as HTy.
      pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HMP) HP' HTy) as HM'.
      pose proof (neutral_realizes_subtyp _ _ _ _ _ _
        (neutral_realizes_weaken _ _ _ _ _ _ HMP Hw HneP) HP' (wst_eq _ _ _ _ HP' HTy)) as Hneutral.
      pose proof (wf_fn_eta_body _ _ _ _ _ _ Hz HU' HB' HM') as Hbody.
      pose proof (neutral_realizes_eta_body _ _ _ _ _ _ _ _ _ Hz HU' HB' HM' Hneutral HRarg) as Hnebody.
      exists b,(d_neut b (d_app k (d_dom a n))). split; [exact Eb|]. split; [now apply ea_neut|].
      exact (proj2 (semantic_candidate_term_readable _ _ _ _ HCb _ _ _ _
        (Hrb _ _ _ _ HCbody Hbody Hnebody (related_neutral_application _ _ _ _ _ HR Hnn Hk)))). }
  destruct Hread as (q & HAT & HREAD).
  pose proof (wf_type_cumul _ _ _ _ HAT (Nat.le_max_l q j)) as HT'.
  pose proof (wf_type_eq_cumul _ _ _ _ _ Epi (Nat.le_max_r q j)) as HE'.
  pose proof (value_realizes_subtyp _ _ _ _ _ _ _ HQ HT' (wst_eq _ _ _ _ HT' (we_sym _ _ _ _ HE'))) as HVal.
  split; [exact HVal|].
  split; [exists q; auto|]. split; [exists U,y,D,j; repeat split; assumption|].
  split; [exact HM|]. split; [exact HVal|].
  split.
  - exists i,V. split; [exact HT|now apply (proj2 (proj2 (type_at_readback _ _ _ _ HT)))].
  - exists U,y,D,j. repeat split; try assumption.
    intros E f N n Hw HN HCN.
    pose proof (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ HCN) as Hann.
    pose proof (semantic_inhabitant_relation _ _ _ _ HR Hann) as Hnn.
    destruct (HF _ Hnn) as (b & T & Eb & HCb & HTeq & Hrb).
    destruct (neutral_application_under_weakening _ _ _ _ _ _ _ _ _ _ _ _ Hw Hy HU HD HMP HneP HN
      (proj2 (semantic_candidate_term_readable _ _ _ _ HC _ _ _ _ HCN))) as (Happ & Hneapp).
    exists (d_neut b (d_app k (d_dom a n))). split; [now apply ea_neut|].
    apply (proj2 HTeq).
    exact (Hrb _ _ _ _ (proj2 (proj1 HTeq _ _) (HCD _ _ _ _ Hw HN HCN)) Happ Hneapp
      (related_neutral_application _ _ _ _ _ HR Hnn Hk)).
Qed.

Lemma glued_universe_eliminate G A M a j :
  glued_term G A (d_univ j) M a -> wf_exp G A M ->
  exists C, candidate_at j a C /\ candidate_type C G M.
Proof.
  intros (i & C & HC & HM) Htyped.
  inversion HC as [? Hji| | | | |]; subst.
  destruct (stable_candidate_term_here _ _ _ _ _ _ Htyped HM) as
    (_ & _ & _ & _ & _ & D & HD & HT).
  exists D. split; [now apply (proj1 (lower_candidates_spec _ _ _ _ Hji))|exact HT].
Qed.

Lemma rename_lift_apply G D E f q A x z N i :
  new D x -> new G z -> wf_sub G D f -> wf_sub E G q -> wf_exp D (typ i) A ->
  wf_exp E (explicit (explicit A f) q) N ->
  wf_sub_eq E ((x,A)::D) (compose (rename_lift f x z) (extend q z N))
    (extend (compose f q) x N).
Proof.
  intros Hx Hz Hf Hq HA HN.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HU.
  pose proof (ws_ext _ _ _ _ _ _ _ Hz Hq HU HN) as Hq'.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ Hq'))) as Hw.
  pose proof (ws_comp _ _ _ _ _ Hw Hf) as Hfw.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hw Hf HA) as HE.
  pose proof (wt_var _ _ _ (proj2 (wf_sub_ctx _ _ _ Hq')) (lookup_here _ _ _)) as Hvar.
  pose proof (wf_exp_conv _ _ _ _ _ Hvar (wf_type_sub _ _ _ _ _ Hfw HA) (we_sym _ _ _ _ HE)) as Hvar'.
  pose proof (wse_drop _ _ _ _ _ _ _ Hz Hq HU HN) as Hdrop.
  assert (Hbase : wf_sub_eq E D (compose (compose f weaken) (extend q z N)) (compose f q)).
  { eapply wse_trans.
    - exact (wse_assoc _ _ _ _ _ _ _ Hf Hw Hq').
    - exact (wse_comp _ _ _ _ _ _ _ Hdrop (sub_eq_refl _ _ _ Hf)). }
  pose proof (ws_comp _ _ _ _ _ Hq' Hfw) as Hqfw.
  assert (HT : wf_exp_eq E (typ i)
    (explicit A (compose (compose f weaken) (extend q z N))) (explicit (explicit A f) q)).
  { eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ Hq Hf HA)].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ Hqfw Hbase (exp_eq_refl _ _ _ HA)). }
  unfold rename_lift. eapply wse_trans.
  - exact (wse_ext_comp _ _ _ _ _ _ _ _ _ Hx Hfw HA Hvar' Hq').
  - eapply wse_ext; [exact Hx|exact Hbase|exact HA|].
    exact (wf_exp_eq_conv _ _ _ _ _ _ (we_here _ _ _ _ _ _ _ Hz Hq HU HN)
      (wf_type_sub _ _ _ _ _ Hqfw HA) (we_sym _ _ _ _ HT)).
Qed.

Lemma realizing_substitution_for_readback G D f r :
  realizing_substitution glued_term G D f r -> realizing_substitution value_realizes G D f r.
Proof.
  intros (Hf & Hr & Hlook).
  split; [exact Hf|]. split; [exact Hr|].
  intros x A m HX HE.
  destruct (Hlook _ _ _ HX HE) as (a & Ea & HM).
  exists a; split; [exact Ea|now apply glued_term_readable].
Qed.

Lemma glued_natural_intro G A M m :
  readable_type G A d_nat -> wf_exp G A M -> value_realizes G A d_nat M m ->
  natural_realizes G M m -> natural_values m m -> glued_term G A d_nat M m.
Proof.
  intros HA HM HR Hm Hval.
  exists 0, (stable_candidate d_nat nat_candidate). split; [apply sc_natural|].
  apply natural_candidate_intro; try assumption.
  exists 0,natural_values. split; [apply st_nat|exact Hval].
Qed.

Lemma glued_natural_eliminate G A M m :
  wf_exp G A M -> glued_term G A d_nat M m -> natural_realizes G M m.
Proof.
  intros HM (i & C & HC & H). inversion HC; subst.
  destruct (stable_candidate_term_here _ _ _ _ _ _ HM H) as (_ & _ & _ & _ & _ & Hm).
  exact Hm.
Qed.

Lemma readable_substituted_nat G D f :
  wf_sub G D f -> readable_type G (explicit nat_type f) d_nat.
Proof.
  intros Hf. pose proof (wf_sub_ctx _ _ _ Hf) as [HG HD].
  apply readable_type_convert with (A := nat_type) (j := 0).
  - exists 0. split; [exact (wt_nat _ HG)|apply type_realizes_nat].
  - exact (wf_type_sub _ _ _ _ _ Hf (wt_nat _ HD)).
  - exact (we_sym _ _ _ _ (we_nat_sub _ _ _ Hf)).
Qed.

Lemma glued_realizing_zero D : realizing_term glued_term D nat_type zero.
Proof.
  intros G f r Hf.
  pose proof (proj1 Hf) as HF.
  pose proof (wf_sub_ctx _ _ _ HF) as [HG HD].
  destruct (realizing_term_zero D _ _ _ (realizing_substitution_for_readback _ _ _ _ Hf))
    as (a & m & Ea & Em & HR). inversion Ea; inversion Em; subst.
  exists d_nat,d_zero. split; [constructor|]. split; [constructor|].
  apply glued_natural_intro.
  - exact (readable_substituted_nat _ _ _ HF).
  - exact (wt_sub _ _ _ _ _ HF (wt_zero _ HD)).
  - exact HR.
  - exact (nr_zero _ _ (wf_nat_under_sub _ _ _ _ HF (wt_zero _ HD)) (we_zero_sub _ _ _ HF)).
  - apply nv_zero.
Qed.

Lemma glued_realizing_succ D M :
  wf_exp D nat_type M -> realizing_term glued_term D nat_type M ->
  realizing_term glued_term D nat_type (succ M).
Proof.
  intros HM HR G f r Hf.
  pose proof (proj1 Hf) as HF.
  pose proof (wf_sub_ctx _ _ _ HF) as [HG HD].
  destruct (HR _ _ _ Hf) as (a & m & Ea & Em & HV). inversion Ea; subst.
  pose proof (glued_natural_eliminate _ _ _ _ (wt_sub _ _ _ _ _ HF HM) HV) as Hm.
  pose proof (glued_term_inhabits _ _ _ _ _ HV) as Hpure.
  pose proof (semantic_inhabitant_relation _ _ _ _ (st_nat (lower_universes 0) 0) Hpure) as Hmself.
  pose proof (wt_succ _ _ HM) as HS.
  exists d_nat,(d_succ m). split; [constructor|]. split; [now constructor|].
  apply glued_natural_intro.
  - exact (readable_substituted_nat _ _ _ HF).
  - exact (wt_sub _ _ _ _ _ HF HS).
  - pose proof (wf_type_sub _ _ _ _ _ HF (wt_nat _ HD)) as HN.
    pose proof (we_nat_sub _ _ _ HF) as EH.
    eapply value_realizes_respects_equations; [exact HN|exact (we_sym _ _ _ _ EH)| |].
    + exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sym _ _ _ _ (we_succ_sub _ _ _ _ HF HM)) HN
        (we_sym _ _ _ _ EH)).
    + apply value_realizes_succ; [exact (wf_nat_under_sub _ _ _ _ HF HM)|].
      exact (value_realizes_subtyp _ _ _ _ _ _ _ (glued_term_readable _ _ _ _ _ HV) (wt_nat _ HG)
        (wst_eq _ _ _ _ (wt_nat _ HG) EH)).
  - exact (nr_succ _ _ _ _ (wf_nat_under_sub _ _ _ _ HF HS) (we_succ_sub _ _ _ _ HF HM) Hm).
  - now apply nv_succ.
Qed.

Lemma natural_candidate_reflect :
  candidate_reflects d_nat (stable_candidate d_nat nat_candidate).
Proof.
  intros G A M n HA HM Hne Hn.
  pose proof (st_nat (lower_universes 0) 0) as HT.
  pose proof (neutral_realizes_value_without_eta G A d_nat d_nat d_nat M n _ _ HT I Hne) as HR.
  pose proof (proj1 HA) as Hread.
  destruct (readable_nat_conversion _ _ Hread) as (i & HE).
  pose proof (wf_type_cumul _ _ _ _ (wt_nat _ (wf_exp_ctx _ _ _ HM)) (Nat.le_0_l i)) as Hnat.
  pose proof (wf_exp_conv _ _ _ _ _ HM Hnat HE) as HM'.
  pose proof (neutral_realizes_subtyp _ _ _ _ _ _ Hne Hnat (wst_eq _ _ _ _ Hnat HE)) as Hne'.
  apply natural_candidate_intro; try assumption.
  - exact (nr_neutral _ _ _ _ HM' Hne').
  - exists 0,natural_values. split; [exact HT|].
    apply nv_neut. now apply neutral_value_intro.
Qed.

Lemma identity_candidate_reflect a u v C i R :
  type_at i (d_eq a u v) (d_eq a u v) R ->
  candidate_reflects (d_eq a u v) (stable_candidate (d_eq a u v) (identity_candidate a u v C)).
Proof.
  intros HT. apply (stable_candidate_reflect _ _ _ _ HT).
  intros G A M n HA HM Hne Hn.
  pose proof (neutral_realizes_value_without_eta G A (d_eq a u v) (d_eq a u v) (d_eq a u v)
    M n _ _ HT I Hne) as HR.
  split; [exact HR|].
  destruct (stable_candidate_type_here _ _ _ _ HA) as (Hread & HV).
  split; [exact Hread|]. split; [exact HV|]. split; [exact HM|]. split; [exact HR|].
  split.
  - exists i,R. split; [exact HT|now apply (proj2 (proj2 (type_at_readback _ _ _ _ HT)))].
  - left. exists (d_eq a u v),n. auto.
Qed.

Definition glued_reflection :=
  forall G A a M n, glued_type G A a -> (exists i R, type_at i a a R) -> wf_exp G A M ->
    neutral_realizes G A M n -> neutral_relation n n -> glued_term G A a M (d_neut a n).

Lemma glued_initial_environment :
  (forall G A i, wf_exp G (typ i) A -> realizing_term glued_term G (typ i) A) ->
  glued_reflection ->
  forall G, wf_ctx G -> exists r, initial_env G r /\ realizing_substitution glued_term G G identity r.
Proof.
  intros Htypes Hreflect G HG.
  induction HG as [|G x A i Hx HG IH HA].
  - exists []. split; [apply ie_nil|].
    split; [exact (ws_id _ wc_nil)|]. split; [apply er_nil|].
    intros ? ? ? HX. inversion HX.
  - destruct IH as (r & Hr & HR).
    destruct (Htypes _ _ _ HA _ _ _ HR) as (t & a & Et & Ea & HRA).
    inversion Et; subst.
    pose proof (ws_id _ HG) as Hid.
    destruct (glued_universe_eliminate _ _ _ _ _ HRA (wt_sub _ _ _ _ _ Hid HA)) as (C & HC & HCA).
    pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC HCA HA (we_id _ _ _ HA)) as HCA'.
    pose proof (wc_cons _ _ _ _ Hx HG HA) as HGx.
    pose proof (ws_weaken _ _ _ HGx) as Hwk.
    pose proof (wf_type_sub _ _ _ _ _ Hwk HA) as HAw.
    destruct (context_weakening_head_eq _ _ _ _ Hx HA) as (HW & EW).
    pose proof (wf_type_eq_sub _ _ _ _ _ _ _ (context_weakening_sub _ _ _ HW) EW
      (exp_eq_refl _ _ _ HA)) as EAw.
    pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA' HW) HAw EAw) as HCAw.
    assert (Hcode : glued_type ((x,A)::G) (explicit A weaken) a) by (exists i,C; auto).
    pose proof (wt_var _ _ _ HGx (lookup_here _ _ _)) as Hxvar.
    destruct (semantic_type_of_eval _ _ _ _ _ HA (proj1 (proj2 HR)) Ea) as (R & HT).
    assert (HP : exists j R, type_at j a a R) by eauto.
    pose proof (Hreflect _ _ _ _ _ Hcode HP Hxvar (neutral_realizes_head _ _ _ _ Hx HA)
      (neutral_var_related (length (root_scope G)))) as Href.
    pose proof (proj2 (proj2 (type_at_readback _ _ _ _ HT)) _ _
      (neutral_var_related (length (root_scope G)))) as Hn.
    pose proof (realizing_substitution_weaken_head _ _ _ _ _ _ _ _ glued_term_respects_equations
      glued_term_respects_weakening HR Hx HA) as HRw.
    pose proof (realizing_substitution_change _ _ _ _ _ _ glued_term_respects_equations HRw Hwk EW) as HRw'.
    pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
      HRw' Hx HA Hxvar Ea HT Hn Href) as HE.
    exists ((x,reflect_at a (root_scope G))::r). split; [now apply ie_cons|].
    exact (realizing_substitution_change _ _ _ _ _ _ glued_term_respects_equations HE (ws_id _ HGx)
      (wf_sub_eq_rename_head_same _ _ _ _ Hx HA)).
Qed.

Lemma glued_realizing_readback G A M :
  (forall D B i, wf_exp D (typ i) B -> realizing_term glued_term D (typ i) B) ->
  glued_reflection ->
  wf_exp G A M -> realizing_term glued_term G A M ->
  exists W, nbe G M A W /\ wf_exp_eq G A M (nf_to_exp W).
Proof.
  intros Htypes Hreflect HM HR.
  destruct (glued_initial_environment Htypes Hreflect _ (wf_exp_ctx _ _ _ HM)) as (r & Hr & Henv).
  destruct (HR _ _ _ Henv) as (a & m & Ea & EM & HV).
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  eapply value_realizes_sound; try eassumption.
  exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HA (we_id _ _ _ HA)
    (we_id _ _ _ HM) (glued_term_readable _ _ _ _ _ HV)).
Qed.

Lemma readable_substituted_universe G D f i :
  wf_sub G D f -> readable_type G (explicit (typ i) f) (d_univ i).
Proof.
  intros Hf. pose proof (wf_sub_ctx _ _ _ Hf) as [HG HD].
  apply readable_type_convert with (A := typ i) (j := S i).
  - exists (S i). split; [exact (wt_univ _ i HG)|apply type_realizes_universe].
  - exact (wf_type_sub _ _ _ _ _ Hf (wt_univ _ i HD)).
  - exact (we_sym _ _ _ _ (we_typ_sub _ _ _ i Hf)).
Qed.

Lemma glued_realizing_nat D : realizing_term glued_term D (typ 0) nat_type.
Proof.
  intros G f r Hf. pose proof (proj1 Hf) as HF.
  destruct (realizing_type_nat D _ _ _ (realizing_substitution_for_readback _ _ _ _ Hf))
    as (a & m & Ea & Em & HR). inversion Ea; inversion Em; subst.
  exists (d_univ 0),d_nat. split; [constructor|]. split; [constructor|].
  eexists 1, _. split; [exact (sc_universe _ _ _ (Nat.lt_0_succ 0))|].
  eapply universe_candidate_intro with (C := stable_candidate d_nat nat_candidate).
  - apply sc_natural.
  - apply st_nat.
  - apply stable_flat_type; [intros; now split|now apply readable_substituted_nat with (D := D)].
  - exact (readable_substituted_universe _ _ _ 0 HF).
  - exact (wt_sub _ _ _ _ _ HF (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF)))).
  - exact HR.
Qed.

Lemma glued_realizing_universe D i : realizing_term glued_term D (typ (S i)) (typ i).
Proof.
  intros G f r Hf. pose proof (proj1 Hf) as HF.
  destruct (realizing_type_universe D i _ _ _ (realizing_substitution_for_readback _ _ _ _ Hf))
    as (a & m & Ea & Em & HR). inversion Ea; inversion Em; subst.
  exists (d_univ (S i)),(d_univ i). split; [constructor|]. split; [constructor|].
  eexists (S (S i)), _. split; [exact (sc_universe _ _ _ (Nat.lt_succ_diag_r (S i)))|].
  eapply universe_candidate_intro with
    (C := stable_candidate (d_univ i) (universe_candidate (lower_candidates (S i) i) i)).
  - exact (sc_universe _ _ _ (Nat.lt_succ_diag_r i)).
  - exact (type_at_universe (S i) i (Nat.lt_succ_diag_r i)).
  - apply stable_flat_type; [intros; now split|exact (readable_substituted_universe _ _ _ _ HF)].
  - exact (readable_substituted_universe _ _ _ _ HF).
  - exact (wt_sub _ _ _ _ _ HF (wt_univ _ i (proj2 (wf_sub_ctx _ _ _ HF)))).
  - exact HR.
Qed.

Lemma candidate_fibre_fresh L i a C S G A y B E f j z :
  semantic_candidate L i a C -> candidate_reflects a C ->
  wf_exp G (typ j) A -> candidate_type C G A ->
  (forall D g N n, context_weakening D G g -> wf_exp D (explicit A g) N ->
    candidate_term C D (explicit A g) N n ->
    candidate_type (S n) D (explicit B (extend g y N))) ->
  context_weakening E G f -> new E z ->
  candidate_type (S (reflect_at a (root_scope E))) ((z,explicit A f)::E)
    (explicit B (rename_lift f y z)).
Proof.
  intros HC Href HA HCA HF Hw Hz.
  pose proof (context_weakening_sub _ _ _ Hw) as Hf.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) as HC'.
  pose proof (semantic_candidate_reflect_head _ _ _ _ _ _ _ _ HC Href HC' Hz HA') as Harg.
  pose proof (cw_cons _ _ _ _ _ _ Hw Hz HA') as Hwz.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HA') HA') as HEz.
  pose proof (wt_var _ _ _ HEz (lookup_here z (explicit A f) E)) as Hvar.
  pose proof (wf_type_sub _ _ _ _ _ (context_weakening_sub _ _ _ Hwz) HA) as Hargty.
  pose proof (wf_type_comp _ _ _ _ _ _ _ (ws_weaken _ _ _ HEz) Hf HA) as HE.
  pose proof (wf_exp_conv _ _ _ _ _ Hvar Hargty (we_sym _ _ _ _ HE)) as Hvar'.
  pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC Harg Hargty
    (we_sym _ _ _ _ HE) (exp_eq_refl _ _ _ Hvar')) as Harg'.
  exact (HF _ _ _ _ Hwz Hvar' Harg').
Qed.

Lemma neutral_pair_projection_related k :
  neutral_relation k k ->
  neutral_relation (d_fst k) (d_fst k) /\ neutral_relation (d_snd k) (d_snd k).
Proof.
  intros Hk. split; intros G; destruct (Hk G) as (K & RK & RK');
    [exists (ne_fst K)|exists (ne_snd K)]; split; now constructor.
Qed.

Lemma pair_candidate_reflect L i a r x B C S R V :
  type_at i (d_sigma a r x B) (d_sigma a r x B) V ->
  type_at i a a R -> semantic_candidate L i a C -> candidate_reflects a C ->
  (forall n, R n n -> exists b T, eval_exp B ((x,n)::r) b /\
    semantic_candidate L i b T /\ candidates_equivalent T (S n) /\ candidate_reflects b T) ->
  candidate_reflects (d_sigma a r x B) (stable_candidate (d_sigma a r x B) (pair_candidate a r x B C S)).
Proof.
  intros HT HR HC Hreflect HF.
  apply (stable_candidate_reflect _ _ _ _ HT).
  intros G A M k HGA HM Hne Hk.
  destruct (stable_candidate_type_here _ _ _ _ HGA) as
    (Hread & U & y & D & j & Hy & HU & HD & Esigma & HCU & HCD).
  pose proof (wt_sigma _ _ _ _ _ Hy HU HD) as HSigma.
  pose proof (wf_exp_conv _ _ _ _ _ HM HSigma Esigma) as HMP.
  pose proof (neutral_realizes_subtyp _ _ _ _ _ _ Hne HSigma (wst_eq _ _ _ _ HSigma Esigma)) as HneP.
  destruct (neutral_pair_projection_related _ Hk) as [Hkf Hks].
  set (u := d_neut a (d_fst k)).
  assert (Hproj : forall E f, context_weakening E G f ->
    let z := fresh (root_scope E) in
    let W := explicit D (rename_lift f y z) in
    let U' := explicit U f in
    let M' := explicit M f in
    candidate_term C E U' (fst_tm M') u /\
    exists b T, eval_exp B ((x,u)::r) b /\ semantic_candidate L i b T /\
      candidates_equivalent T (S u) /\
      candidate_term T E (inst W z (fst_tm M')) (snd_tm M') (d_neut b (d_snd k))).
  { intros E f Hw. cbv zeta.
    pose proof (fresh_new E) as Hz. set (z := fresh (root_scope E)) in Hz.
    pose proof (context_weakening_sub _ _ _ Hw) as Hf.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hy Hf HU) as HL.
    pose proof (wf_type_sub _ _ _ _ _ Hf HU) as HU'.
    pose proof (wf_type_sub _ _ _ _ _ HL HD) as HD'.
    pose proof (wt_sigma _ _ _ _ _ Hz HU' HD') as HP'.
    pose proof (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hy Hf HU HD) as HE.
    pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HMP) HP' HE) as HM'.
    pose proof (neutral_realizes_subtyp _ _ _ _ _ _
      (neutral_realizes_weaken _ _ _ _ _ _ HMP Hw HneP) HP' (wst_eq _ _ _ _ HP' HE)) as Hne'.
    pose proof (wt_fst _ _ _ _ _ _ Hz HU' HD' HM') as Hfst.
    pose proof (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCU Hw) as HCU'.
    pose proof (Hreflect _ _ _ _ HCU' Hfst
      (neutral_realizes_fst _ _ _ _ _ _ _ Hz HU' HD' HM' Hne') Hkf) as Hrf.
    split; [exact Hrf|].
    pose proof (semantic_inhabitant_relation _ _ _ _ HR
      (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ Hrf)) as Huu.
    destruct (HF _ Huu) as (b & T & Eb & HCb & HTeq & Hrb).
    pose proof (proj2 (proj1 HTeq _ _) (HCD _ _ _ _ Hw Hfst Hrf)) as HCT.
    pose proof (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hy Hf HU HD Hfst) as ET.
    pose proof (wf_type_inst _ _ _ _ _ _ _ Hz HU' HD' Hfst) as HT'.
    exists b,T. split; [exact Eb|]. split; [exact HCb|]. split; [exact HTeq|].
    exact (Hrb _ _ _ _ (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HCb HCT HT' (we_sym _ _ _ _ ET))
      (wt_snd _ _ _ _ _ _ Hz HU' HD' HM')
      (neutral_realizes_snd _ _ _ _ _ _ _ Hz HU' HD' HM' Hne') Hks). }
  assert (HQ : value_realizes G A (d_sigma a r x B) M (d_neut (d_sigma a r x B) k)).
  { intros E f Hw.
    destruct (Hproj _ _ Hw) as (Hrf & b & T & Eb & HCb & HTeq & Hrs).
    set (z := fresh (root_scope E)) in *.
    pose proof (fresh_new E) as Hz.
    pose proof (context_weakening_sub _ _ _ Hw) as Hf.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hy Hf HU) as HL.
    pose proof (wf_type_sub _ _ _ _ _ Hf HU) as HU'.
    pose proof (wf_type_sub _ _ _ _ _ HL HD) as HD'.
    pose proof (wt_sigma _ _ _ _ _ Hz HU' HD') as HP'.
    pose proof (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hy Hf HU HD) as HE.
    pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HMP) HP' HE) as HM'.
    pose proof (wt_fst _ _ _ _ _ _ Hz HU' HD' HM') as Hfst.
    pose proof (wt_snd _ _ _ _ _ _ Hz HU' HD' HM') as Hsnd.
    destruct (semantic_candidate_type_readable _ _ _ _ HC _ _
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCU Hw)) as (l & HUl & HRU).
    destruct (type_realizes_here _ _ _ _ HUl HRU) as (WU & RU & EU).
    assert (Hnn : R (reflect_at a (root_scope E)) (reflect_at a (root_scope E))) by
      exact (proj2 (proj2 (type_at_readback _ _ _ _ HR)) _ _ (neutral_var_related (length (root_scope E)))).
    destruct (HF _ Hnn) as (c & Q & Ec & HQc & HEq & _).
    pose proof (candidate_fibre_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hreflect HU HCU HCD Hw Hz) as HCf.
    destruct (semantic_candidate_type_readable _ _ _ _ HQc _ _ (proj2 (proj1 HEq _ _) HCf)) as (p & HDp & HRD).
    destruct (type_realizes_here _ _ _ _ HDp HRD) as (WD & RD & ED).
    destruct (value_realizes_here _ _ _ _ _ Hfst
      (proj2 (semantic_candidate_term_readable _ _ _ _ HC _ _ _ _ Hrf))) as (Wf & Rf & Ef).
    destruct (value_realizes_here _ _ _ _ _ Hsnd
      (proj2 (semantic_candidate_term_readable _ _ _ _ HCb _ _ _ _ Hrs))) as (Ws & Rs & Es).
    exists (nf_pair Wf WU Ws z WD). split.
    - exact (rn_sigma _ _ _ _ _ _ _ _ _ _ _ _ _ _ RU Ec RD
        (ef_neut a r x B k) (es_neut a r x B k b Eb) Eb Rf Rs).
    - destruct Hread as (q & HA & HRA).
      pose proof (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) Esigma) as HS.
      pose proof (wf_type_cumul _ _ _ _ (wf_type_sub _ _ _ _ _ Hf HA) (Nat.le_max_l q j)) as HA'.
      assert (HE' : wf_exp_eq E (typ (Nat.max q j)) (explicit A f)
        (sigma (explicit U f) z (explicit D (rename_lift f y z)))).
      { apply wf_type_eq_cumul with (i := j); [eauto using we_trans|apply Nat.le_max_r]. }
      simpl. eapply wf_exp_eq_conv; [|exact HA'|exact (we_sym _ _ _ _ HE')].
      eapply we_trans; [exact (we_sigma_eta _ _ _ _ _ _ Hz HU' HD' HM')|].
      eapply we_pair with (i := Nat.max l p); [exact Hz| | | |exact Ef|exact Es].
      + exact (wf_type_cumul _ _ _ _ HUl (Nat.le_max_l l p)).
      + exact (wf_type_eq_cumul _ _ _ _ _ EU (Nat.le_max_l l p)).
      + exact (wf_type_eq_cumul _ _ _ _ _ ED (Nat.le_max_r l p)). }
  split; [exact HQ|].
  split; [exact Hread|]. split; [exists U,y,D,j; repeat split; assumption|].
  split; [exact HM|]. split; [exact HQ|].
  split.
  - exists i,V. split; [exact HT|now apply (proj2 (proj2 (type_at_readback _ _ _ _ HT)))].
  - exists U,y,D,j. repeat split; try assumption.
    intros E f Hw.
    destruct (Hproj _ _ Hw) as (Hrf & b & T & Eb & HCb & HTeq & Hrs).
    pose proof (fresh_new E) as Hz.
    pose proof (context_weakening_sub _ _ _ Hw) as Hf.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hy Hf HU) as HL.
    pose proof (wf_type_sub _ _ _ _ _ Hf HU) as HA'.
    pose proof (wf_type_sub _ _ _ _ _ HL HD) as HB'.
    pose proof (wt_sigma _ _ _ _ _ Hz HA' HB') as HP'.
    pose proof (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hy Hf HU HD) as HE.
    pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hf HMP) HP' HE) as HM'.
    pose proof (wt_fst _ _ _ _ _ _ Hz HA' HB' HM') as Hfst.
    pose proof (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hy Hf HU HD Hfst) as ET.
    pose proof (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hy Hf HU Hfst) HD) as HT'.
    pose proof (wf_exp_conv _ _ _ _ _ (wt_snd _ _ _ _ _ _ Hz HA' HB' HM') HT' ET) as Hsnd.
    exists u,(d_neut b (d_snd k)). split; [apply ef_neut|]. split; [now apply es_neut|].
    split; [exact Hrf|]. apply (proj2 HTeq).
    exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HCb Hrs HT' ET
      (exp_eq_refl _ _ _ Hsnd)).
Qed.

Lemma universe_candidate_reflect L j :
  (forall n, L (d_neut (d_univ j) n)
    (stable_candidate (d_neut (d_univ j) n) (neutral_candidate (d_neut (d_univ j) n)))) ->
  candidate_reflects (d_univ j) (stable_candidate (d_univ j) (universe_candidate L j)).
Proof.
  intros HL.
  pose proof (type_at_universe (S j) j (Nat.lt_succ_diag_r j)) as HT.
  apply (stable_candidate_reflect _ _ _ _ HT).
  intros G A M n [HA _] HM Hne Hn.
  pose proof (neutral_realizes_value_without_eta G A (d_univ j) (d_univ j) (d_univ j)
    M n _ _ HT I Hne) as HR.
  split; [exact HR|].
  split; [exact HA|]. split; [exact I|]. split; [exact HM|]. split; [exact HR|].
  split.
  - exists (S j), (lower_universes (S j) j). split; [exact HT|].
    now apply (proj2 (proj2 (type_at_readback _ _ _ _ HT))).
  - set (a := d_neut (d_univ j) n).
    exists (stable_candidate a (neutral_candidate a)). split; [apply HL|].
    destruct (readable_universe_conversion _ _ _ HA) as (k & EQ).
    pose proof (wf_type_cumul _ _ _ _ (wt_univ _ j (wf_exp_ctx _ _ _ HM)) (Nat.le_max_r k (S j))) as HU.
    pose proof (wf_type_eq_cumul _ _ _ _ _ EQ (Nat.le_max_l k (S j))) as EQ'.
    pose proof (wf_exp_conv _ _ _ _ _ HM HU EQ') as HM'.
    pose proof (value_realizes_subtyp _ _ _ _ _ _ _ HR HU (wst_eq _ _ _ _ HU EQ')) as HR'.
    apply stable_flat_type; [intros; now split|].
    exists j. split; [exact HM'|now apply value_realizes_type].
Qed.

Lemma self_type_of_family i R S B x r n b :
  semantic_family (lower_universes i) i (fun m v => eval_exp B ((x,m)::r) v)
    (fun m v => eval_exp B ((x,m)::r) v) R S ->
  R n n -> eval_exp B ((x,n)::r) b -> exists T, type_at i b b T.
Proof.
  intros HF Hn Eb.
  destruct (HF _ _ Hn) as (b' & b'' & T & Eb' & Eb'' & HT & _).
  assert (b' = b) by eauto using eval_exp_unique. subst b'.
  assert (b'' = b) by eauto using eval_exp_unique. subst b''.
  now exists T.
Qed.

Lemma semantic_candidate_reflect L i :
  (forall j, j < i -> forall n, L j (d_neut (d_univ j) n)
    (stable_candidate (d_neut (d_univ j) n) (neutral_candidate (d_neut (d_univ j) n)))) ->
  forall a C, semantic_candidate L i a C -> (exists R, type_at i a a R) -> candidate_reflects a C.
Proof.
  intro HL. fix IH 3.
  intros a C HC (V & HV).
  destruct HC as [j Hj| |a n|a r x B C S R HR HD HF|a r x B C S R HR HD HF|a u v C HD].
  - apply universe_candidate_reflect. now apply HL.
  - exact natural_candidate_reflect.
  - apply (neutral_candidate_reflect i). inversion HV; subst; assumption.
  - eapply function_candidate_reflect; [exact HV|exact HR|exact HD|exact (IH _ _ HD (ex_intro _ R HR))|].
    intros n Hn. destruct (HF _ Hn) as (b & T & Eb & HT & EQ).
    exists b,T. split; [exact Eb|]. split; [exact HT|]. split; [exact EQ|].
    apply (IH _ _ HT).
    destruct (type_at_pi_inv _ _ _ _ _ _ _ _ _ _ HV) as (R' & S' & _ & HR' & HF').
    exact (self_type_of_family _ _ _ _ _ _ _ _ HF'
      (proj1 (type_at_same_left _ _ _ _ _ _ _ HR HR' _ _) Hn) Eb).
  - eapply pair_candidate_reflect; [exact HV|exact HR|exact HD|exact (IH _ _ HD (ex_intro _ R HR))|].
    intros n Hn. destruct (HF _ Hn) as (b & T & Eb & HT & EQ).
    exists b,T. split; [exact Eb|]. split; [exact HT|]. split; [exact EQ|].
    apply (IH _ _ HT).
    destruct (type_at_sigma_inv _ _ _ _ _ _ _ _ _ _ HV) as (R' & S' & _ & HR' & HF').
    exact (self_type_of_family _ _ _ _ _ _ _ _ HF'
      (proj1 (type_at_same_left _ _ _ _ _ _ _ HR HR' _ _) Hn) Eb).
  - exact (identity_candidate_reflect _ _ _ _ _ _ HV).
Qed.

Lemma all_glued_types_reflect : glued_reflection.
Proof.
  intros G A a M n (i & C & HC & HCT) (j & R & HR) HM Hne Hn.
  set (k := Nat.max i j).
  destruct (type_at_cumul j k _ _ _ (Nat.le_max_r i j) HR) as (T & HT & _).
  destruct (semantic_candidate_exists (lower_candidates k) k _ _ _ HT) as (D & HD).
  pose proof (candidates_at_levels_equivalent _ _ _ _ _ HC HD) as EQ.
  exists k,D. split; [exact HD|].
  eapply semantic_candidate_reflect; [|exact HD|eauto| |exact HM|exact Hne|exact Hn].
  - intros l Hl n'. apply lower_candidates_spec; [exact Hl|apply sc_neutral].
  - exact (proj1 (proj1 EQ _ _) HCT).
Qed.

Definition candidates_related (R : value_relation) C C' :=
  (forall G A, candidate_type C G A <-> candidate_type C' G A) /\
  (forall G A M m m', R m m' -> (candidate_term C G A M m <-> candidate_term C' G A M m')).

Lemma candidates_related_sym R C C' :
  partial_equivalence R -> candidates_related R C C' -> candidates_related R C' C.
Proof.
  intros HP [HT HM]. split.
  - intros. symmetry. apply HT.
  - intros G A M m m' H. symmetry. apply HM. exact (value_sym _ HP _ _ H).
Qed.

Lemma candidates_related_reindex R S C C' :
  (forall m m', S m m' -> R m m') -> candidates_related R C C' -> candidates_related S C C'.
Proof.
  intros HE [HT HM]. split; [exact HT|]. intros. apply HM. now apply HE.
Qed.

Lemma candidates_related_equivalence R C C' D D' :
  candidates_equivalent C D -> candidates_equivalent C' D' ->
  candidates_related R C C' -> candidates_related R D D'.
Proof.
  intros [HT HM] [HT' HM'] [Htype Hterm].
  split.
  - intros G A. rewrite <- HT, <- HT'. apply Htype.
  - intros G A M m m' H. rewrite <- HM, <- HM'. now apply Hterm.
Qed.

Lemma readable_type_related G A a b i R :
  type_at i a b R -> readable_type G A a -> readable_type G A b.
Proof.
  intros HT (j & HA & HR). exists j. split; [exact HA|].
  intros D f Hw.
  destruct (HR _ _ Hw) as (W & RW & EW).
  destruct (proj1 (type_at_readback _ _ _ _ HT) (root_scope D)) as (W' & R1 & R2).
  assert (W = W') by (eapply (proj2 (proj2 readback_unique)); eassumption). subst W'.
  exists W. auto.
Qed.

Lemma type_at_self_right i a b R : type_at i a b R -> exists S, type_at i b b S.
Proof.
  intros HT. destruct (type_at_type_swap _ _ _ _ HT) as (T & HT' & _).
  exact (type_at_self_left _ _ _ _ HT').
Qed.

Lemma related_semantic_inhabitant_right i a b R m m' :
  type_at i a b R -> R m m' -> inhabits_semantic_type b m'.
Proof.
  intros HT Hm. destruct (type_at_self_right _ _ _ _ HT) as (S & HS).
  exists i,S. split; [exact HS|].
  apply (type_at_same_right _ _ _ _ _ _ _ HT HS).
  exact (value_refl_r _ _ _ (type_at_value_per _ _ _ _ HT) Hm).
Qed.

Lemma stable_type_related a b C C' i R :
  type_at i a b R ->
  (forall G A, candidate_type C G A -> candidate_type C' G A) ->
  forall G A, stable_type a C G A -> stable_type b C' G A.
Proof.
  intros HT HC G A [HR HP]. split; [exact (readable_type_related _ _ _ _ _ _ HT HR)|].
  intros. apply HC. eauto.
Qed.

Lemma stable_term_related a b C C' i R :
  type_at i a b R -> candidates_related R C C' ->
  forall G A M m m', R m m' -> stable_term a C G A M m -> stable_term b C' G A M m'.
Proof.
  intros HT [HC HE] G A M m m' Hm [HGC [HR [HP Hlocal]]].
  split; [exact (stable_type_related _ _ _ _ _ _ HT (fun _ _ H => proj1 (HC _ _) H) _ _ HGC)|].
  split; [exact (value_realizes_equivalent _ _ _ _ _ _ _ _ _ HT Hm HR)|].
  split; [exact (related_semantic_inhabitant_right _ _ _ _ _ _ HT Hm)|].
  intros D f B N j Hw HB EQ HN EN.
  exact (proj1 (HE _ _ _ _ _ Hm) (Hlocal D f B N j Hw HB EQ HN EN)).
Qed.

Lemma stable_candidates_related a b C C' i R :
  type_at i a b R -> candidates_related R C C' ->
  candidates_related R (stable_candidate a C) (stable_candidate b C').
Proof.
  intros HT H.
  destruct (type_at_type_swap _ _ _ _ HT) as (S & HS & HRS).
  pose proof (type_at_value_per _ _ _ _ HT) as HP.
  pose proof (candidates_related_sym _ _ _ HP H) as Hrev.
  assert (HSrev : candidates_related S C' C).
  { eapply candidates_related_reindex; [|exact Hrev]. intros; now apply HRS. }
  split.
  - intros G A. split.
    + exact (stable_type_related _ _ _ _ _ _ HT (fun G A => proj1 (proj1 H G A)) G A).
    + exact (stable_type_related _ _ _ _ _ _ HS (fun G A => proj1 (proj1 HSrev G A)) G A).
  - intros G A M m m' HH. split.
    + exact (stable_term_related _ _ _ _ _ _ HT H _ _ _ _ _ HH).
    + exact (stable_term_related _ _ _ _ _ _ HS HSrev _ _ _ _ _
        (proj1 (HRS _ _) (value_sym _ HP _ _ HH))).
Qed.

Lemma neutral_realizes_related G A M n n' :
  neutral_relation n n' -> neutral_realizes G A M n -> neutral_realizes G A M n'.
Proof.
  intros H HR D f Hw.
  destruct (HR _ _ Hw) as (N & RN & HN).
  destruct (H (root_scope D)) as (N' & RN' & RN'').
  assert (N = N') by (eapply (proj1 (proj2 readback_unique)); eassumption). subst N'.
  exists N. auto.
Qed.

Lemma natural_realizes_related G M m m' :
  natural_values m m' -> natural_realizes G M m -> natural_realizes G M m'.
Proof.
  intro H. revert M. induction H as [|m m' H IH|m m' H]; intros M HM.
  - exact HM.
  - inversion HM; subst. eapply nr_succ; [eassumption|eassumption|].
    apply IH. assumption.
  - destruct H as (a & a' & n & n' & -> & -> & Hn).
    inversion HM; subst. eapply nr_neutral; [eassumption|].
    eapply neutral_realizes_related; eassumption.
Qed.

Lemma quotation_candidates_related a b T T' E E' i R :
  type_at i a b R ->
  (forall G A, T G A <-> T' G A) ->
  (forall G A M m m', R m m' -> (E G A M m <-> E' G A M m')) ->
  candidates_related R (quotation_candidate_at a T E) (quotation_candidate_at b T' E').
Proof.
  intros HT Htype Hterm.
  destruct (type_at_type_swap _ _ _ _ HT) as (S & HS & HRS).
  pose proof (type_at_value_per _ _ _ _ HT) as HP.
  split.
  - intros G A. split; intros [HR HH].
    + exact (conj (readable_type_related _ _ _ _ _ _ HT HR) (proj1 (Htype _ _) HH)).
    + exact (conj (readable_type_related _ _ _ _ _ _ HS HR) (proj2 (Htype _ _) HH)).
  - intros G A M m m' HH. split; intros (HR & Hshape & HM & HV & HI & HE).
    + split; [exact (readable_type_related _ _ _ _ _ _ HT HR)|].
      split; [exact (proj1 (Htype _ _) Hshape)|]. split; [exact HM|].
      split; [exact (value_realizes_equivalent _ _ _ _ _ _ _ _ _ HT HH HV)|].
      split; [exact (related_semantic_inhabitant_right _ _ _ _ _ _ HT HH)|exact (proj1 (Hterm _ _ _ _ _ HH) HE)].
    + pose proof (proj1 (HRS _ _) (value_sym _ HP _ _ HH)) as HH'.
      split; [exact (readable_type_related _ _ _ _ _ _ HS HR)|].
      split; [exact (proj2 (Htype _ _) Hshape)|]. split; [exact HM|].
      split; [exact (value_realizes_equivalent _ _ _ _ _ _ _ _ _ HS HH' HV)|].
      split; [exact (related_semantic_inhabitant_right _ _ _ _ _ _ HS HH')|exact (proj2 (Hterm _ _ _ _ _ HH) HE)].
Qed.

Definition reverse_values (R : value_relation) : value_relation := fun v u => R u v.

Definition reverse_fibre (S : domain -> domain -> value_relation) :=
  fun n m => reverse_values (S m n).

Lemma candidates_related_flip R C C' :
  candidates_related R C C' -> candidates_related (reverse_values R) C' C.
Proof.
  intros [HT HM]. split; intros; symmetry; auto.
Qed.

Definition candidates_inhabit (R : value_relation) C :=
  forall G A M n, candidate_term C G A M n -> R n n.

Definition candidate_fibres_related (R : value_relation) V S S' :=
  forall n n', R n n' -> candidates_related (V n n') (S n) (S' n').

Lemma candidate_fibres_related_flip R V S S' :
  candidate_fibres_related R V S S' ->
  candidate_fibres_related (reverse_values R) (reverse_fibre V) S' S.
Proof.
  intros H n n' Hn. exact (candidates_related_flip _ _ _ (H _ _ Hn)).
Qed.

Lemma dependent_view_related_forward make C C' S S' R V :
  candidates_related R C C' -> candidates_inhabit R C' ->
  candidate_fibres_related R V S S' ->
  forall G A, dependent_type_view make C S G A -> dependent_type_view make C' S' G A.
Proof.
  intros [HT HM] HP HF G A (U & y & D & i & Hy & HU & HD & HE & HCU & HCD).
  exists U,y,D,i. repeat split; try assumption.
  - now apply HT.
  - intros E f N n Hw HN HCN.
    pose proof (HP _ _ _ _ HCN) as Hn.
    apply (proj1 (HF _ _ Hn)).
    exact (HCD _ _ _ _ Hw HN (proj2 (HM _ _ _ _ _ Hn) HCN)).
Qed.

Lemma dependent_views_related make C C' S S' R V :
  candidates_related R C C' -> candidates_inhabit R C -> candidates_inhabit R C' ->
  candidate_fibres_related R V S S' ->
  forall G A, dependent_type_view make C S G A <-> dependent_type_view make C' S' G A.
Proof.
  intros HR HP HP' HF G A. split.
  - exact (dependent_view_related_forward _ _ _ _ _ _ _ HR HP' HF G A).
  - exact (dependent_view_related_forward _ _ _ _ _ _ _
      (candidates_related_flip _ _ _ HR) HP (candidate_fibres_related_flip _ _ _ _ HF) G A).
Qed.

Lemma function_view_related_forward C C' S S' R V :
  candidates_related R C C' -> candidates_inhabit R C' ->
  candidate_fibres_related R V S S' ->
  forall G A M m m', function_values R V m m' ->
  function_term_view C S G A M m -> function_term_view C' S' G A M m'.
Proof.
  intros [HT HM] HP HF G A M m m' Hfun (U & y & D & i & Hy & HU & HD & HE & HCU & Happ).
  exists U,y,D,i. repeat split; try assumption.
  - now apply HT.
  - intros E f N n Hw HN HCN.
    pose proof (HP _ _ _ _ HCN) as Hn.
    destruct (Happ _ _ _ _ Hw HN (proj2 (HM _ _ _ _ _ Hn) HCN)) as (v & Ev & HCv).
    destruct (Hfun _ _ Hn) as (w & v' & Ew & Ev' & Hr).
    assert (w = v) by eauto using eval_app_unique. subst w.
    exists v'. split; [exact Ev'|].
    exact (proj1 (proj2 (HF _ _ Hn) _ _ _ _ _ Hr) HCv).
Qed.

Lemma function_values_flip R V m m' :
  function_values R V m m' -> function_values (reverse_values R) (reverse_fibre V) m' m.
Proof.
  intros H n n' Hn. destruct (H _ _ Hn) as (v & v' & Ev & Ev' & Hr).
  exists v',v. split; [exact Ev'|]. split; [exact Ev|exact Hr].
Qed.

Lemma pair_view_related_forward C C' S S' R V :
  candidates_related R C C' -> candidate_fibres_related R V S S' ->
  forall G A M m m', pair_values R V m m' ->
  pair_term_view C S G A M m -> pair_term_view C' S' G A M m'.
Proof.
  intros [HT HM] HF G A M m m' (u & u' & v & v' & Eu & Eu' & Hu & Ev & Ev' & Hv)
    (U & y & D & i & Hy & HU & HD & HE & HCU & Hproj).
  exists U,y,D,i. repeat split; try assumption.
  - now apply HT.
  - intros E f Hw.
    destruct (Hproj _ _ Hw) as (w & z & Ew & Ez & HCw & HCz).
    assert (w = u) by eauto using eval_fst_unique. subst w.
    assert (z = v) by eauto using eval_snd_unique. subst z.
    exists u',v'. split; [exact Eu'|]. split; [exact Ev'|]. split.
    + exact (proj1 (HM _ _ _ _ _ Hu) HCw).
    + exact (proj1 (proj2 (HF _ _ Hu) _ _ _ _ _ Hv) HCz).
Qed.

Lemma pair_values_flip R V m m' :
  pair_values R V m m' -> pair_values (reverse_values R) (reverse_fibre V) m' m.
Proof.
  intros (u & u' & v & v' & Eu & Eu' & Hu & Ev & Ev' & Hv).
  exists u',u,v',v. repeat split; assumption.
Qed.

Lemma identity_view_related_forward C C' R u u' v v' :
  candidates_related R C C' -> R u u' -> R v v' ->
  forall G A, identity_type_view C u v G A -> identity_type_view C' u' v' G A.
Proof.
  intros [HT HM] Hu Hv G A (U & M & N & i & HU & HM' & HN & HE & HCU & HCM & HCN).
  exists U,M,N,i. repeat split; try assumption.
  - now apply HT.
  - exact (proj1 (HM _ _ _ _ _ Hu) HCM).
  - exact (proj1 (HM _ _ _ _ _ Hv) HCN).
Qed.

Lemma identity_term_view_related_forward C C' R u u' v v' :
  candidates_related R C C' -> forall G A M m m', equality_values R u v u' v' m m' ->
  identity_term_view C G A M m -> identity_term_view C' G A M m'.
Proof.
  intros [_ HT] G A M m m' H Hshape.
  destruct H as [v0 v0' Hv _ _ _ _ |m m' Hne].
  - destruct Hshape as [(b & n & En & _)|(B & N & k & i & HB & HN & HC & Ek & HE)].
    + discriminate.
    + inversion Ek; subst. right. exists B,N,v0',i. repeat split; try assumption.
      exact (proj1 (HT _ _ _ _ _ Hv) HC).
  - destruct Hne as (a & a' & n & n' & -> & -> & Hn).
    destruct Hshape as [(b & k & Ek & HR)|(B & N & k & i & _ & _ & _ & Ek & _)].
    + inversion Ek; subst. left. exists a',n'. split; [reflexivity|].
      exact (neutral_realizes_related _ _ _ _ _ Hn HR).
    + discriminate.
Qed.

Lemma equality_values_flip R u v u' v' m m' :
  equality_values R u v u' v' m m' ->
  equality_values (reverse_values R) u' v' u v m' m.
Proof.
  intro H. destruct H.
  - apply ev_refl; assumption.
  - apply ev_neut. destruct H as (a & a' & n & n' & -> & -> & Hn).
    apply neutral_value_intro. now apply neutral_relation_sym.
Qed.

Lemma function_candidates_related a a' r r' x x' B B' C C' S S' R V i :
  type_at i (d_pi a r x B) (d_pi a' r' x' B') (function_values R V) ->
  candidates_related R C C' -> candidates_inhabit R C -> candidates_inhabit R C' ->
  candidate_fibres_related R V S S' ->
  candidates_related (function_values R V) (function_candidate a r x B C S)
    (function_candidate a' r' x' B' C' S').
Proof.
  intros HT HR HP HP' HF. apply quotation_candidates_related with (i := i); [exact HT| |].
  - exact (dependent_views_related pi _ _ _ _ _ _ HR HP HP' HF).
  - intros G A M m m' Hm. split.
    + exact (function_view_related_forward _ _ _ _ _ _ HR HP' HF G A M m m' Hm).
    + exact (function_view_related_forward _ _ _ _ _ _ (candidates_related_flip _ _ _ HR)
        HP (candidate_fibres_related_flip _ _ _ _ HF) G A M m' m (function_values_flip _ _ _ _ Hm)).
Qed.

Lemma pair_candidates_related a a' r r' x x' B B' C C' S S' R V i :
  type_at i (d_sigma a r x B) (d_sigma a' r' x' B') (pair_values R V) ->
  candidates_related R C C' -> candidates_inhabit R C -> candidates_inhabit R C' ->
  candidate_fibres_related R V S S' ->
  candidates_related (pair_values R V) (pair_candidate a r x B C S) (pair_candidate a' r' x' B' C' S').
Proof.
  intros HT HR HP HP' HF. apply quotation_candidates_related with (i := i); [exact HT| |].
  - exact (dependent_views_related sigma _ _ _ _ _ _ HR HP HP' HF).
  - intros G A M m m' Hm. split.
    + exact (pair_view_related_forward _ _ _ _ _ _ HR HF G A M m m' Hm).
    + exact (pair_view_related_forward _ _ _ _ _ _ (candidates_related_flip _ _ _ HR)
        (candidate_fibres_related_flip _ _ _ _ HF) G A M m' m (pair_values_flip _ _ _ _ Hm)).
Qed.

Lemma identity_candidates_related a a' u v u' v' C C' R i :
  type_at i (d_eq a u v) (d_eq a' u' v') (equality_values R u v u' v') ->
  candidates_related R C C' -> R u u' -> R v v' ->
  candidates_related (equality_values R u v u' v') (identity_candidate a u v C) (identity_candidate a' u' v' C').
Proof.
  intros HT HC Hu Hv. apply quotation_candidates_related with (i := i); [exact HT| |].
  - intros G A. split.
    + exact (identity_view_related_forward _ _ _ _ _ _ _ HC Hu Hv G A).
    + exact (identity_view_related_forward _ _ _ _ _ _ _ (candidates_related_flip _ _ _ HC) Hu Hv G A).
  - intros G A M m m' Hm. split.
    + exact (identity_term_view_related_forward _ _ _ _ _ _ _ HC G A M m m' Hm).
    + exact (identity_term_view_related_forward _ _ _ _ _ _ _ (candidates_related_flip _ _ _ HC)
        G A M m' m (equality_values_flip _ _ _ _ _ _ _ Hm)).
Qed.

Lemma candidate_inhabits_left L i j a b C R :
  semantic_candidate L i a C -> type_at j a b R -> candidates_inhabit R C.
Proof.
  intros HC HT G A M n H.
  destruct (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ H) as (k & S & HS & Hn).
  exact (proj1 (type_at_same_left _ _ _ _ _ _ _ HS HT _ _) Hn).
Qed.

Lemma candidate_inhabits_right L i j a b C R :
  semantic_candidate L i b C -> type_at j a b R -> candidates_inhabit R C.
Proof.
  intros HC HT G A M n H.
  destruct (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ H) as (k & S & HS & Hn).
  exact (proj1 (type_at_same_right _ _ _ _ _ _ _ HS HT _ _) Hn).
Qed.

Definition lower_types_related
    (L K : nat -> domain -> quotation_candidate -> Prop) i j :=
  forall k a b R, k < i -> k < j -> type_at k a b R ->
    forall G M, (exists C, L k a C /\ candidate_type C G M) <->
      (exists C, K k b C /\ candidate_type C G M).

Lemma semantic_candidates_related L K i j t :
  lower_types_related L K i j ->
  forall a b R, type_at t a b R -> forall C C',
    semantic_candidate L i a C -> semantic_candidate K j b C' -> candidates_related R C C'.
Proof.
  intro Hlower. unfold type_at. fix IH 4.
  intros a b R HR C C' HC HC'.
  destruct HR as
    [k Hk| |a a' n n' Hn|a a' r r' x x' B B' R S HR HF
     |a a' r r' x x' B B' R S HR HF|a a' u v u' v' R HR Hu Hv].
  - inversion HC as [? Hki| | | | |]; subst.
    inversion HC' as [? Hkj| | | | |]; subst.
    pose proof (type_at_universe _ _ Hk) as HT.
    apply (stable_candidates_related _ _ _ _ _ _ HT).
    apply quotation_candidates_related with (i := t); [exact HT|intros; reflexivity|].
    intros G A M m m' Hm.
    destruct (proj1 (lower_universes_spec _ _ _ _ Hk) Hm) as (Q & HQ).
    exact (Hlower _ _ _ _ Hki Hkj HQ G M).
  - inversion HC; inversion HC'; subst.
    pose proof (st_nat (lower_universes t) t) as HT.
    apply (stable_candidates_related _ _ _ _ _ _ HT).
    apply quotation_candidates_related with (i := t); [exact HT|intros; reflexivity|].
    intros G A M m m' Hm. split.
    + exact (natural_realizes_related _ _ _ _ Hm).
    + exact (natural_realizes_related _ _ _ _ (value_sym _ natural_values_per _ _ Hm)).
  - inversion HC; inversion HC'; subst.
    pose proof (st_neut (lower_universes t) t a a' n n' Hn) as HT.
    apply (stable_candidates_related _ _ _ _ _ _ HT).
    apply quotation_candidates_related with (i := t); [exact HT|intros; reflexivity|intros; reflexivity].
  - inversion HC as [| | |? ? ? ? C0 S0 R0 HT0 HC0 HF0| |]; subst.
    inversion HC' as [| | |? ? ? ? C1 S1 R1 HT1 HC1 HF1| |]; subst.
    pose proof (st_pi (lower_universes t) t _ _ _ _ _ _ _ _ _ _ HR HF) as HT.
    apply (stable_candidates_related _ _ _ _ _ _ HT).
    eapply function_candidates_related; [exact HT|exact (IH _ _ _ HR _ _ HC0 HC1)| | |].
    + exact (candidate_inhabits_left _ _ _ _ _ _ _ HC0 HR).
    + exact (candidate_inhabits_right _ _ _ _ _ _ _ HC1 HR).
    + intros n n' Hm. pose proof (type_at_value_per _ _ _ _ HR) as HP.
      pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HR HT0 _ _) (value_refl_l _ _ _ HP Hm)) as H0.
      pose proof (proj1 (type_at_same_right _ _ _ _ _ _ _ HR HT1 _ _) (value_refl_r _ _ _ HP Hm)) as H1.
      destruct (HF _ _ Hm) as (b & b' & T & Eb & Eb' & HTb & EQ).
      destruct (HF0 _ H0) as (b0 & W0 & Eb0 & HW0 & EQ0).
      destruct (HF1 _ H1) as (b1 & W1 & Eb1 & HW1 & EQ1).
      assert (b0 = b) by eauto using eval_exp_unique. subst b0.
      assert (b1 = b') by eauto using eval_exp_unique. subst b1.
      exact (candidates_related_reindex T (S n n') _ _ (fun p q => proj2 (EQ p q))
        (candidates_related_equivalence _ _ _ _ _ EQ0 EQ1 (IH _ _ _ HTb _ _ HW0 HW1))).
  - inversion HC as [| | | |? ? ? ? C0 S0 R0 HT0 HC0 HF0|]; subst.
    inversion HC' as [| | | |? ? ? ? C1 S1 R1 HT1 HC1 HF1|]; subst.
    pose proof (st_sigma (lower_universes t) t _ _ _ _ _ _ _ _ _ _ HR HF) as HT.
    apply (stable_candidates_related _ _ _ _ _ _ HT).
    eapply pair_candidates_related; [exact HT|exact (IH _ _ _ HR _ _ HC0 HC1)| | |].
    + exact (candidate_inhabits_left _ _ _ _ _ _ _ HC0 HR).
    + exact (candidate_inhabits_right _ _ _ _ _ _ _ HC1 HR).
    + intros n n' Hm. pose proof (type_at_value_per _ _ _ _ HR) as HP.
      pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HR HT0 _ _) (value_refl_l _ _ _ HP Hm)) as H0.
      pose proof (proj1 (type_at_same_right _ _ _ _ _ _ _ HR HT1 _ _) (value_refl_r _ _ _ HP Hm)) as H1.
      destruct (HF _ _ Hm) as (b & b' & T & Eb & Eb' & HTb & EQ).
      destruct (HF0 _ H0) as (b0 & W0 & Eb0 & HW0 & EQ0).
      destruct (HF1 _ H1) as (b1 & W1 & Eb1 & HW1 & EQ1).
      assert (b0 = b) by eauto using eval_exp_unique. subst b0.
      assert (b1 = b') by eauto using eval_exp_unique. subst b1.
      exact (candidates_related_reindex T (S n n') _ _ (fun p q => proj2 (EQ p q))
        (candidates_related_equivalence _ _ _ _ _ EQ0 EQ1 (IH _ _ _ HTb _ _ HW0 HW1))).
  - inversion HC as [| | | | |? ? ? C0 HC0]; subst.
    inversion HC' as [| | | | |? ? ? C1 HC1]; subst.
    pose proof (st_eq (lower_universes t) t _ _ _ _ _ _ _ HR Hu Hv) as HT.
    apply (stable_candidates_related _ _ _ _ _ _ HT).
    exact (identity_candidates_related _ _ _ _ _ _ _ _ _ _ HT (IH _ _ _ HR _ _ HC0 HC1) Hu Hv).
Qed.

Lemma candidates_at_related i j t a b R C C' :
  type_at t a b R -> candidate_at i a C -> candidate_at j b C' -> candidates_related R C C'.
Proof.
  remember (Nat.max i j) as p eqn:Ep. revert i j t a b R C C' Ep.
  induction p as [p IH] using lt_wf_ind.
  intros i j t a b R C C' Ep HR HC HC'.
  refine (semantic_candidates_related _ _ _ _ _ _ _ _ _ HR _ _ HC HC').
  intros k a0 b0 R0 Hki Hkj HT G A.
  assert (Hp : Nat.max k k < p) by (rewrite Nat.max_id; lia).
  split.
  - intros (D & HD & HDA).
    apply lower_candidates_spec in HD; [|exact Hki].
    destruct (type_at_type_swap _ _ _ _ HT) as (S & HS & _).
    destruct (semantic_candidate_exists (lower_candidates k) k _ _ _ HS) as (D' & HD').
    exists D'. split; [now apply lower_candidates_spec|].
    exact (proj1 (proj1 (IH _ Hp _ _ _ _ _ _ _ _ eq_refl HT HD HD') _ _) HDA).
  - intros (D' & HD' & HDA).
    apply lower_candidates_spec in HD'; [|exact Hkj].
    destruct (semantic_candidate_exists (lower_candidates k) k _ _ _ HT) as (D & HD).
    exists D. split; [now apply lower_candidates_spec|].
    exact (proj2 (proj1 (IH _ Hp _ _ _ _ _ _ _ _ eq_refl HT HD HD') _ _) HDA).
Qed.

Lemma glued_term_related G A a b M m n i R :
  type_at i a b R -> R m n -> glued_term G A a M m -> glued_term G A b M n.
Proof.
  intros HT Hm (j & C & HC & HCA).
  destruct (type_at_type_swap _ _ _ _ HT) as (S & HS & _).
  destruct (semantic_candidate_exists (lower_candidates i) i _ _ _ HS) as (D & HD).
  exists i,D. split; [exact HD|].
  exact (proj1 (proj2 (candidates_at_related _ _ _ _ _ _ _ _ HT HC HD) _ _ _ _ _ Hm) HCA).
Qed.

Lemma glued_subtype_eq D A B i :
  wf_exp D (typ i) B -> wf_exp_eq D (typ i) A B -> realizing_subtype glued_term D A B.
Proof.
  intros HB HE G f r a b M m Hf Ea Eb HM (j & R & HT & Hmm) H.
  pose proof (proj1 Hf) as HF.
  pose proof (proj1 (proj2 Hf)) as Hrr.
  pose proof (fixed_to_valid _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 syntax_validity)))) _ _ _ _ HE)) as HV.
  destruct (valid_type_evaluations _ _ _ _ _ _ HV Hrr) as (a' & b' & S & Ea' & Eb' & HT').
  assert (a' = a) by eauto using eval_exp_unique. subst a'.
  assert (b' = b) by eauto using eval_exp_unique. subst b'.
  pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HT' _ _) Hmm) as HS.
  pose proof (glued_term_related _ _ _ _ _ _ _ _ _ HT' HS H) as H'.
  pose proof (wf_type_sub _ _ _ _ _ HF HB) as HB'.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HF (sub_eq_refl _ _ _ HF) HE) as E.
  exact (glued_term_respects_equations _ _ _ _ _ _ _ _ HB' E
    (exp_eq_refl _ _ _ (wf_exp_conv _ _ _ _ _ HM HB' E)) H').
Qed.

Lemma glued_subtype_universe D i j :
  wf_ctx D -> i < j -> realizing_subtype glued_term D (typ i) (typ j).
Proof.
  intros HD Hij G f r a b M m Hf Ea Eb HM (k & R & HT & Hm) H.
  inversion Ea; inversion Eb; subst.
  pose proof (proj1 Hf) as HF.
  pose proof (type_at_universe (S i) i (Nat.lt_succ_diag_r i)) as HU.
  pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HT HU _ _) Hm) as Hm0.
  destruct (proj1 (lower_universes_spec _ _ _ _ (Nat.lt_succ_diag_r i)) Hm0) as (Q & HS).
  destruct (type_at_cumul i j _ _ _ (Nat.lt_le_incl _ _ Hij) HS) as (T & HTm & _).
  destruct (glued_universe_eliminate _ _ _ _ _ H HM) as (C & HC & HCM).
  destruct (semantic_candidate_exists (lower_candidates j) j _ _ _ HTm) as (C' & HC').
  pose proof (candidates_at_levels_equivalent _ _ _ _ _ HC HC') as HE.
  exists (S j), (stable_candidate (d_univ j) (universe_candidate (lower_candidates (S j) j) j)).
  split; [exact (sc_universe _ _ _ (Nat.lt_succ_diag_r j))|].
  eapply universe_candidate_intro; [exact HC'|exact HTm|exact (proj1 (proj1 HE _ _) HCM)| | |].
  - exact (readable_substituted_universe _ _ _ _ HF).
  - exact (wt_subtyp _ _ _ _ _ HM (wf_type_sub _ _ _ _ _ HF (wt_univ _ j HD))
      (wf_subtyp_under_sub _ _ _ (wst_univ _ _ _ HD Hij) _ _ HF)).
  - apply (realizing_subtype_universe _ _ _ HD Hij _ _ _ _ _ _ _
      (realizing_substitution_for_readback _ _ _ _ Hf) (ee_typ _ _) (ee_typ _ _) HM).
    + exists k,R. auto.
    + exact (glued_term_readable _ _ _ _ _ H).
Qed.

Lemma glued_type_evaluates G D f r A i :
  wf_exp D (typ i) A -> realizing_term glued_term D (typ i) A ->
  realizing_substitution glued_term G D f r ->
  exists a C, eval_exp A r a /\ candidate_at i a C /\ candidate_type C G (explicit A f) /\
    type_realizes G (explicit A f) a i.
Proof.
  intros HA HR Hf.
  destruct (HR _ _ _ Hf) as (t & a & Et & Ea & HV). inversion Et; subst.
  pose proof (proj1 Hf) as HF.
  destruct (glued_universe_eliminate _ _ _ _ _ HV (wt_sub _ _ _ _ _ HF HA)) as (C & HC & HCA).
  exists a,C. split; [exact Ea|]. split; [exact HC|]. split; [exact HCA|].
  pose proof (wt_univ _ i (proj1 (wf_sub_ctx _ _ _ HF))) as HU.
  apply value_realizes_type.
  exact (value_realizes_subtyp _ _ _ _ _ _ _ (glued_term_readable _ _ _ _ _ HV) HU
    (wst_eq _ _ _ _ HU (we_typ_sub _ _ _ i HF))).
Qed.

Lemma glued_fibre_under_renamed_lift G D f r A x B i a C R z :
  new D x -> new G z -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_substitution glued_term G D f r -> eval_exp A r a ->
  candidate_at i a C -> type_at i a a R ->
  forall E g N n, context_weakening E G g ->
    wf_exp E (explicit (explicit A f) g) N -> candidate_term C E (explicit (explicit A f) g) N n ->
    candidate_type (closure_candidate (lower_candidates i) i r x B n) E
      (explicit (explicit B (rename_lift f x z)) (extend g z N)).
Proof.
  intros Hx Hz HA HB HRB Hf Ea HC HT E g N n Hw HN HCN.
  pose proof (proj1 Hf) as HF.
  pose proof (context_weakening_sub _ _ _ Hw) as Hg.
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
    glued_term_respects_weakening Hf Hw) as Hfg.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hfg) HA) as HAn.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hg HF HA) as EAn.
  pose proof (wf_exp_conv _ _ _ _ _ HN HAn (we_sym _ _ _ _ EAn)) as HN'.
  pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC HCN HAn
    (we_sym _ _ _ _ EAn) (exp_eq_refl _ _ _ HN')) as HCN'.
  pose proof (semantic_inhabitant_relation _ _ _ _ HT
    (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ HCN')) as Hnn.
  assert (HNc : glued_term E (explicit A (compose f g)) a N n) by (exists i,C; auto).
  pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
    Hfg Hx HA HN' Ea HT Hnn HNc) as HE.
  destruct (glued_type_evaluates _ _ _ _ _ _ HB HRB HE) as (b & T & Eb & HTb & HBT & HR').
  apply (proj1 (proj1 (closure_candidate_equivalence _ _ _ _ _ _ _ _ Eb HTb) _ _)).
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx HF HA) as HL.
  pose proof (ws_ext _ _ _ _ _ _ _ Hz Hg (wf_type_sub _ _ _ _ _ HF HA) HN) as Hgn.
  pose proof (ws_comp _ _ _ _ _ Hgn HL) as Hcomp.
  pose proof (rename_lift_apply _ _ _ _ _ _ _ _ _ _ Hx Hz HF Hg HA HN) as HEsub.
  eapply semantic_candidate_type_convert; [exact HTb|exact HBT| |].
  - exact (wf_type_sub _ _ _ _ _ Hgn (wf_type_sub _ _ _ _ _ HL HB)).
  - eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ Hgn HL HB)].
    apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ Hcomp HEsub (exp_eq_refl _ _ _ HB)).
Qed.

Lemma glued_fibre_at_fresh G D f r A x B i a C R z :
  new D x -> new G z -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_substitution glued_term G D f r -> eval_exp A r a ->
  candidate_at i a C -> type_at i a a R -> candidate_type C G (explicit A f) ->
  exists b, eval_exp B ((x,reflect_at a (root_scope G))::r) b /\
    type_realizes ((z,explicit A f)::G) (explicit B (rename_lift f x z)) b i.
Proof.
  intros Hx Hz HA HB HRB Hf Ea HC HT HCA.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hf) HA) as HA'.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HA') HA') as HGz.
  pose proof (wt_var _ _ _ HGz (lookup_here _ _ _)) as Hvar.
  pose proof (ws_weaken _ _ _ HGz) as Hwk.
  destruct (context_weakening_head_eq _ _ _ _ Hz HA') as (Hw & EQ).
  pose proof (wf_type_sub _ _ _ _ _ Hwk HA') as HU.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ (context_weakening_sub _ _ _ Hw) EQ
    (exp_eq_refl _ _ _ HA')) as HE.
  assert (HCb : glued_type ((z,explicit A f)::G) (explicit (explicit A f) weaken) a).
  { exists i,C. split; [exact HC|].
    exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HU HE). }
  pose proof (all_glued_types_reflect _ _ _ _ _ HCb (ex_intro _ i (ex_intro _ R HT)) Hvar
    (neutral_realizes_head _ _ _ _ Hz HA') (neutral_var_related (length (root_scope G)))) as HRvar.
  pose proof (proj2 (proj2 (type_at_readback _ _ _ _ HT)) _ _
    (neutral_var_related (length (root_scope G)))) as Hn.
  pose proof (realizing_substitution_rename_lift _ _ _ _ _ _ _ _ _ _ _ _ _
    glued_term_respects_equations glued_term_respects_weakening Hf Hx Hz HA Ea HT Hn HRvar) as HL.
  destruct (glued_type_evaluates _ _ _ _ _ _ HB HRB HL) as (b & T & Eb & HTb & HBT & HR').
  exists b. auto.
Qed.

Lemma glued_pi_sigma_candidates G D f r A x B a C i R :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  realizing_term glued_term D (typ i) A ->
  realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_substitution glued_term G D f r -> eval_exp A r a -> candidate_at i a C ->
  type_at i a a R -> candidate_type C G (explicit A f) ->
  type_realizes G (explicit (pi A x B) f) (d_pi a r x B) i /\
  type_realizes G (explicit (sigma A x B) f) (d_sigma a r x B) i /\
  candidate_type
    (stable_candidate (d_pi a r x B) (function_candidate a r x B C (closure_candidate (lower_candidates i) i r x B)))
      G (explicit (pi A x B) f) /\
  candidate_type
    (stable_candidate (d_sigma a r x B) (pair_candidate a r x B C (closure_candidate (lower_candidates i) i r x B)))
      G (explicit (sigma A x B) f).
Proof.
  intros Hx HA HB HRA HRB Hf Ea HC HT HCA.
  assert (Hfamily : forall E g, context_weakening E G g -> let h := compose f g in
    let z := fresh (root_scope E) in
    exists b, eval_exp B ((x,reflect_at a (root_scope E))::r) b /\
      type_realizes E (explicit A h) a i /\
      type_realizes ((z,explicit A h)::E) (explicit B (rename_lift h x z)) b i).
  { intros E g Hw. cbv zeta.
    pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
      glued_term_respects_weakening Hf Hw) as Hh.
    pose proof (wf_type_comp _ _ _ _ _ _ _ (context_weakening_sub _ _ _ Hw) (proj1 Hf) HA) as HE.
    pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw)
      (wf_type_sub _ _ _ _ _ (proj1 Hh) HA) (we_sym _ _ _ _ HE)) as HCA'.
    destruct (glued_fibre_at_fresh _ _ _ _ _ _ _ _ _ _ _ _ Hx (fresh_new E) HA HB HRB Hh Ea HC HT HCA') as (b & Eb & HRb).
    destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hh) as (a' & C' & Ea' & HC' & HCA'' & HRa).
    assert (a' = a) by eauto using eval_exp_unique. subst a'.
    exists b. auto. }
  assert (HP : type_realizes G (explicit (pi A x B) f) (d_pi a r x B) i).
  { intros E g Hw. destruct (Hfamily _ _ Hw) as (b & Eb & HRa & HRb).
    pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    pose proof (ws_comp _ _ _ _ _ Hg (proj1 Hf)) as Hh.
    pose proof (fresh_new E) as Hz.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hh HA) as HL.
    destruct (type_realizes_here _ _ _ _ (wf_type_sub _ _ _ _ _ Hh HA) HRa) as (U & RU & EU).
    destruct (type_realizes_here _ _ _ _ (wf_type_sub _ _ _ _ _ HL HB) HRb) as (V & RV & EV).
    exists (nf_pi U (fresh (root_scope E)) V). split; [eapply rt_pi; eassumption|].
    eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hg (proj1 Hf) (wt_pi _ _ _ _ _ Hx HA HB))|].
    eapply we_trans; [exact (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hh HA HB)|].
    exact (we_pi _ _ _ _ _ _ _ Hz (wf_type_sub _ _ _ _ _ Hh HA) EU EV). }
  assert (HS : type_realizes G (explicit (sigma A x B) f) (d_sigma a r x B) i).
  { intros E g Hw. destruct (Hfamily _ _ Hw) as (b & Eb & HRa & HRb).
    pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    pose proof (ws_comp _ _ _ _ _ Hg (proj1 Hf)) as Hh.
    pose proof (fresh_new E) as Hz.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hh HA) as HL.
    destruct (type_realizes_here _ _ _ _ (wf_type_sub _ _ _ _ _ Hh HA) HRa) as (U & RU & EU).
    destruct (type_realizes_here _ _ _ _ (wf_type_sub _ _ _ _ _ HL HB) HRb) as (V & RV & EV).
    exists (nf_sigma U (fresh (root_scope E)) V). split; [eapply rt_sigma; eassumption|].
    eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hg (proj1 Hf) (wt_sigma _ _ _ _ _ Hx HA HB))|].
    eapply we_trans; [exact (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hh HA HB)|].
    exact (we_sigma _ _ _ _ _ _ _ Hz (wf_type_sub _ _ _ _ _ Hh HA) EU EV). }
  assert (HRpi : readable_type G (explicit (pi A x B) f) (d_pi a r x B)).
  { exists i. split; [exact (wf_type_sub _ _ _ _ _ (proj1 Hf) (wt_pi _ _ _ _ _ Hx HA HB))|exact HP]. }
  assert (HRsig : readable_type G (explicit (sigma A x B) f) (d_sigma a r x B)).
  { exists i. split; [exact (wf_type_sub _ _ _ _ _ (proj1 Hf) (wt_sigma _ _ _ _ _ Hx HA HB))|exact HS]. }
  split; [exact HP|]. split; [exact HS|].
  split; split; try assumption;
    intros E g T j Hw HTy ET;
    pose proof (context_weakening_sub _ _ _ Hw) as Hg;
    pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
      glued_term_respects_weakening Hf Hw) as Hh;
    pose proof (fresh_new E) as Hz;
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx (proj1 Hh) HA) as HL;
    pose proof (wf_type_sub _ _ _ _ _ (proj1 Hh) HA) as HA';
    pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB';
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hg (proj1 Hf) HA) as HE.
  - split; [exact (readable_type_convert _ _ _ _ _ (readable_type_weaken _ _ _ _ _ HRpi Hw) HTy ET)|].
    exists (explicit A (compose f g)), (fresh (root_scope E)), (explicit B (rename_lift (compose f g) x (fresh (root_scope E)))), (Nat.max i j).
    repeat split; try assumption.
    + exact (wf_type_cumul _ _ _ _ HA' (Nat.le_max_l i j)).
    + exact (wf_type_cumul _ _ _ _ HB' (Nat.le_max_l i j)).
    + eapply we_trans; [apply we_sym; exact (wf_type_eq_cumul _ _ _ _ _ ET (Nat.le_max_r i j))|].
      apply wf_type_eq_cumul with (i := i); [|apply Nat.le_max_l].
      eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hg (proj1 Hf) (wt_pi _ _ _ _ _ Hx HA HB))|].
      exact (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx (proj1 Hh) HA HB).
    + exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
        (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HA' (we_sym _ _ _ _ HE)).
    + exact (glued_fibre_under_renamed_lift _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz HA HB HRB Hh Ea HC HT).
  - split; [exact (readable_type_convert _ _ _ _ _ (readable_type_weaken _ _ _ _ _ HRsig Hw) HTy ET)|].
    exists (explicit A (compose f g)), (fresh (root_scope E)), (explicit B (rename_lift (compose f g) x (fresh (root_scope E)))), (Nat.max i j).
    repeat split; try assumption.
    + exact (wf_type_cumul _ _ _ _ HA' (Nat.le_max_l i j)).
    + exact (wf_type_cumul _ _ _ _ HB' (Nat.le_max_l i j)).
    + eapply we_trans; [apply we_sym; exact (wf_type_eq_cumul _ _ _ _ _ ET (Nat.le_max_r i j))|].
      apply wf_type_eq_cumul with (i := i); [|apply Nat.le_max_l].
      eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hg (proj1 Hf) (wt_sigma _ _ _ _ _ Hx HA HB))|].
      exact (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hx (proj1 Hh) HA HB).
    + exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
        (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HA' (we_sym _ _ _ _ HE)).
    + exact (glued_fibre_under_renamed_lift _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz HA HB HRB Hh Ea HC HT).
Qed.

Lemma evaluated_closure_has_candidate D A x B r i a R :
  environments_related D r r -> eval_exp A r a ->
  type_at i a a R -> wf_exp ((x,A)::D) (typ i) B ->
  forall n, R n n -> exists b C, eval_exp B ((x,n)::r) b /\ candidate_at i b C /\
    candidates_equivalent C (closure_candidate (lower_candidates i) i r x B n).
Proof.
  intros Hr Ea HT HB n Hn.
  pose proof (er_cons _ _ _ x _ _ _ _ _ _ _ Hr Ea Ea HT Hn) as Hr'.
  destruct (valid_type_evaluations _ _ _ _ _ _ (well_typed_terms_are_valid _ _ _ HB) Hr') as
    (b & b' & S & Eb & Eb' & HS).
  destruct (semantic_candidate_exists (lower_candidates i) i _ _ _ HS) as (C & HC).
  exists b,C. split; [exact Eb|]. split; [exact HC|].
  exact (closure_candidate_equivalence _ _ _ _ _ _ _ _ Eb HC).
Qed.

Lemma glued_quoted_type G D f A a i C R :
  wf_sub G D f -> wf_exp D (typ i) A -> type_at i a a R -> candidate_at i a C ->
  candidate_type C G (explicit A f) -> type_realizes G (explicit A f) a i ->
  glued_term G (explicit (typ i) f) (d_univ i) (explicit A f) a.
Proof.
  intros Hf HA HT HC HTy HR.
  exists (S i), (stable_candidate (d_univ i) (universe_candidate (lower_candidates (S i) i) i)).
  split; [exact (sc_universe _ _ _ (Nat.lt_succ_diag_r i))|].
  eapply universe_candidate_intro; [exact HC|exact HT|exact HTy| | |].
  - exact (readable_substituted_universe _ _ _ _ Hf).
  - exact (wt_sub _ _ _ _ _ Hf HA).
  - pose proof (wf_type_sub _ _ _ _ _ Hf (wt_univ _ i (wf_exp_ctx _ _ _ HA))) as HU.
    exact (value_realizes_subtyp _ _ _ _ _ _ _ (type_realizes_value _ _ _ _ HR) HU
      (wst_eq _ _ _ _ HU (we_sym _ _ _ _ (we_typ_sub _ _ _ i Hf)))).
Qed.

Lemma glued_realizing_pi_sigma D A x B i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  realizing_term glued_term D (typ i) A ->
  realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_term glued_term D (typ i) (pi A x B) /\
  realizing_term glued_term D (typ i) (sigma A x B).
Proof.
  intros Hx HA HB HRA HRB.
  split; intros G f r Hf;
    destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a & C & Ea & HC & HCA & _);
    pose proof (proj1 (proj2 Hf)) as Hr;
    destruct (semantic_type_of_eval _ _ _ _ _ HA Hr Ea) as (R & HT);
    pose proof (evaluated_closure_has_candidate _ _ _ _ _ _ _ _ Hr Ea HT HB) as Hcl;
    destruct (glued_pi_sigma_candidates _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HRA HRB Hf Ea HC HT HCA)
      as (HP1 & HS1 & HP2 & HS2).
  - pose proof (wt_pi _ _ _ _ _ Hx HA HB) as HW.
    pose proof (ee_pi A x B r a Ea) as EP.
    destruct (semantic_type_of_eval _ _ _ _ _ HW Hr EP) as (T & HTpi).
    exists (d_univ i),(d_pi a r x B). split; [constructor|]. split; [exact EP|].
    exact (glued_quoted_type _ _ _ _ _ _ _ _ (proj1 Hf) HW HTpi
      (sc_function _ _ _ _ _ _ _ _ _ HT HC Hcl) HP2 HP1).
  - pose proof (wt_sigma _ _ _ _ _ Hx HA HB) as HW.
    pose proof (ee_sigma A x B r a Ea) as ES.
    destruct (semantic_type_of_eval _ _ _ _ _ HW Hr ES) as (T & HTsigma).
    exists (d_univ i),(d_sigma a r x B). split; [constructor|]. split; [exact ES|].
    exact (glued_quoted_type _ _ _ _ _ _ _ _ (proj1 Hf) HW HTsigma
      (sc_pair _ _ _ _ _ _ _ _ _ HT HC Hcl) HS2 HS1).
Qed.

Lemma glued_term_at G A a M m i C :
  candidate_at i a C -> glued_term G A a M m -> candidate_term C G A M m.
Proof.
  intros HC (j & T & HT & HM).
  exact (proj1 (proj2 (candidates_at_levels_equivalent _ _ _ _ _ HT HC) _ _ _ _) HM).
Qed.

Lemma readable_types_agree G A B a i R :
  type_at i a a R -> readable_type G A a -> readable_type G B a ->
  exists k, wf_exp G (typ k) B /\ wf_exp_eq G (typ k) A B.
Proof.
  intros HT (j & HA & HRA) (k & HB & HRB).
  exists (Nat.max j k). split; [exact (wf_type_cumul _ _ _ _ HB (Nat.le_max_r _ _))|].
  exact (type_realizers_agree _ _ _ _ _ _ _ _ _ HA HB HT HRA HRB).
Qed.

Lemma glued_realizing_binder_type G D f r A x B i a n R N :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_substitution glued_term G D f r -> eval_exp A r a -> type_at i a a R -> R n n ->
  wf_exp G (explicit A f) N -> glued_term G (explicit A f) a N n ->
  exists b C, eval_exp B ((x,n)::r) b /\ candidate_at i b C /\
    candidate_type C G (explicit B (extend f x N)).
Proof.
  intros Hx HA HB HRB Hf Ea HT Hn HN HCn.
  pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
    Hf Hx HA HN Ea HT Hn HCn) as HE.
  destruct (glued_type_evaluates _ _ _ _ _ _ HB HRB HE) as (b & C & Eb & HC & HTy & _).
  exists b,C. auto.
Qed.

Lemma glued_applies_realizers G D f r A x B F a m i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_substitution glued_term G D f r -> eval_exp A r a ->
  wf_exp G (explicit (pi A x B) f) F -> glued_term G (explicit (pi A x B) f) (d_pi a r x B) F m ->
  applies_realizers glued_term G A x B f a r F m.
Proof.
  intros Hx HA HB HRA HRB Hf Ea HMF HRm P n HP (j & R' & HT' & Hn') Harg.
  pose proof (proj1 Hf) as HF.
  pose proof (proj1 (proj2 Hf)) as Hr.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a0 & C & Ea0 & HC & HCA & HRA').
  assert (a0 = a) by eauto using eval_exp_unique. subst a0.
  destruct (semantic_type_of_eval _ _ _ _ _ HA Hr Ea) as (R & HT).
  pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HT' HT _ _) Hn') as Hn.
  pose proof (evaluated_closure_has_candidate _ _ _ _ _ _ _ _ Hr Ea HT HB) as Hcl.
  pose proof (sc_function _ _ _ _ _ _ _ _ _ HT HC Hcl) as HCpi.
  pose proof (glued_term_at _ _ _ _ _ _ _ HCpi HRm) as HCM.
  destruct (stable_candidate_term_here _ _ _ _ _ _ HMF HCM)
    as (_ & _ & _ & _ & _ & U & y & D0 & k & Hy & HU & HD0 & Epi & HCU & Happ).
  pose proof (semantic_candidate_type_readable _ _ _ _ HC _ _ HCA) as HRAf.
  pose proof (semantic_candidate_type_readable _ _ _ _ HC _ _ HCU) as HRU.
  destruct (readable_types_agree _ _ _ _ _ _ HT HRAf HRU) as (l & HUl & EU).
  pose proof (wf_exp_conv _ _ _ _ _ HP HUl EU) as HPu.
  pose proof (proj1 (wf_sub_ctx _ _ _ HF)) as HG.
  pose proof (ws_id _ HG) as Hid.
  pose proof (wf_type_sub _ _ _ _ _ Hid HU) as HUid.
  assert (EUid : wf_exp_eq G (typ (Nat.max l k)) (explicit A f) (explicit U identity)).
  { eapply we_trans.
    - exact (wf_type_eq_cumul _ _ _ _ _ EU (Nat.le_max_l _ _)).
    - exact (wf_type_eq_cumul _ _ _ _ _ (we_sym _ _ _ _ (we_id _ _ _ HU)) (Nat.le_max_r _ _)). }
  pose proof (wf_type_cumul _ _ _ _ HUid (Nat.le_max_r l k)) as HU'.
  pose proof (wf_exp_conv _ _ _ _ _ HP HU' EUid) as HP'.
  pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC
    (glued_term_at _ _ _ _ _ _ _ HC Harg) HU' EUid (exp_eq_refl _ _ _ HP')) as HCarg.
  destruct (Happ _ _ _ _ (cw_id _ HG) HP' HCarg) as (v & Ev & Hout).
  destruct (Hcl _ Hn) as (b & T & Eb & HTb & HTq).
  pose proof (proj2 (proj2 HTq _ _ _ _) Hout) as HTout.
  pose proof (glued_realizing_binder_type _ _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HRB Hf Ea HT Hn HP Harg) as HbExpected.
  destruct HbExpected as (b' & T' & Eb' & HTb' & HTB').
  assert (b' = b) by eauto using eval_exp_unique. subst b'.
  pose proof (proj1 (semantic_candidate_term_readable _ _ _ _ HTb _ _ _ _ HTout)) as HoutType.
  pose proof (semantic_candidate_type_readable _ _ _ _ HTb _ _ HoutType) as HreadOut.
  pose proof (semantic_candidate_type_readable _ _ _ _ HTb' _ _ HTB') as HreadExpected.
  pose proof (er_cons _ _ _ x _ _ _ _ _ _ _ Hr Ea Ea HT Hn) as Hr'.
  destruct (semantic_type_of_eval _ _ _ _ _ HB Hr' Eb) as (S & HS).
  destruct (readable_types_agree _ _ _ _ _ _ HS HreadOut HreadExpected) as (q & HTQ & EQ).
  pose proof (wt_pi _ _ _ _ _ Hy HU HD0) as HPi.
  pose proof (wf_exp_conv _ _ _ _ _ HMF HPi Epi) as HM'.
  pose proof (we_app _ _ _ _ _ _ _ _ _ Hy HU HD0 (we_id _ _ _ HM') (exp_eq_refl _ _ _ HPu)) as HEapp.
  exists b,v. split; [exact Eb|]. split; [exact Ev|].
  exists i,T. split; [exact HTb|].
  exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HTb HTout HTQ EQ
    (wf_exp_eq_conv _ _ _ _ _ _ HEapp HTQ EQ)).
Qed.

Lemma glued_realizing_application D A x B M N i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp D (pi A x B) M -> wf_exp D A N ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_term glued_term D (pi A x B) M -> realizing_term glued_term D A N ->
  realizing_term glued_term D (inst B x N) (NamedSurface.app M N).
Proof.
  intros Hx HA HB HM HN HRA HRB HRM HRN.
  eapply realizing_term_application;
    [exact glued_term_respects_equations|exact Hx|exact HA|exact HB|exact HM|exact HN|exact HRN|].
  intros G f r a m Hf Ea EM.
  destruct (HRM _ _ _ Hf) as (p & m0 & Ep & Em0 & HRm).
  assert (p = d_pi a r x B) by (eapply eval_exp_unique; [exact Ep|now constructor]). subst p.
  assert (m0 = m) by eauto using eval_exp_unique. subst m0.
  exact (glued_applies_realizers _ _ _ _ _ _ _ _ _ _ _
    Hx HA HB HRA HRB Hf Ea (wt_sub _ _ _ _ _ (proj1 Hf) HM) HRm).
Qed.

Lemma glued_realizing_identity_type D A M N i :
  wf_exp D (typ i) A -> wf_exp D A M -> wf_exp D A N ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term D A M ->
  realizing_term glued_term D A N -> realizing_term glued_term D (typ i) (eq_ty A M N).
Proof.
  intros HA HM HN HRA HRM HRN G f r Hf.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a & C & Ea & HC & HCA & HRA').
  destruct (HRM _ _ _ Hf) as (a1 & m & Ea1 & EM & HRm).
  destruct (HRN _ _ _ Hf) as (a2 & n & Ea2 & EN & HRn).
  assert (a1 = a) by eauto using eval_exp_unique. subst a1.
  assert (a2 = a) by eauto using eval_exp_unique. subst a2.
  pose proof (proj1 Hf) as HF.
  pose proof (wt_sub _ _ _ _ _ HF HM) as HMF.
  pose proof (wt_sub _ _ _ _ _ HF HN) as HNF.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HAF.
  destruct (semantic_type_of_eval _ _ _ _ _ HA (proj1 (proj2 Hf)) Ea) as (R & HT).
  pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ HRm)) as Hmm.
  pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ HRn)) as Hnn.
  pose proof (st_eq (lower_universes i) i _ _ _ _ _ _ _ HT Hmm Hnn) as HEq.
  pose proof (wt_eq _ _ _ _ _ HA HM HN) as HOrig.
  pose proof (wt_eq _ _ _ _ _ HAF HMF HNF) as HEx.
  pose proof (we_eq_sub _ _ _ _ _ _ _ HF HA HM HN) as EEx.
  pose proof (wf_type_sub _ _ _ _ _ HF HOrig) as HTf.
  pose proof (type_realizes_eq _ _ _ _ _ _ _ _ HAF HMF HNF HRA'
    (glued_term_readable _ _ _ _ _ HRm) (glued_term_readable _ _ _ _ _ HRn)) as Hread.
  assert (Hbase : readable_type G (explicit (eq_ty A M N) f) (d_eq a m n)).
  { eapply readable_type_convert; [exists i; split; [exact HEx|exact Hread]|exact HTf|exact (we_sym _ _ _ _ EEx)]. }
  assert (HRbase : type_realizes G (explicit (eq_ty A M N) f) (d_eq a m n) i).
  { intros E g Hw. pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    destruct (Hread _ _ Hw) as (W & RW & EQ).
    exists W. split; [exact RW|].
    exact (we_trans _ _ _ _ _
      (wf_type_eq_sub _ _ _ _ _ _ _ Hg (sub_eq_refl _ _ _ Hg) EEx) EQ). }
  exists (d_univ i),(d_eq a m n). split; [constructor|]. split; [now constructor|].
  eapply glued_quoted_type; [exact HF|exact HOrig|exact HEq|exact (sc_identity _ _ _ _ _ _ HC)| |exact HRbase].
  split; [exact Hbase|].
  intros E g T j Hw HTy ET. split.
  - exact (readable_type_convert _ _ _ _ _ (readable_type_weaken _ _ _ _ _ Hbase Hw) HTy ET).
  - pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    exists (explicit (explicit A f) g), (explicit (explicit M f) g), (explicit (explicit N f) g), (Nat.max i j).
    repeat split.
    + exact (wf_type_cumul _ _ _ _ (wf_type_sub _ _ _ _ _ Hg HAF) (Nat.le_max_l i j)).
    + exact (wt_sub _ _ _ _ _ Hg HMF).
    + exact (wt_sub _ _ _ _ _ Hg HNF).
    + eapply we_trans; [apply we_sym; exact (wf_type_eq_cumul _ _ _ _ _ ET (Nat.le_max_r i j))|].
      apply wf_type_eq_cumul with (i := i); [|apply Nat.le_max_l].
      eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ Hg (sub_eq_refl _ _ _ Hg) EEx)|].
      exact (we_eq_sub _ _ _ _ _ _ _ Hg HAF HMF HNF).
    + exact (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw).
    + exact (semantic_candidate_term_weaken _ _ _ _ _ _ _ _ _ _ HC
        (glued_term_at _ _ _ _ _ _ _ HC HRm) Hw HMF).
    + exact (semantic_candidate_term_weaken _ _ _ _ _ _ _ _ _ _ HC
        (glued_term_at _ _ _ _ _ _ _ HC HRn) Hw HNF).
Qed.

Definition realizing_context_map P D E :=
  forall G f r, realizing_substitution P G D f r -> realizing_substitution P G E f r.

Lemma realizing_context_cons P D E x A B i :
  realization_respects_equations P ->
  new D x -> new E x -> wf_ctx_sub D E -> wf_exp D (typ i) A -> wf_exp E (typ i) B ->
  wf_subtyp D A B -> realizing_context_map P D E -> realizing_subtype P D A B ->
  realizing_context_map P ((x,A)::D) ((x,B)::E).
Proof.
  intros Hconv Hx Hx' Hde HA HB Hsub Hmap Hcast G f r HR.
  pose proof (wcs_cons _ _ _ _ _ _ Hx Hx' Hde HA HB Hsub) as HS.
  pose proof (wc_cons _ _ _ _ Hx' (wf_exp_ctx _ _ _ HB) HB) as HE.
  pose proof (ws_subtyp _ _ _ _ (proj1 HR) HE HS) as HF.
  pose proof ((proj1 (proj2 syntax_validity)) _ _ HS _ _ (proj1 (proj2 HR))) as Henv.
  pose proof (proj1 (proj2 HR)) as Henv'.
  inversion Henv' as [|? r0 r1 ? ? j a a' R m m' Hr Ea Ea' HT Hmm]; subst.
  inversion Henv as [|? s0 s1 ? ? k b b' S p p' Hs Eb Eb' HTb Hpp]; subst.
  pose proof (realizing_substitution_tail _ _ _ _ _ _ _ _ Hconv HR) as HRtail.
  pose proof (Hmap _ _ _ HRtail) as HS_tail.
  pose proof (proj1 HRtail) as Hgf.
  split; [exact HF|]. split; [exact Henv|].
  intros y T n HY EV. inversion HY; subst.
  - simpl in EV. rewrite Nat.eqb_refl in EV. injection EV as EQ. subst n.
    pose proof (lookup_here x A D) as HX.
    match type of HR with realizing_substitution _ _ _ _ ?rr =>
      assert (Elookup : lookup_name x rr = Some m) by (simpl; now rewrite Nat.eqb_refl)
    end.
    destruct ((proj2 (proj2 HR)) _ _ _ HX Elookup) as (c & Ec & HC).
    assert (c = a).
    { eapply eval_exp_unique; [exact Ec|eapply ee_sub; [apply es_wk|exact Ea]]. }
    subst c.
    pose proof (proj2 (wf_sub_ctx _ _ _ (proj1 HR))) as HD.
    pose proof (ws_weaken _ _ _ HD) as Hw.
    pose proof (ws_weaken _ _ _ HE) as Hw'.
    pose proof (wf_type_comp _ _ _ _ _ _ _ (proj1 HR) Hw HA) as EAg.
    pose proof (wf_type_sub _ _ _ _ _ Hgf HA) as HAg.
    pose proof (wt_sub _ _ _ _ _ (proj1 HR) (wt_var _ _ _ HD HX)) as HM.
    pose proof (wf_exp_conv _ _ _ _ _ HM HAg (we_sym _ _ _ _ EAg)) as HM'.
    pose proof (Hconv _ _ _ _ _ _ _ _ HAg (we_sym _ _ _ _ EAg) (exp_eq_refl _ _ _ HM') HC) as HC'.
    assert (HP : exists j R, type_at j a a R /\ R m m).
    { assert (a' = a) by eauto using eval_exp_unique. subst a'. eauto. }
    pose proof (Hcast _ _ _ _ _ _ _ HRtail Ea Eb HM' HP HC') as HB'.
    pose proof (wf_type_sub _ _ _ _ _ HF (wf_type_sub _ _ _ _ _ Hw' HB)) as HBg.
    pose proof (wf_type_comp _ _ _ _ _ _ _ HF Hw' HB) as EBg.
    pose proof (wt_sub _ _ _ _ _ HF (wt_var _ _ _ HE (lookup_here x B E))) as HMB.
    exists b. split; [eapply ee_sub; [apply es_wk|exact Eb]|].
    exact (Hconv _ _ _ _ _ _ _ _ HBg EBg (exp_eq_refl _ _ _ HMB) HB').
  - match goal with Hlook : ctx_lookup y ?U E, Hneq : y <> x |- _ =>
      rename Hlook into Hlookup; simpl in EV; rewrite (proj2 (Nat.eqb_neq _ _) Hneq) in EV
    end.
    destruct ((proj2 (proj2 HS_tail)) _ _ _ Hlookup EV) as (c & Ec & HRc).
    exists c. split; [eapply ee_sub; [apply es_wk|exact Ec]|].
    destruct (wf_lookup_type _ _ _ (wf_exp_ctx _ _ _ HB) Hlookup) as (l & HTy).
    pose proof (ws_weaken _ _ _ HE) as Hw'.
    pose proof (wf_type_sub _ _ _ _ _ HF (wf_type_sub _ _ _ _ _ Hw' HTy)) as HBg.
    pose proof (wf_type_comp _ _ _ _ _ _ _ HF Hw' HTy) as EBg.
    pose proof (wt_var _ _ _ (wf_exp_ctx _ _ _ HB) Hlookup) as HVy.
    eapply Hconv; [exact HBg|exact EBg| |exact HRc].
    eapply we_trans.
    + exact (wf_exp_eq_conv _ _ _ _ _ _ (we_comp _ _ _ _ _ _ _ HF Hw' HVy) HBg EBg).
    + exact (we_sub _ _ _ _ _ _ _ (we_wk _ _ _ _ _ Hx' HE Hlookup) (sub_eq_refl _ _ _ HF)).
Qed.

Lemma realizing_substitution_map_context P D E F f :
  realizing_substitution_map P D E f -> realizing_context_map P E F ->
  realizing_substitution_map P D F f.
Proof.
  intros Hf Hctx G g r HR.
  destruct (Hf _ _ _ HR) as (s & Ef & HM).
  exists s. split; [exact Ef|exact (Hctx _ _ _ HM)].
Qed.

Lemma glued_lambda_readback G D f r A x B M i a C R :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A)::D) B M ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) B M ->
  realizing_substitution glued_term G D f r -> eval_exp A r a -> type_at i a a R ->
  candidate_at i a C -> candidate_type C G (explicit A f) ->
  value_realizes G (explicit (pi A x B) f) (d_pi a r x B) (explicit (fn A x M) f) (d_fn r x M).
Proof.
  intros Hx HA HB HM HRA HRM Hf Ea HT HC HCA E g Hw.
  set (h := compose f g). set (z := fresh (root_scope E)).
  pose proof (fresh_new E) as Hz.
  pose proof (context_weakening_sub _ _ _ Hw) as Hg.
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
    glued_term_respects_weakening Hf Hw) as Hh.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hh) HA) as HA'.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hg (proj1 Hf) HA) as EAh.
  pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
    (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HA' (we_sym _ _ _ _ EAh)) as HC'.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HA') HA') as HEz.
  destruct (context_weakening_head_eq _ _ _ _ Hz HA') as (Hwz & EQ).
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ HEz) HA') as HU.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ (context_weakening_sub _ _ _ Hwz) EQ
    (exp_eq_refl _ _ _ HA')) as HE.
  assert (HCode : glued_type ((z,explicit A h)::E) (explicit (explicit A h) weaken) a).
  { exists i,C. split; [exact HC|].
    exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HC' Hwz) HU HE). }
  pose proof (all_glued_types_reflect _ _ _ _ _ HCode (ex_intro _ i (ex_intro _ R HT))
    (wt_var _ _ _ HEz (lookup_here _ _ _)) (neutral_realizes_head _ _ _ _ Hz HA')
    (neutral_var_related (length (root_scope E)))) as HRvar.
  pose proof (proj2 (proj2 (type_at_readback _ _ _ _ HT)) _ _
    (neutral_var_related (length (root_scope E)))) as Hn.
  pose proof (realizing_substitution_rename_lift _ _ _ _ _ _ _ _ _ _ _ _ _
    glued_term_respects_equations glued_term_respects_weakening Hh Hx Hz HA Ea HT Hn HRvar) as HL.
  destruct (HRM _ _ _ HL) as (b & v & Eb & Ev & HRv).
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hh) as (a0 & C0 & Ea0 & _ & _ & HRA').
  assert (a0 = a) by eauto using eval_exp_unique. subst a0.
  destruct (type_realizes_here _ _ _ _ HA' HRA') as (WA & RA & EA).
  destruct (value_realizes_here _ _ _ _ _ (wt_sub _ _ _ _ _ (proj1 HL) HM)
    (glued_term_readable _ _ _ _ _ HRv)) as (WM & RM & EM).
  exists (nf_fn WA z WM). split.
  - exact (rn_fn _ _ _ _ _ _ _ _ _ _ RA (ea_fn _ _ _ _ _ Ev) Eb RM).
  - pose proof (wt_pi _ _ _ _ _ Hx HA HB) as HP.
    pose proof (wt_fn _ _ _ _ _ _ Hx HA HM) as HF.
    eapply (wf_eq_sub_comp_transport _ _ _ _ _ _ _ _ _ _
      (proj1 Hf) Hg (proj1 Hh) (sub_eq_refl _ _ _ (proj1 Hh)) HP HF).
    eapply we_trans; [exact (wf_exp_eq_fn_sub_fresh _ _ _ _ _ _ _ _ _ Hz Hx (proj1 Hh) HA HB HM)|].
    eapply wf_exp_eq_conv;
      [exact (we_fn _ _ _ _ _ _ _ _ Hz HA' EA EM)|exact (wf_type_sub _ _ _ _ _ (proj1 Hh) HP)|].
    exact (we_sym _ _ _ _ (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx (proj1 Hh) HA HB)).
Qed.

Lemma wf_application_congruence_under_sub G D f A x B M N P i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_sub G D f ->
  wf_exp_eq G (explicit (pi A x B) f) M N -> wf_exp G (explicit A f) P ->
  wf_exp_eq G (explicit B (extend f x P)) (NamedSurface.app M P) (NamedSurface.app N P).
Proof.
  intros Hx HA HB Hf HM HP.
  pose proof (fresh_new G) as Hz.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hf HA HB) as HE.
  pose proof (wf_exp_eq_conv _ _ _ _ _ _ HM (wt_pi _ _ _ _ _ Hz HA' HB') HE) as HM'.
  eapply wf_exp_eq_conv.
  - exact (we_app _ _ _ _ _ _ _ _ _ Hz HA' HB' HM' (exp_eq_refl _ _ _ HP)).
  - exact (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hx Hf HA HP) HB).
  - exact (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hx Hf HA HB HP).
Qed.

Lemma glued_realizing_function D A x B M i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A)::D) B M ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_term glued_term ((x,A)::D) B M -> realizing_term glued_term D (pi A x B) (fn A x M).
Proof.
  intros Hx HA HB HM HRA HRB HRM G f r Hf.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a & C & Ea & HC & HCA & HRa).
  pose proof (proj1 (proj2 Hf)) as Hr.
  pose proof (proj1 Hf) as HF.
  destruct (semantic_type_of_eval _ _ _ _ _ HA Hr Ea) as (R & HT).
  pose proof (evaluated_closure_has_candidate _ _ _ _ _ _ _ _ Hr Ea HT HB) as Hcl.
  destruct (glued_pi_sigma_candidates _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HRA HRB Hf Ea HC HT HCA)
    as (HRpi & _ & HPi & _).
  set (S := closure_candidate (lower_candidates i) i r x B).
  set (PV := function_candidate a r x B C S).
  set (code := d_pi a r x B).
  pose proof (sc_function _ _ _ _ _ _ _ _ _ HT HC Hcl) as HCPi.
  pose proof (wt_pi _ _ _ _ _ Hx HA HB) as HP.
  pose proof (wt_fn _ _ _ _ _ _ Hx HA HM) as HFn.
  pose proof (ee_pi A x B r a Ea) as EP.
  destruct (well_typed_terms_are_valid _ _ _ HFn _ _ Hr) as
    (p & p' & j & V & v & v' & Ep & Ep' & HTv & Ev & Ev' & Hvv).
  assert (p = code) by eauto using eval_exp_unique. subst p.
  assert (p' = code) by eauto using eval_exp_unique. subst p'.
  assert (v = d_fn r x M) by (eapply eval_exp_unique; [exact Ev|apply ee_fn]). subst v.
  assert (v' = d_fn r x M) by (eapply eval_exp_unique; [exact Ev'|apply ee_fn]). subst v'.
  assert (Hinh : inhabits_semantic_type code (d_fn r x M)) by (exists j,V; auto).
  pose proof (glued_lambda_readback _ _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HM HRA HRM Hf Ea HT HC HCA) as HREAD.
  exists code,(d_fn r x M). split; [exact EP|]. split; [apply ee_fn|].
  exists i,(stable_candidate code PV). split; [exact HCPi|].
  split; [exact HPi|]. split; [exact HREAD|]. split; [exact Hinh|].
  intros E g T N k Hw HTy ET HN EN.
  set (h := compose f g).
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
    glued_term_respects_weakening Hf Hw) as Hh.
  pose proof (context_weakening_sub _ _ _ Hw) as Hg.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hh) HA) as HA'.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hg HF HA) as EAh.
  pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
    (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HA' (we_sym _ _ _ _ EAh)) as HC'.
  pose proof (stable_candidate_type_here _ _ _ _
    (stable_type_convert _ _ _ _ _ _ (stable_type_weaken _ _ _ _ _ _ HPi Hw) HTy ET)) as [Hread HTview].
  pose proof (value_realizes_respects_equations _ _ _ _ _ _ _ _ HTy ET EN
    (value_realizes_weaken _ _ _ _ _ _ _ (wt_sub _ _ _ _ _ HF HFn) Hw HREAD)) as HREAD'.
  split; [exact Hread|]. split; [exact HTview|]. split; [exact HN|]. split; [exact HREAD'|].
  split; [exact Hinh|].
  set (z := fresh (root_scope E)). pose proof (fresh_new E) as Hz.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx (proj1 Hh) HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx (proj1 Hh) HA HB) as EP'.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hg HF HP) as EPh.
  assert (ETp : wf_exp_eq E (typ (Nat.max k i)) T (explicit (pi A x B) h)).
  { eapply we_trans; [apply we_sym; exact (wf_type_eq_cumul _ _ _ _ _ ET (Nat.le_max_l k i))|].
    apply we_sym. exact (wf_type_eq_cumul _ _ _ _ _ EPh (Nat.le_max_r k i)). }
  assert (EFp : wf_exp_eq E (explicit (pi A x B) h) (explicit (fn A x M) h) N).
  { eapply we_trans; [exact (we_comp _ _ _ _ _ _ _ Hg HF HFn)|].
    exact (wf_exp_eq_conv _ _ _ _ _ _ EN
      (wf_type_cumul _ _ _ _ (wf_type_sub _ _ _ _ _ (proj1 Hh) HP) (Nat.le_max_r k i)) ETp). }
  exists (explicit A h),z,(explicit B (rename_lift h x z)),(Nat.max k i).
  repeat split; try assumption.
  - exact (wf_type_cumul _ _ _ _ HA' (Nat.le_max_r k i)).
  - exact (wf_type_cumul _ _ _ _ HB' (Nat.le_max_r k i)).
  - exact (we_trans _ _ _ _ _ ETp (wf_type_eq_cumul _ _ _ _ _ EP' (Nat.le_max_r k i))).
  - intros H q P n Hweak HPn HCP.
    pose proof (context_weakening_sub _ _ _ Hweak) as Hq.
    pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
      glued_term_respects_weakening Hh Hweak) as Hhq.
    pose proof (wf_type_sub _ _ _ _ _ (proj1 Hhq) HA) as HAq.
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hq (proj1 Hh) HA) as EAq.
    pose proof (wf_exp_conv _ _ _ _ _ HPn HAq (we_sym _ _ _ _ EAq)) as HPn'.
    pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC HCP HAq
      (we_sym _ _ _ _ EAq) (exp_eq_refl _ _ _ HPn')) as HCP'.
    assert (Harg : glued_term H (explicit A (compose h q)) a P n) by (exists i,C; auto).
    pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ Harg)) as Hnn.
    pose proof (realizing_beta_application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
      Hhq Hx HA HB HM HPn' Ea HT Hnn Harg HRM) as (b & v0 & Eb & Ev0 & Hv).
    destruct (Hcl _ Hnn) as (b' & Q & Eb' & HQ & HEq).
    assert (b' = b) by eauto using eval_exp_unique. subst b'.
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hq (proj1 Hh) HP) as HPq.
    assert (EFq : wf_exp_eq H (explicit (pi A x B) (compose h q))
      (explicit (fn A x M) (compose h q)) (explicit N q)).
    { eapply we_trans; [exact (we_comp _ _ _ _ _ _ _ Hq (proj1 Hh) HFn)|].
      exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sub _ _ _ _ _ _ _ EFp (sub_eq_refl _ _ _ Hq))
        (wf_type_sub _ _ _ _ _ (proj1 Hhq) HP) (we_sym _ _ _ _ HPq)). }
    pose proof (wf_application_congruence_under_sub _ _ _ _ _ _ _ _ _ _ Hx HA HB (proj1 Hhq) EFq HPn') as EApp.
    pose proof (ws_ext _ _ _ _ _ _ _ Hz Hq HA' HPn) as Hqz.
    pose proof (rename_lift_apply _ _ _ _ _ _ _ _ _ _ Hx Hz (proj1 Hh) Hq HA HPn) as Hlift.
    pose proof (wf_type_sub _ _ _ _ _ Hqz HB') as HOutput.
    assert (EOutput : wf_exp_eq H (typ i) (explicit B (extend (compose h q) x P))
      (explicit (explicit B (rename_lift h x z)) (extend q z P))).
    { eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ Hqz HL HB)].
      apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ Hqz HL) Hlift (exp_eq_refl _ _ _ HB)). }
    exists v0. split; [exact Ev0|]. apply (proj2 HEq).
    exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HQ (glued_term_at _ _ _ _ _ _ _ HQ Hv)
      HOutput EOutput (wf_exp_eq_conv _ _ _ _ _ _ EApp HOutput EOutput)).
Qed.

Lemma glued_projects_realizers G D f r A x B F a m i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_substitution glued_term G D f r -> eval_exp A r a ->
  wf_exp G (explicit (sigma A x B) f) F -> glued_term G (explicit (sigma A x B) f) (d_sigma a r x B) F m ->
  projects_realizers glued_term G A x B f a r F m.
Proof.
  intros Hx HA HB HRA HRB Hf Ea HMF Hrm.
  pose proof (proj1 Hf) as HF.
  pose proof (proj1 (proj2 Hf)) as Hr.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a0 & C & Ea0 & HC & HCA & HRA').
  assert (a0 = a) by eauto using eval_exp_unique. subst a0.
  destruct (semantic_type_of_eval _ _ _ _ _ HA Hr Ea) as (R & HT).
  pose proof (evaluated_closure_has_candidate _ _ _ _ _ _ _ _ Hr Ea HT HB) as Hcl.
  pose proof (sc_pair _ _ _ _ _ _ _ _ _ HT HC Hcl) as HCsigma.
  destruct (stable_candidate_term_here _ _ _ _ _ _ HMF
    (glued_term_at _ _ _ _ _ _ _ HCsigma Hrm))
    as (_ & _ & _ & _ & _ & U & y & D0 & k & Hy & HU & HD0 & Esig & HCU & Hproj).
  pose proof (proj1 (wf_sub_ctx _ _ _ HF)) as HG.
  destruct (Hproj _ _ (cw_id _ HG)) as (u & v & Eu & Ev & Hfu & Hsv).
  pose proof (wt_sigma _ _ _ _ _ Hy HU HD0) as HSig.
  pose proof (wf_exp_conv _ _ _ _ _ HMF HSig Esig) as HM'.
  pose proof (wt_fst _ _ _ _ _ _ Hy HU HD0 HM') as Hfst.
  pose proof (we_fst _ _ _ _ _ _ _ Hy HU HD0 (we_id _ _ _ HM')) as EF.
  pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC Hfu HU (we_id _ _ _ HU) EF) as Hfu'.
  destruct (readable_types_agree _ _ _ _ _ _ HT
    (semantic_candidate_type_readable _ _ _ _ HC _ _ HCU)
    (semantic_candidate_type_readable _ _ _ _ HC _ _ HCA)) as (q & HA' & EQ).
  pose proof (wf_exp_conv _ _ _ _ _ Hfst HA' EQ) as Hfst'.
  assert (HFst : glued_term G (explicit A f) a (fst_tm F) u).
  { exists i,C. split; [exact HC|].
    exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC Hfu' HA' EQ (exp_eq_refl _ _ _ Hfst')). }
  pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ HFst)) as Huu.
  destruct (Hcl _ Huu) as (b & T & Eb & HTb & HTq).
  pose proof (proj2 (proj2 HTq _ _ _ _) Hsv) as HTs.
  pose proof (glued_realizing_binder_type _ _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HRB Hf Ea HT Huu Hfst' HFst)
    as (b' & T' & Eb' & HTb' & HTB).
  assert (b' = b) by eauto using eval_exp_unique. subst b'.
  pose proof (er_cons _ _ _ x _ _ _ _ _ _ _ Hr Ea Ea HT Huu) as Hr'.
  destruct (semantic_type_of_eval _ _ _ _ _ HB Hr' Eb) as (Q & HTqq).
  destruct (readable_types_agree _ _ _ _ _ _ HTqq
    (semantic_candidate_type_readable _ _ _ _ HTb _ _
      (proj1 (semantic_candidate_term_readable _ _ _ _ HTb _ _ _ _ HTs)))
    (semantic_candidate_type_readable _ _ _ _ HTb' _ _ HTB)) as (l & HB' & EB).
  pose proof (we_snd _ _ _ _ _ _ _ Hy HU HD0 (we_id _ _ _ HM')) as ES.
  exists u,b,v. split; [exact Eu|]. split; [exact Eb|]. split; [exact Ev|]. split; [exact HFst|].
  exists i,T. split; [exact HTb|].
  exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HTb HTs HB' EB
    (wf_exp_eq_conv _ _ _ _ _ _ ES HB' EB)).
Qed.

Lemma glued_realizing_projections D A x B M i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_exp D (sigma A x B) M ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_term glued_term D (sigma A x B) M ->
  realizing_term glued_term D A (fst_tm M) /\
  realizing_term glued_term D (inst B x (fst_tm M)) (snd_tm M).
Proof.
  intros Hx HA HB HM HRA HRB HRM.
  eapply realizing_term_projections;
    [exact glued_term_respects_equations|exact Hx|exact HA|exact HB|exact HM|].
  intros G f r a m Hf Ea EM.
  destruct (HRM _ _ _ Hf) as (p & m0 & Ep & Em0 & Hrm).
  assert (p = d_sigma a r x B) by (eapply eval_exp_unique; [exact Ep|now constructor]). subst p.
  assert (m0 = m) by eauto using eval_exp_unique. subst m0.
  exact (glued_projects_realizers _ _ _ _ _ _ _ _ _ _ _
    Hx HA HB HRA HRB Hf Ea (wt_sub _ _ _ _ _ (proj1 Hf) HM) Hrm).
Qed.

Lemma glued_realizing_alpha D A B M N :
  wf_exp D A M -> alpha [] A B -> alpha [] M N ->
  realizing_term glued_term D A M -> realizing_term glued_term D B N.
Proof.
  intros HM Etype Eterm HR G f r Hf.
  destruct (HR _ _ _ Hf) as (a & m & Ea & Em & H).
  destruct (eval_exp_alpha_empty _ _ _ _ Etype Ea) as (b & Eb & Eab).
  destruct (eval_exp_alpha_empty _ _ _ _ Eterm Em) as (n & En & Emn).
  destruct (glued_term_inhabits _ _ _ _ _ H) as (i & R & Hta & Hm).
  destruct (type_at_alpha _ _ _ _ Hta) as [Halpha Hchange].
  destruct (Hchange _ _ (ad_same _) Eab) as (S & Htb & Hrs).
  pose proof (Halpha _ _ _ _ (ad_same m) Emn Hm) as Hmn.
  pose proof (glued_term_related _ _ _ _ _ _ _ _ _ Htb (proj1 (Hrs _ _) Hmn) H) as H'.
  destruct (wf_exp_type _ _ _ HM) as (j & HA).
  pose proof (wt_alpha _ _ _ _ _ HA (exp_alpha_refl _) Etype) as HB.
  pose proof (we_alpha _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HA) (exp_alpha_refl _) (exp_alpha_refl _) Etype) as EQ.
  pose proof (proj1 Hf) as HF.
  pose proof (wf_type_sub _ _ _ _ _ HF HB) as HTy.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HF (sub_eq_refl _ _ _ HF) EQ) as EQ'.
  exists b,n. split; [exact Eb|]. split; [exact En|].
  eapply glued_term_respects_equations; [exact HTy|exact EQ'| |exact H'].
  exact (we_alpha _ _ _ _ _ _ _ (exp_eq_refl _ _ _ (wt_sub _ _ _ _ _ HF HM))
    (alpha_explicit_same_sub _ _ _ Etype) (exp_alpha_refl _) (alpha_explicit_same_sub _ _ _ Eterm)).
Qed.

Lemma wf_subtype_target G A B : wf_subtyp G A B -> exists i, wf_exp G (typ i) B.
Proof.
  intro H. induction H; eauto using wt_pi, wt_sigma, wt_univ.
Qed.

Lemma glued_subtype_trans D A B C :
  wf_subtyp D A B -> realizing_subtype glued_term D A B -> realizing_subtype glued_term D B C ->
  realizing_subtype glued_term D A C.
Proof.
  intros H. exact (realizing_subtype_trans _ _ _ _ _ H (wf_subtype_target _ _ _ H)).
Qed.

Lemma glued_realizing_refl D A M i :
  wf_exp D (typ i) A -> wf_exp D A M ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term D A M ->
  realizing_term glued_term D (eq_ty A M M) (refl_tm A M).
Proof.
  intros HA HM HRA HRM G f r Hf.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a & C & Ea & HC & HCA & HRA').
  destruct (HRM _ _ _ Hf) as (a' & m & Ea' & EM & HRm).
  assert (a' = a) by eauto using eval_exp_unique. subst a'.
  pose proof (proj1 Hf) as HF.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HAF.
  pose proof (wt_sub _ _ _ _ _ HF HM) as HMF.
  pose proof (wt_refl _ _ _ _ HA HM) as HR.
  pose proof (we_refl_sub _ _ _ _ _ _ HF HA HM) as ER.
  pose proof (we_eq_sub _ _ _ _ _ _ _ HF HA HM HM) as ET.
  pose proof (value_realizes_refl _ _ _ _ _ _ HAF HMF HRA' (glued_term_readable _ _ _ _ _ HRm)) as Hread0.
  pose proof (wf_type_sub _ _ _ _ _ HF (wt_eq _ _ _ _ _ HA HM HM)) as HTy.
  pose proof (value_realizes_respects_equations _ _ _ _ _ _ _ _ HTy (we_sym _ _ _ _ ET)
    (we_sym _ _ _ _ ER) Hread0) as Hread.
  pose proof (sc_identity _ _ _ m m _ HC) as Hcode.
  destruct (glued_type_evaluates _ _ _ _ _ _ (wt_eq _ _ _ _ _ HA HM HM)
    (glued_realizing_identity_type _ _ _ _ _ HA HM HM HRA HRM HRM) Hf) as (b & T & Eb & HT & HCT & _).
  assert (b = d_eq a m m) by (eapply eval_exp_unique; [exact Eb|now constructor]). subst b.
  pose proof (proj1 (proj1 (candidates_at_levels_equivalent _ _ _ _ _ HT Hcode) _ _) HCT) as HCT'.
  destruct (semantic_type_of_eval _ _ _ _ _ HA (proj1 (proj2 Hf)) Ea) as (R & Hsem).
  pose proof (semantic_inhabitant_relation _ _ _ _ Hsem (glued_term_inhabits _ _ _ _ _ HRm)) as Hmm.
  assert (Hv : inhabits_semantic_type (d_eq a m m) (d_refl m)).
  { exists i,(equality_values R m m m m). split; [now apply st_eq|now apply ev_refl]. }
  exists (d_eq a m m),(d_refl m). split; [now constructor|]. split; [now constructor|].
  exists i,(stable_candidate (d_eq a m m) (identity_candidate a m m C)).
  split; [exact Hcode|].
  split; [exact HCT'|]. split; [exact Hread|]. split; [exact Hv|].
  intros E g U P j Hw HU EQ HP EP.
  pose proof (context_weakening_sub _ _ _ Hw) as Hg.
  destruct (stable_candidate_type_here _ _ _ _
    (stable_type_convert _ _ _ _ _ _ (stable_type_weaken _ _ _ _ _ _ HCT' Hw) HU EQ)) as [Hrd Hview].
  split; [exact Hrd|]. split; [exact Hview|]. split; [exact HP|].
  split.
  - exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HU EQ EP
      (value_realizes_weaken _ _ _ _ _ _ _ (wt_sub _ _ _ _ _ HF HR) Hw Hread)).
  - split; [exact Hv|]. right.
    pose proof (wf_type_sub _ _ _ _ _ Hg HAF) as HAg.
    pose proof (wt_sub _ _ _ _ _ Hg HMF) as HMg.
    exists (explicit (explicit A f) g),(explicit (explicit M f) g),m,i.
    split; [exact HAg|]. split; [exact HMg|].
    split.
    + exact (semantic_candidate_term_weaken _ _ _ _ _ _ _ _ _ _ HC
        (glued_term_at _ _ _ _ _ _ _ HC HRm) Hw HMF).
    + split; [reflexivity|].
      eapply we_trans; [exact (we_sym _ _ _ _ EP)|].
      eapply wf_exp_eq_conv; [|exact HU|exact EQ].
      eapply we_trans; [exact (we_sub _ _ _ _ _ _ _ ER (sub_eq_refl _ _ _ Hg))|].
      eapply wf_exp_eq_conv.
      * exact (we_refl_sub _ _ _ _ _ _ Hg HAF HMF).
      * exact (wf_type_sub _ _ _ _ _ Hg HTy).
      * apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ Hg (sub_eq_refl _ _ _ Hg) ET).
Qed.

Lemma substituted_sigma_projections G D f A x B M i :
  new D x -> wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp G (explicit (sigma A x B) f) M ->
  wf_exp G (explicit A f) (fst_tm M) /\
  wf_exp G (explicit B (extend f x (fst_tm M))) (snd_tm M).
Proof.
  intros Hx Hf HA HB HM.
  pose proof (fresh_new G) as Hz.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hf HA HB) as HE.
  pose proof (wf_exp_conv _ _ _ _ _ HM (wt_sigma _ _ _ _ _ Hz HA' HB') HE) as HM'.
  pose proof (wt_fst _ _ _ _ _ _ Hz HA' HB' HM') as HF.
  split; [exact HF|].
  exact (wf_exp_conv _ _ _ _ _ (wt_snd _ _ _ _ _ _ Hz HA' HB' HM')
    (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hx Hf HA HF) HB)
    (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hx Hf HA HB HF)).
Qed.

Lemma substituted_sigma_projection_congruence G D f A x B M N i :
  new D x -> wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp G (explicit (sigma A x B) f) M -> wf_exp G (explicit (sigma A x B) f) N ->
  wf_exp_eq G (explicit (sigma A x B) f) M N ->
  wf_exp_eq G (explicit A f) (fst_tm M) (fst_tm N) /\
  wf_exp_eq G (explicit B (extend f x (fst_tm M))) (snd_tm M) (snd_tm N) /\
  wf_exp_eq G (typ i) (explicit B (extend f x (fst_tm M))) (explicit B (extend f x (fst_tm N))).
Proof.
  intros Hx Hf HA HB HM HN HE.
  pose proof (fresh_new G) as Hz.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hf HA HB) as HS.
  pose proof (wt_sigma _ _ _ _ _ Hz HA' HB') as HT.
  pose proof (wf_exp_eq_conv _ _ _ _ _ _ HE HT HS) as HE'.
  pose proof (we_fst _ _ _ _ _ _ _ Hz HA' HB' HE') as EF.
  pose proof (proj1 (substituted_sigma_projections _ _ _ _ _ _ _ _ Hx Hf HA HB HM)) as HF.
  pose proof (ws_ext _ _ _ _ _ _ _ Hx Hf HA HF) as Harg.
  split; [exact EF|]. split.
  - exact (wf_exp_eq_conv _ _ _ _ _ _ (we_snd _ _ _ _ _ _ _ Hz HA' HB' HE')
      (wf_type_sub _ _ _ _ _ Harg HB) (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hx Hf HA HB HF)).
  - exact (wf_type_eq_sub _ _ _ _ _ _ _ Harg (wse_ext _ _ _ _ _ _ _ _ _ Hx
      (sub_eq_refl _ _ _ Hf) HA EF) (exp_eq_refl _ _ _ HB)).
Qed.

Lemma pair_beta_under_substitution G D f A x B M N i :
  new D x -> wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp D A M -> wf_exp D (inst B x M) N ->
  let p := explicit (pair M A N x B) f in
  wf_exp_eq G (explicit A f) (fst_tm p) (explicit M f) /\
  wf_exp_eq G (typ i) (explicit (inst B x M) f) (explicit B (extend f x (fst_tm p))) /\
  wf_exp_eq G (explicit B (extend f x (fst_tm p))) (snd_tm p) (explicit N f).
Proof.
  intros Hx Hf HA HB HM HN p.
  pose proof (wt_pair _ _ _ _ _ _ _ Hx HA HB HM HN) as HF.
  pose proof (we_fst_sub _ _ _ _ _ _ _ _ Hx Hf HA HB HF) as E1.
  pose proof (we_sub _ _ _ _ _ _ _ (we_fst_beta _ _ _ _ _ _ _ Hx HA HB HM HN) (sub_eq_refl _ _ _ Hf)) as E2.
  pose proof (we_trans _ _ _ _ _ (we_sym _ _ _ _ E1) E2) as EF.
  split; [exact EF|].
  pose proof (ws_ext _ _ _ _ _ _ _ Hx Hf HA (wt_sub _ _ _ _ _ Hf HM)) as HextM.
  assert (Etype : wf_exp_eq G (typ i) (explicit (inst B x M) f) (explicit B (extend f x (fst_tm p)))).
  { eapply we_trans; [exact (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx Hf HA HB HM)|].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ HextM
      (wse_ext _ _ _ _ _ _ _ _ _ Hx (sub_eq_refl _ _ _ Hf) HA (we_sym _ _ _ _ EF))
      (exp_eq_refl _ _ _ HB)). }
  split; [exact Etype|].
  pose proof (proj1 (substituted_sigma_projections _ _ _ _ _ _ _ _ Hx Hf HA HB
    (wt_sub _ _ _ _ _ Hf HF))) as Hp.
  pose proof (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hx Hf HA Hp) HB) as HT.
  eapply we_trans; [exact (we_sym _ _ _ _ (we_snd_sub _ _ _ _ _ _ _ _ Hx Hf HA HB HF))|].
  exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sub _ _ _ _ _ _ _
    (we_snd_beta _ _ _ _ _ _ _ Hx HA HB HM HN) (sub_eq_refl _ _ _ Hf)) HT Etype).
Qed.

Lemma pair_introduction_projections G D f r A x B M N P i a u b v :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp D A M -> wf_exp D (inst B x M) N -> wf_sub G D f ->
  wf_exp G (explicit (sigma A x B) f) P ->
  wf_exp_eq G (explicit (sigma A x B) f) (explicit (pair M A N x B) f) P ->
  eval_exp B ((x,u)::r) b ->
  glued_term G (explicit A f) a (explicit M f) u ->
  glued_term G (explicit (inst B x M) f) b (explicit N f) v ->
  glued_term G (explicit A f) a (fst_tm P) u /\
  glued_term G (explicit B (extend f x (fst_tm P))) b (snd_tm P) v.
Proof.
  intros Hx HA HB HM HN Hf HP EQ Eb Hu Hv.
  pose proof (wt_pair _ _ _ _ _ _ _ Hx HA HB HM HN) as HMF.
  pose proof (wt_sub _ _ _ _ _ Hf HMF) as HM'.
  destruct (pair_beta_under_substitution _ _ _ _ _ _ _ _ _ Hx Hf HA HB HM HN) as (EF & ET & ES).
  destruct (substituted_sigma_projection_congruence _ _ _ _ _ _ _ _ _ Hx Hf HA HB HM' HP EQ)
    as (EF' & ES' & ET').
  pose proof (proj1 (substituted_sigma_projections _ _ _ _ _ _ _ _ Hx Hf HA HB HP)) as Hfst.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hx Hf HA Hfst) HB) as HB'.
  split.
  - exact (glued_term_respects_equations _ _ _ _ _ _ _ _ HA' (exp_eq_refl _ _ _ HA')
      (we_trans _ _ _ _ _ (we_sym _ _ _ _ EF) EF') Hu).
  - exact (glued_term_respects_equations _ _ _ _ _ _ _ _ HB' (we_trans _ _ _ _ _ ET ET')
      (wf_exp_eq_conv _ _ _ _ _ _
        (we_trans _ _ _ _ _ (we_sym _ _ _ _ ES) ES') HB' ET') Hv).
Qed.

Lemma glued_realizing_pair D A x B M N i :
  new D x -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp D A M -> wf_exp D (inst B x M) N ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_term glued_term D A M -> realizing_term glued_term D (inst B x M) N ->
  realizing_term glued_term D (sigma A x B) (pair M A N x B).
Proof.
  intros Hx HA HB HM HN HRA HRB HRM HRN G f r Hf.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a & C & Ea & HC & HCA & HRA').
  destruct (HRM _ _ _ Hf) as (a0 & u & Ea0 & EM & HRu).
  destruct (HRN _ _ _ Hf) as (b0 & v & Eb0 & EN & HRv).
  assert (a0 = a) by eauto using eval_exp_unique. subst a0.
  pose proof (proj1 Hf) as HF.
  pose proof (proj1 (proj2 Hf)) as Hr.
  destruct (semantic_type_of_eval _ _ _ _ _ HA Hr Ea) as (R & HT).
  pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ HRu)) as Huu.
  pose proof (evaluated_closure_has_candidate _ _ _ _ _ _ _ _ Hr Ea HT HB) as Hcl.
  destruct (Hcl _ Huu) as (b & T & Eb & HTb & HTq).
  assert (b0 = b) by (eapply eval_exp_unique; [exact Eb0|exact (eval_inst _ _ _ _ _ _ EM Eb)]). subst b0.
  set (S := closure_candidate (lower_candidates i) i r x B).
  set (code := d_sigma a r x B).
  set (s := sigma A x B).
  set (p := pair M A N x B).
  pose proof (wt_sigma _ _ _ _ _ Hx HA HB) as Hs.
  pose proof (wt_pair _ _ _ _ _ _ _ Hx HA HB HM HN) as Hp.
  pose proof (sc_pair _ _ _ _ _ _ _ _ _ HT HC Hcl) as HCs.
  destruct (glued_pi_sigma_candidates _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HRA HRB Hf Ea HC HT HCA)
    as (_ & HRs & _ & HCT).
  assert (Hinh : inhabits_semantic_type code (d_pair u v)).
  { destruct (well_typed_terms_are_valid _ _ _ Hp _ _ Hr) as
      (c & c' & j & V & w & w' & Ec & Ec' & HV & Ew & Ew' & Hww).
    assert (c = code) by (eapply eval_exp_unique; [exact Ec|now apply ee_sigma]). subst c.
    assert (c' = code) by (eapply eval_exp_unique; [exact Ec'|now apply ee_sigma]). subst c'.
    assert (w = d_pair u v) by (eapply eval_exp_unique; [exact Ew|now apply ee_pair]). subst w.
    assert (w' = d_pair u v) by (eapply eval_exp_unique; [exact Ew'|now apply ee_pair]). subst w'.
    exists j,V. auto. }
  assert (Hproj : forall E h P, realizing_substitution glued_term E D h r ->
    wf_exp E (explicit s h) P -> wf_exp_eq E (explicit s h) (explicit p h) P ->
    glued_term E (explicit A h) a (fst_tm P) u /\
    glued_term E (explicit B (extend h x (fst_tm P))) b (snd_tm P) v).
  { intros E h P Hh HP EQ.
    destruct (HRM _ _ _ Hh) as (a1 & u1 & Ea1 & EM1 & HV1).
    destruct (HRN _ _ _ Hh) as (b1 & v1 & Eb1 & EN1 & HV2).
    assert (a1 = a) by eauto using eval_exp_unique. subst a1.
    assert (u1 = u) by eauto using eval_exp_unique. subst u1.
    assert (b1 = b) by (eapply eval_exp_unique; [exact Eb1|exact (eval_inst _ _ _ _ _ _ EM Eb)]). subst b1.
    assert (v1 = v) by eauto using eval_exp_unique. subst v1.
    exact (pair_introduction_projections _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HM HN (proj1 Hh) HP EQ Eb HV1 HV2). }
  assert (Hread : value_realizes G (explicit s f) code (explicit p f) (d_pair u v)).
  { intros E g Hw. set (h := compose f g). set (z := fresh (root_scope E)).
    pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
      glued_term_respects_weakening Hf Hw) as Hh.
    pose proof (proj1 Hh) as HH.
    pose proof (fresh_new E) as Hz.
    pose proof (wf_type_sub _ _ _ _ _ HH HA) as HA'.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx HH HA) as HL.
    pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
    pose proof (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hx HH HA HB) as ES.
    pose proof (wt_sigma _ _ _ _ _ Hz HA' HB') as HS.
    pose proof (wt_sub _ _ _ _ _ HH Hp) as Hpair.
    pose proof (wf_exp_conv _ _ _ _ _ Hpair HS ES) as Hpair'.
    pose proof (wt_fst _ _ _ _ _ _ Hz HA' HB' Hpair') as Hfst.
    pose proof (wt_snd _ _ _ _ _ _ Hz HA' HB' Hpair') as Hsnd.
    pose proof (wf_type_inst _ _ _ _ _ _ _ Hz HA' HB' Hfst) as HBs.
    pose proof (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hx HH HA HB Hfst) as ESnd.
    destruct (Hproj _ _ _ Hh Hpair (exp_eq_refl _ _ _ Hpair)) as (HRfst & HRsnd).
    pose proof (value_realizes_subtyp _ _ _ _ _ _ _ (glued_term_readable _ _ _ _ _ HRsnd) HBs
      (wst_eq _ _ _ _ HBs (we_sym _ _ _ _ ESnd))) as HRs'.
    destruct (value_realizes_here _ _ _ _ _ Hfst (glued_term_readable _ _ _ _ _ HRfst)) as (U & RU & EU).
    destruct (value_realizes_here _ _ _ _ _ Hsnd HRs') as (V & RV & EV).
    destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hh) as (a1 & C1 & Ea1 & HC1 & HCA1 & HRA1).
    assert (a1 = a) by eauto using eval_exp_unique. subst a1.
    destruct (type_realizes_here _ _ _ _ HA' HRA1) as (WA & RA & EA).
    destruct (glued_fibre_at_fresh _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz HA HB HRB Hh Ea HC1 HT HCA1)
      as (c & Ec & HRB1).
    destruct (type_realizes_here _ _ _ _ HB' HRB1) as (WB & RB & EB).
    exists (nf_pair U WA V z WB). split.
    - exact (rn_sigma _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA Ec RB (ef_pair _ _) (es_pair _ _) Eb RU RV).
    - eapply (wf_eq_sub_comp_transport _ _ _ _ _ _ _ _ _ _
        HF Hg HH (sub_eq_refl _ _ _ HH) Hs Hp).
      eapply wf_exp_eq_conv; [|exact (wf_type_sub _ _ _ _ _ HH Hs)|exact (we_sym _ _ _ _ ES)].
      eapply we_trans; [exact (we_sigma_eta _ _ _ _ _ _ Hz HA' HB' Hpair')|].
      exact (we_pair _ _ _ _ _ _ _ _ _ _ _ Hz HA' EA EB EU EV). }
  exists code,(d_pair u v). split; [exact (ee_sigma _ _ _ _ _ Ea)|]. split; [now apply ee_pair|].
  exists i,(stable_candidate code (pair_candidate a r x B C S)).
  split; [exact HCs|]. split; [exact HCT|]. split; [exact Hread|]. split; [exact Hinh|].
  intros E g A0 P j Hw HA0 EQ HP EP.
  pose proof (context_weakening_sub _ _ _ Hw) as Hg.
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
    glued_term_respects_weakening Hf Hw) as Hh.
  set (h := compose f g).
  pose proof (proj1 Hh) as HH.
  destruct (stable_candidate_type_here _ _ _ _
    (stable_type_convert _ _ _ _ _ _ (stable_type_weaken _ _ _ _ _ _ HCT Hw) HA0 EQ)) as (Hread0 & Hshape).
  split; [exact Hread0|]. split; [exact Hshape|]. split; [exact HP|].
  split; [exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HA0 EQ EP
      (value_realizes_weaken _ _ _ _ _ _ _ (wt_sub _ _ _ _ _ HF Hp) Hw Hread))|].
  split; [exact Hinh|].
  set (z := fresh (root_scope E)). pose proof (fresh_new E) as Hz.
  pose proof (wf_type_sub _ _ _ _ _ HH HA) as HA'.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx HH HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wf_type_comp _ _ _ _ _ _ _ Hg HF Hs) as ESh.
  assert (E0 : wf_exp_eq E (typ (Nat.max j i)) A0 (explicit s h)).
  { eapply we_trans; [apply we_sym; exact (wf_type_eq_cumul _ _ _ _ _ EQ (Nat.le_max_l j i))|].
    apply we_sym. exact (wf_type_eq_cumul _ _ _ _ _ ESh (Nat.le_max_r j i)). }
  pose proof (wf_type_cumul _ _ _ _ (wf_type_sub _ _ _ _ _ HH Hs) (Nat.le_max_r j i)) as HTs.
  pose proof (wf_exp_conv _ _ _ _ _ HP HTs E0) as HP'.
  assert (EP' : wf_exp_eq E (explicit s h) (explicit p h) P).
  { eapply we_trans; [exact (we_comp _ _ _ _ _ _ _ Hg HF Hp)|].
    exact (wf_exp_eq_conv _ _ _ _ _ _ EP HTs E0). }
  exists (explicit A h),z,(explicit B (rename_lift h x z)),(Nat.max j i).
  repeat split; try assumption.
  - exact (wf_type_cumul _ _ _ _ HA' (Nat.le_max_r j i)).
  - exact (wf_type_cumul _ _ _ _ HB' (Nat.le_max_r j i)).
  - exact (we_trans _ _ _ _ _ E0
      (wf_type_eq_cumul _ _ _ _ _ (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hx HH HA HB) (Nat.le_max_r j i))).
  - pose proof (wf_type_comp _ _ _ _ _ _ _ Hg HF HA) as EAh.
    exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HA' (we_sym _ _ _ _ EAh)).
  - intros H q Hweak.
    pose proof (context_weakening_sub _ _ _ Hweak) as Hq.
    pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
      glued_term_respects_weakening Hh Hweak) as Hhq.
    pose proof (proj1 Hhq) as HHq.
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hq HH Hs) as ESq.
    pose proof (wf_type_sub _ _ _ _ _ HHq Hs) as HSp.
    pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hq HP') HSp (we_sym _ _ _ _ ESq)) as Hpq.
    assert (EPq : wf_exp_eq H (explicit s (compose h q)) (explicit p (compose h q)) (explicit P q)).
    { eapply we_trans; [exact (we_comp _ _ _ _ _ _ _ Hq HH Hp)|].
      exact (wf_exp_eq_conv _ _ _ _ _ _ (we_sub _ _ _ _ _ _ _ EP' (sub_eq_refl _ _ _ Hq))
        HSp (we_sym _ _ _ _ ESq)). }
    destruct (Hproj _ _ _ Hhq Hpq EPq) as (Hf' & Hs').
    destruct (substituted_sigma_projections _ _ _ _ _ _ _ _ Hx HHq HA HB Hpq) as (HFst & HSnd).
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hq HH HA) as EAq.
    pose proof (wf_type_sub _ _ _ _ _ Hq HA') as HAq.
    pose proof (wf_exp_conv _ _ _ _ _ HFst HAq EAq) as HFst'.
    pose proof (ws_ext _ _ _ _ _ _ _ Hz Hq HA' HFst') as Hqz.
    pose proof (rename_lift_apply _ _ _ _ _ _ _ _ _ _ Hx Hz HH Hq HA HFst') as Hlift.
    pose proof (wf_type_sub _ _ _ _ _ Hqz HB') as HBq.
    assert (EBq : wf_exp_eq H (typ i) (explicit B (extend (compose h q) x (fst_tm (explicit P q))))
      (explicit (explicit B (rename_lift h x z)) (extend q z (fst_tm (explicit P q))))).
    { eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ Hqz HL HB)].
      apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ Hqz HL) Hlift (exp_eq_refl _ _ _ HB)). }
    exists u,v. split; [apply ef_pair|]. split; [apply es_pair|]. split.
    + exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC (glued_term_at _ _ _ _ _ _ _ HC Hf')
        HAq EAq (exp_eq_refl _ _ _ HFst')).
    + apply (proj2 HTq).
      exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HTb (glued_term_at _ _ _ _ _ _ _ HTb Hs')
        HBq EBq (exp_eq_refl _ _ _ (wf_exp_conv _ _ _ _ _ HSnd HBq EBq))).
Qed.

Lemma glued_convert_domain G D f A A' a a' N n i R :
  wf_sub G D f -> wf_exp D (typ i) A' -> wf_exp_eq D (typ i) A A' ->
  type_at i a a' R -> wf_exp G (explicit A f) N -> glued_term G (explicit A f) a N n ->
  wf_exp G (explicit A' f) N /\ glued_term G (explicit A' f) a' N n.
Proof.
  intros Hf HA' HE HT HN H.
  destruct (glued_term_inhabits _ _ _ _ _ H) as (j & Q & HQ & Hn).
  pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HQ HT _ _) Hn) as HR.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA') as HT'.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) HE) as E.
  pose proof (wf_exp_conv _ _ _ _ _ HN HT' E) as HN'.
  split; [exact HN'|].
  exact (glued_term_respects_equations _ _ _ _ _ _ _ _ HT' E (exp_eq_refl _ _ _ HN')
    (glued_term_related _ _ _ _ _ _ _ _ _ HT HR H)).
Qed.

Lemma glued_application_typing G D f A x B F N i :
  new D x -> wf_sub G D f -> wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
  wf_exp G (explicit (pi A x B) f) F -> wf_exp G (explicit A f) N ->
  wf_exp G (explicit B (extend f x N)) (NamedSurface.app F N).
Proof.
  intros Hx Hf HA HB HF HN.
  pose proof (fresh_new G) as Hz.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hf HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ Hf HA) as HA'.
  pose proof (wf_type_sub _ _ _ _ _ HL HB) as HB'.
  pose proof (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hf HA HB) as EP.
  pose proof (wf_exp_conv _ _ _ _ _ HF (wt_pi _ _ _ _ _ Hz HA' HB') EP) as HF'.
  exact (wf_exp_conv _ _ _ _ _ (wt_app _ _ _ _ _ _ _ Hz HA' HB' HF' HN)
    (wf_type_sub _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hx Hf HA HN) HB)
    (wf_type_inst_lift _ _ _ _ _ _ _ _ _ _ Hz Hx Hf HA HB HN)).
Qed.

Lemma covariant_application G D f r A A' x B B' F a a' m i R :
  new D x -> wf_exp D (typ i) A -> wf_exp D (typ i) A' -> wf_exp_eq D (typ i) A A' ->
  wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A')::D) (typ i) B' ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_term glued_term ((x,A')::D) (typ i) B' ->
  realizing_subtype glued_term ((x,A')::D) B B' ->
  realizing_substitution glued_term G D f r ->
  eval_exp A r a -> eval_exp A' r a' -> type_at i a a' R ->
  wf_exp G (explicit (pi A x B) f) F -> glued_term G (explicit (pi A x B) f) (d_pi a r x B) F m ->
  applies_realizers glued_term G A' x B' f a' r F m.
Proof.
  intros Hx HA HA' EAA HB HB' HRA HRB HRB' Hcast Hf Ea Ea' HT HF HRF N n HN Hp Harg.
  pose proof (proj1 Hf) as HFsub.
  destruct (type_at_type_swap _ _ _ _ HT) as (R' & HT' & _).
  destruct (glued_convert_domain _ _ _ _ _ _ _ _ _ _ _ HFsub HA (we_sym _ _ _ _ EAA) HT' HN Harg)
    as (HN0 & Harg0).
  destruct (glued_applies_realizers _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HRA HRB Hf Ea HF HRF
    _ _ HN0 (glued_term_inhabits _ _ _ _ _ Harg0) Harg0) as (b & v & Eb & Ev & Hrv).
  destruct Hp as (j & Q & HQ & Hn).
  pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
    Hf Hx HA' HN Ea' HQ Hn Harg) as HE.
  destruct (glued_type_evaluates _ _ _ _ _ _ HB' HRB' HE) as (b' & C' & Eb' & HCb' & HTb' & _).
  exists b',v. split; [exact Eb'|]. split; [exact Ev|].
  exact (Hcast _ _ _ _ _ _ _ HE Eb Eb'
    (glued_application_typing _ _ _ _ _ _ _ _ _ Hx HFsub HA HB HF HN0)
    (glued_term_inhabits _ _ _ _ _ Hrv) Hrv).
Qed.

Lemma covariant_projections G D f r A A' x B B' F a a' m i R :
  new D x -> wf_exp D (typ i) A -> wf_exp D (typ i) A' -> wf_exp_eq D (typ i) A A' ->
  wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A')::D) (typ i) B' ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term ((x,A)::D) (typ i) B ->
  realizing_term glued_term ((x,A')::D) (typ i) B' ->
  realizing_subtype glued_term ((x,A')::D) B B' ->
  realizing_substitution glued_term G D f r ->
  eval_exp A r a -> eval_exp A' r a' -> type_at i a a' R ->
  wf_exp G (explicit (sigma A x B) f) F -> glued_term G (explicit (sigma A x B) f) (d_sigma a r x B) F m ->
  projects_realizers glued_term G A' x B' f a' r F m.
Proof.
  intros Hx HA HA' EAA HB HB' HRA HRB HRB' Hcast Hf Ea Ea' HT HF HRF.
  destruct (glued_projects_realizers _ _ _ _ _ _ _ _ _ _ _ Hx HA HB HRA HRB Hf Ea HF HRF)
    as (u & b & v & Eu & Eb & Ev & Hu & Hv).
  pose proof (proj1 Hf) as HFsub.
  destruct (substituted_sigma_projections _ _ _ _ _ _ _ _ Hx HFsub HA HB HF) as (HFst & HSnd).
  destruct (glued_convert_domain _ _ _ _ _ _ _ _ _ _ _ HFsub HA' EAA HT HFst Hu) as (HFst' & Hu').
  destruct (glued_term_inhabits _ _ _ _ _ Hu') as (j & Q & HQ & Hn).
  pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
    Hf Hx HA' HFst' Ea' HQ Hn Hu') as HE.
  destruct (glued_type_evaluates _ _ _ _ _ _ HB' HRB' HE) as (b' & C' & Eb' & HCb' & HTb' & _).
  exists u,b',v. split; [exact Eu|]. split; [exact Eb'|]. split; [exact Ev|].
  split; [exact Hu'|].
  exact (Hcast _ _ _ _ _ _ _ HE Eb Eb' HSnd
    (glued_term_inhabits _ _ _ _ _ Hv) Hv).
Qed.

Lemma semantic_subtype_inhabitant D A B r a b m :
  wf_subtyp D A B -> environments_related D r r -> eval_exp A r a -> eval_exp B r b ->
  inhabits_semantic_type a m -> inhabits_semantic_type b m.
Proof.
  intros HS Hr Ea Eb (k & Q & HQ & Hm).
  destruct (well_typed_subtypes_are_valid _ _ _ HS) as (i & j & H).
  destruct (H _ _ Hr) as (a1 & a2 & b1 & b2 & R & V & Ea1 & Ea2 & Eb1 & Eb2 & HR & HV & Hmap).
  assert (a1 = a) by eauto using eval_exp_unique. subst a1.
  assert (a2 = a) by eauto using eval_exp_unique. subst a2.
  assert (b1 = b) by eauto using eval_exp_unique. subst b1.
  assert (b2 = b) by eauto using eval_exp_unique. subst b2.
  exists j,V. split; [exact HV|].
  exact (Hmap _ _ (proj1 (type_at_same_left _ _ _ _ _ _ _ HQ HR _ _) Hm)).
Qed.

Lemma quote_fresh_argument G A a z i j C R :
  new G z -> wf_exp G (typ i) A -> candidate_at j a C -> candidate_type C G A ->
  type_at j a a R ->
  let H := (z,A)::G in let w := compose identity weaken in
  context_weakening H G w /\
  wf_exp H (explicit A w) (var z) /\
  candidate_term C H (explicit A w) (var z) (reflect_at a (root_scope G)) /\
  wf_sub_eq H H (extend w z (var z)) identity.
Proof.
  intros Hz HA HC HCA HR. cbv zeta.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HA) HA) as HGz.
  pose proof (ws_weaken _ _ _ HGz) as Hwk.
  destruct (context_weakening_head_eq _ _ _ _ Hz HA) as (Hw & Ew).
  pose proof (context_weakening_sub _ _ _ Hw) as HF.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HT.
  pose proof (wf_type_sub _ _ _ _ _ Hwk HA) as HU.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HF Ew (exp_eq_refl _ _ _ HA)) as Ety.
  pose proof (wt_var _ _ _ HGz (lookup_here _ _ _)) as Hv.
  pose proof (wf_exp_conv _ _ _ _ _ Hv HT (we_sym _ _ _ _ Ety)) as Hv'.
  split; [exact Hw|]. split; [exact Hv'|]. split.
  - assert (HCT : glued_type ((z,A)::G) (explicit A weaken) a).
    { exists j,C. split; [exact HC|].
      exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
        (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HU Ety). }
    pose proof (all_glued_types_reflect _ _ _ _ _ HCT (ex_intro _ j (ex_intro _ R HR)) Hv
      (neutral_realizes_head _ _ _ _ Hz HA) (neutral_var_related (length (root_scope G)))) as HRv.
    exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC (glued_term_at _ _ _ _ _ _ _ HC HRv)
      HT (we_sym _ _ _ _ Ety) (exp_eq_refl _ _ _ Hv')).
  - eapply wse_trans; [|exact (wf_sub_eq_rename_head_same _ _ _ _ Hz HA)].
    exact (wse_ext _ _ _ _ _ _ _ _ _ Hz Ew HA (exp_eq_refl _ _ _ Hv')).
Qed.

Lemma quote_function_from_actions G A z B T M m a r x D j i C S R :
  z = fresh (root_scope G) ->
  wf_exp G (typ j) A -> wf_exp ((z,A)::G) (typ j) B ->
  wf_exp G (typ j) T -> wf_exp_eq G (typ j) T (pi A z B) -> wf_exp G T M ->
  candidate_at i a C -> candidate_type C G A -> type_at i a a R ->
  (forall n, R n n -> exists b H, eval_exp D ((x,n)::r) b /\ candidate_at i b H /\
    candidates_equivalent H (S n)) ->
  function_actions C S G A z B M m ->
  exists W, read_nf (root_scope G) (d_dom (d_pi a r x D) m) W /\ wf_exp_eq G T M (nf_to_exp W).
Proof.
  intros Hz HA HB HT ET HM HC HCA HR Hcl Hfun. subst z.
  set (z := fresh (root_scope G)).
  pose proof (fresh_new G) as Hz.
  destruct (quote_fresh_argument _ _ _ _ _ _ _ _ Hz HA HC HCA HR) as (Hw & Hvar & Hrv & Eeta).
  set (n := reflect_at a (root_scope G)).
  pose proof (semantic_inhabitant_relation _ _ _ _ HR (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ Hrv)) as Hnn.
  destruct (Hcl _ Hnn) as (b & K & Eb & HK & HKeq).
  destruct (Hfun _ _ _ _ Hw Hvar Hrv) as (v & Ev & Hv0).
  pose proof (glued_term_readable _ _ _ _ _
    (ex_intro _ i (ex_intro _ K (conj HK (proj2 (proj2 HKeq _ _ _ _) Hv0))))) as HV.
  pose proof (wt_pi _ _ _ _ _ Hz HA HB) as HPi.
  pose proof (wf_exp_conv _ _ _ _ _ HM HPi ET) as HM'.
  pose proof (wf_fn_eta_body _ _ _ _ _ _ Hz HA HB HM') as Hbody.
  destruct (context_weakening_head_eq _ _ _ _ Hz HA) as (_ & Ew).
  pose proof (context_weakening_sub _ _ _ Hw) as Hw'.
  pose proof (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ Hw'))) as Hwk.
  pose proof (wf_type_sub _ _ _ _ _ Hwk HA) as HAw.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ Hw' Ew (exp_eq_refl _ _ _ HA)) as EAw.
  pose proof (wf_exp_conv _ _ _ _ _ Hvar HAw EAw) as HVw.
  pose proof (wf_type_sub _ _ _ _ _ Hwk HPi) as HPw.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ Hw' Ew (exp_eq_refl _ _ _ HPi)) as EPw.
  pose proof (wf_exp_eq_conv _ _ _ _ _ _ (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM') Ew) HPw EPw) as EMw.
  pose proof (wf_application_congruence_under_sub _ _ _ _ _ _ _ _ _ _ Hz HA HB Hwk EMw HVw) as EApp.
  assert (EB : wf_exp_eq ((z,A)::G) (typ j)
    (explicit B (extend (compose identity weaken) z (var z))) B).
  { eapply we_trans; [|exact (we_id _ _ _ HB)].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hz Hw' HA Hvar) Eeta (exp_eq_refl _ _ _ HB)). }
  pose proof (wf_exp_eq_conv _ _ _ _ _ _ EApp HB
    (we_sym _ _ _ _ (wf_type_eq_rename_head_same _ _ _ _ _ _ Hz HA HB))) as EBapp.
  pose proof (value_realizes_respects_equations _ _ _ _ _ _ _ _ HB EB EBapp HV) as HV'.
  destruct (value_realizes_here _ _ _ _ _ Hbody HV') as (WM & RM & EM).
  destruct (semantic_candidate_type_readable _ _ _ _ HC _ _ HCA) as (k & HAu & HRA).
  destruct (type_realizes_here _ _ _ _ HAu HRA) as (WA & RA & EA).
  exists (nf_fn WA z WM). split; [eapply rn_fn; eassumption|].
  simpl. eapply wf_exp_eq_conv; [|exact HT|exact (we_sym _ _ _ _ ET)].
  eapply we_trans; [exact (we_eta _ _ _ _ _ _ Hz HA HB HM')|].
  exact (we_fn _ _ _ _ _ _ _ _ Hz HAu EA EM).
Qed.

Lemma quote_pair_from_actions G A z B T M m a r x D j i C S R :
  z = fresh (root_scope G) ->
  wf_exp G (typ j) A -> wf_exp ((z,A)::G) (typ j) B ->
  wf_exp G (typ j) T -> wf_exp_eq G (typ j) T (sigma A z B) -> wf_exp G T M ->
  candidate_at i a C -> candidate_type C G A -> type_at i a a R ->
  (forall n, R n n -> exists b H, eval_exp D ((x,n)::r) b /\ candidate_at i b H /\
    candidates_equivalent H (S n)) ->
  (forall H f N n, context_weakening H G f -> wf_exp H (explicit A f) N ->
    candidate_term C H (explicit A f) N n -> candidate_type (S n) H (explicit B (extend f z N))) ->
  pair_actions C S G A z B M m ->
  exists W, read_nf (root_scope G) (d_dom (d_sigma a r x D) m) W /\ wf_exp_eq G T M (nf_to_exp W).
Proof.
  intros Hz HA HB HT ET HM HC HCA HR Hcl Hfib Hpair. subst z.
  set (z := fresh (root_scope G)).
  pose proof (fresh_new G) as Hz.
  pose proof (wt_sigma _ _ _ _ _ Hz HA HB) as HS.
  pose proof (wf_exp_conv _ _ _ _ _ HM HS ET) as HM'.
  pose proof (wt_fst _ _ _ _ _ _ Hz HA HB HM') as HFst.
  pose proof (wt_snd _ _ _ _ _ _ Hz HA HB HM') as HSnd.
  destruct (Hpair _ _ (cw_id _ (wf_exp_ctx _ _ _ HA))) as (u & v & Eu & Ev & Hu & Hv).
  pose proof (semantic_inhabitant_relation _ _ _ _ HR (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ Hu)) as Huu.
  destruct (Hcl _ Huu) as (b & K & Eb & HK & HKeq).
  pose proof (we_fst _ _ _ _ _ _ _ Hz HA HB (we_id _ _ _ HM')) as EF.
  pose proof (we_snd _ _ _ _ _ _ _ Hz HA HB (we_id _ _ _ HM')) as ES.
  pose proof (wf_type_inst _ _ _ _ _ _ _ Hz HA HB HFst) as HTs.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ (ws_id _ (wf_exp_ctx _ _ _ HA)) HM')
    HS (we_id _ _ _ HS)) as HMid.
  pose proof (wt_fst _ _ _ _ _ _ Hz HA HB HMid) as H0.
  pose proof (wf_eq_inst _ _ _ _ _ _ _ _ Hz HA HB H0 EF) as Etype.
  pose proof (value_realizes_respects_equations _ _ _ _ _ _ _ _ HA (we_id _ _ _ HA) EF
    (proj2 (semantic_candidate_term_readable _ _ _ _ HC _ _ _ _ Hu))) as HRu.
  pose proof (value_realizes_respects_equations _ _ _ _ _ _ _ _ HTs Etype
    (wf_exp_eq_conv _ _ _ _ _ _ ES HTs Etype)
    (proj2 (semantic_candidate_term_readable _ _ _ _ HK _ _ _ _ (proj2 (proj2 HKeq _ _ _ _) Hv)))) as HRv.
  destruct (value_realizes_here _ _ _ _ _ HFst HRu) as (U & RU & EU).
  destruct (value_realizes_here _ _ _ _ _ HSnd HRv) as (V & RV & EV).
  destruct (quote_fresh_argument _ _ _ _ _ _ _ _ Hz HA HC HCA HR) as (Hw & Hvar & Hrv & Eeta).
  pose proof (semantic_inhabitant_relation _ _ _ _ HR (semantic_candidate_term_inhabits _ _ _ _ HC _ _ _ _ Hrv)) as Hnn.
  destruct (Hcl _ Hnn) as (c & Q & Ec & HQ & HQeq).
  pose proof (proj2 (proj1 HQeq _ _) (Hfib _ _ _ _ Hw Hvar Hrv)) as HCB.
  assert (EB : wf_exp_eq ((z,A)::G) (typ j) (explicit B (extend (compose identity weaken) z (var z))) B).
  { eapply we_trans; [|exact (we_id _ _ _ HB)].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_ext _ _ _ _ _ _ _ Hz (context_weakening_sub _ _ _ Hw) HA Hvar)
      Eeta (exp_eq_refl _ _ _ HB)). }
  pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HQ HCB HB EB) as HCbody.
  destruct (semantic_candidate_type_readable _ _ _ _ HC _ _ HCA) as (k & HAu & HRA).
  destruct (semantic_candidate_type_readable _ _ _ _ HQ _ _ HCbody) as (l & HBv & HRB).
  destruct (type_realizes_here _ _ _ _ HAu HRA) as (WA & RA & EA).
  destruct (type_realizes_here _ _ _ _ HBv HRB) as (WB & RB & EQB).
  exists (nf_pair U WA V z WB). split; [eapply rn_sigma; eassumption|].
  simpl. eapply wf_exp_eq_conv; [|exact HT|exact (we_sym _ _ _ _ ET)].
  eapply we_trans; [exact (we_sigma_eta _ _ _ _ _ _ Hz HA HB HM')|].
  exact (we_pair _ _ _ _ _ _ _ _ _ _ _ Hz (wf_type_cumul _ _ _ _ HAu (Nat.le_max_l k l))
    (wf_type_eq_cumul _ _ _ _ _ EA (Nat.le_max_l k l)) (wf_type_eq_cumul _ _ _ _ _ EQB (Nat.le_max_r k l)) EU EV).
Qed.

Lemma covariant_subject_under_weakening P G D E H f g q r A B F T N a m i j :
  realization_respects_equations P -> realization_respects_weakening P ->
  realizing_substitution P G D f r -> context_weakening E G g -> context_weakening H E q ->
  wf_exp D (typ i) A -> wf_exp D (typ i) B -> wf_subtyp D A B ->
  wf_exp G (explicit A f) F -> P G (explicit A f) a F m ->
  wf_exp E (typ j) T -> wf_exp E T N ->
  wf_exp_eq E (typ j) (explicit (explicit B f) g) T ->
  wf_exp_eq E T (explicit F g) N ->
  let h := compose (compose f g) q in
  let F' := explicit (explicit F g) q in
  realizing_substitution P H D h r /\
  wf_exp H (explicit A h) F' /\ P H (explicit A h) a F' m /\
  wf_exp H (explicit B h) F' /\ wf_exp H (explicit B h) (explicit N q) /\
  wf_exp_eq H (explicit B h) F' (explicit N q).
Proof.
  intros Hconv Hweak Hf Hg Hq HA HB Hsub HF HFreal HT HN ET EN. cbv zeta.
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ Hconv Hweak Hf Hg) as Hfg.
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ Hconv Hweak Hfg Hq) as Hfgq.
  pose proof (context_weakening_sub _ _ _ Hg) as Hwg.
  pose proof (context_weakening_sub _ _ _ Hq) as Hwq.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hfg) HA) as HA1.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hfgq) HA) as HA2.
  pose proof (we_sym _ _ _ _ (wf_type_comp _ _ _ _ _ _ _ Hwg (proj1 Hf) HA)) as EA1.
  pose proof (we_sym _ _ _ _ (wf_type_comp _ _ _ _ _ _ _ Hwq (proj1 Hfg) HA)) as EA2.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hwg HF) HA1 EA1) as HF1.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hwq HF1) HA2 EA2) as HF2.
  pose proof (Hconv _ _ _ _ _ _ _ _ HA1 EA1 (exp_eq_refl _ _ _ HF1)
    (Hweak _ _ _ _ _ _ _ HF Hg HFreal)) as HR1.
  pose proof (Hconv _ _ _ _ _ _ _ _ HA2 EA2 (exp_eq_refl _ _ _ HF2)
    (Hweak _ _ _ _ _ _ _ HF1 Hq HR1)) as HR2.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hfgq) HB) as HTB.
  pose proof (wt_subtyp _ _ _ _ _ HF2 HTB (wf_subtyp_under_sub _ _ _ Hsub _ _ (proj1 Hfgq))) as HF2'.
  assert (EW : wf_exp_eq H (typ (Nat.max j i)) (explicit T q) (explicit B (compose (compose f g) q))).
  { eapply we_trans.
    - apply we_sym. exact (wf_type_eq_cumul _ _ _ _ _
        (wf_type_eq_sub _ _ _ _ _ _ _ Hwq (sub_eq_refl _ _ _ Hwq) ET) (Nat.le_max_l j i)).
    - apply wf_type_eq_cumul with (i := i); [|apply Nat.le_max_r].
      eapply we_trans.
      + apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ Hwq (sub_eq_refl _ _ _ Hwq)
          (wf_type_comp _ _ _ _ _ _ _ Hwg (proj1 Hf) HB)).
      + apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hwq (proj1 Hfg) HB). }
  pose proof (wf_type_cumul _ _ _ _ HTB (Nat.le_max_r j i)) as HB'.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ Hwq HN) HB' EW) as HN'.
  exact (conj Hfgq (conj HF2 (conj HR2 (conj HF2' (conj HN'
    (wf_exp_eq_conv _ _ _ _ _ _ (we_sub _ _ _ _ _ _ _ EN (sub_eq_refl _ _ _ Hwq)) HB' EW)))))).
Qed.

Lemma type_equality_evaluates_related D A B r a b i :
  wf_exp_eq D (typ i) A B -> environments_related D r r -> eval_exp A r a -> eval_exp B r b ->
  exists R, type_at i a b R.
Proof.
  intros HE Hr Ea Eb.
  pose proof (fixed_to_valid _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 syntax_validity)))) _ _ _ _ HE)) as HV.
  destruct (valid_type_evaluations _ _ _ _ _ _ HV Hr) as (a' & b' & R & Ea' & Eb' & HT).
  assert (a' = a) by eauto using eval_exp_unique. subst a'.
  assert (b' = b) by eauto using eval_exp_unique. subst b'.
  now exists R.
Qed.

Lemma glued_covariant_function D A A' x B B' i :
  new D x -> wf_exp D (typ i) A -> wf_exp D (typ i) A' -> wf_exp_eq D (typ i) A A' ->
  wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A')::D) (typ i) B' ->
  wf_subtyp ((x,A')::D) B B' -> realizing_subtype glued_term ((x,A')::D) B B' ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term D (typ i) A' ->
  realizing_term glued_term ((x,A)::D) (typ i) B -> realizing_term glued_term ((x,A')::D) (typ i) B' ->
  realizing_subtype glued_term D (pi A x B) (pi A' x B').
Proof.
  intros Hx HA HA' EAA HB HB' Hsub Hcast HRA HRA' HRB HRB' G f r c d F m Hf Ec Ed HF Hp HGF.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a0 & C0 & EA & HC0 & HCA0 & HRa0).
  destruct (glued_type_evaluates _ _ _ _ _ _ HA' HRA' Hf) as (a1 & C & EA' & HC & HCA & HRa).
  assert (c = d_pi a0 r x B) by (eapply eval_exp_unique; [exact Ec|now constructor]). subst c.
  assert (d = d_pi a1 r x B') by (eapply eval_exp_unique; [exact Ed|now constructor]). subst d.
  pose proof (proj1 Hf) as HFsub. pose proof (proj1 (proj2 Hf)) as Hr.
  destruct (type_equality_evaluates_related _ _ _ _ _ _ _ EAA Hr EA EA') as (V & HV).
  destruct (semantic_type_of_eval _ _ _ _ _ HA' Hr EA') as (R & HT).
  pose proof (evaluated_closure_has_candidate _ _ _ _ _ _ _ _ Hr EA' HT HB') as Hcl.
  destruct (glued_pi_sigma_candidates _ _ _ _ _ _ _ _ _ _ _ Hx HA' HB' HRA' HRB' Hf EA' HC HT HCA)
    as (HRpi & _ & HCP & _).
  set (b0 := pi A x B). set (b1 := pi A' x B').
  set (c1 := d_pi a1 r x B').
  set (S := closure_candidate (lower_candidates i) i r x B').
  pose proof (wt_pi _ _ _ _ _ Hx HA HB) as HB0.
  pose proof (wt_pi _ _ _ _ _ Hx HA' HB') as HB1.
  pose proof (wst_pi _ _ _ _ _ _ _ Hx HA HA' EAA HB HB' Hsub) as HSub.
  pose proof (wf_type_sub _ _ _ _ _ HFsub HB1) as HBf.
  pose proof (wt_subtyp _ _ _ _ _ HF HBf (wf_subtyp_under_sub _ _ _ HSub _ _ HFsub)) as HF'.
  pose proof (semantic_subtype_inhabitant _ _ _ _ _ _ _ HSub Hr Ec Ed Hp) as Hp'.
  pose proof (sc_function _ _ _ _ _ _ _ _ _ HT HC Hcl) as HCpi.
  assert (Hviews : forall E g T N j, context_weakening E G g ->
    wf_exp E (typ j) T -> wf_exp E T N ->
    wf_exp_eq E (typ j) (explicit (explicit b1 f) g) T -> wf_exp_eq E T (explicit F g) N ->
    let h := compose f g in let z := fresh (root_scope E) in
    wf_exp E (typ (Nat.max i j)) (explicit A' h) /\
    wf_exp ((z,explicit A' h)::E) (typ (Nat.max i j)) (explicit B' (rename_lift h x z)) /\
    wf_exp_eq E (typ (Nat.max i j)) T (pi (explicit A' h) z (explicit B' (rename_lift h x z))) /\
    candidate_type C E (explicit A' h) /\
    function_actions C S E (explicit A' h) z (explicit B' (rename_lift h x z)) N m).
  { intros E g T N j Hw HTy HN ET EN. cbv zeta.
    set (z := fresh (root_scope E)). set (h := compose f g).
    pose proof (fresh_new E) as Hz.
    pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    pose proof (ws_comp _ _ _ _ _ Hg HFsub) as Hh.
    pose proof (wf_type_sub _ _ _ _ _ Hh HA') as HEA.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx Hh HA') as HL.
    pose proof (wf_type_sub _ _ _ _ _ HL HB') as HEB.
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hg HFsub HA') as EAg.
    pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HEA (we_sym _ _ _ _ EAg)) as HCAg.
    assert (ET' : wf_exp_eq E (typ (Nat.max i j)) T (pi (explicit A' h) z (explicit B' (rename_lift h x z)))).
    { eapply we_trans; [apply we_sym; exact (wf_type_eq_cumul _ _ _ _ _ ET (Nat.le_max_r i j))|].
      apply wf_type_eq_cumul with (i := i); [|apply Nat.le_max_l].
      eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hg HFsub HB1)|].
      exact (wf_exp_eq_pi_sub_fresh _ _ _ _ _ _ _ _ Hz Hx Hh HA' HB'). }
    split; [exact (wf_type_cumul _ _ _ _ HEA (Nat.le_max_l i j))|].
    split; [exact (wf_type_cumul _ _ _ _ HEB (Nat.le_max_l i j))|].
    split; [exact ET'|]. split; [exact HCAg|].
    intros H q P n Hw' HPn HCArg.
    destruct (covariant_subject_under_weakening glued_term G D E H f g q r b0 b1 F T N
      (d_pi a0 r x B) m i j glued_term_respects_equations glued_term_respects_weakening
      Hf Hw Hw' HB0 HB1 HSub HF HGF HTy HN ET EN)
      as (Hhq & HF0 & HRF0 & HF1 & HN1 & EN1).
    pose proof (context_weakening_sub _ _ _ Hw') as Hq.
    pose proof (proj1 Hhq) as HHq.
    pose proof (wf_type_sub _ _ _ _ _ HHq HA') as HAq.
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hq Hh HA') as EAq.
    pose proof (wf_exp_conv _ _ _ _ _ HPn HAq (we_sym _ _ _ _ EAq)) as HPn'.
    pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC HCArg HAq
      (we_sym _ _ _ _ EAq) (exp_eq_refl _ _ _ HPn')) as HCP'.
    assert (Harg : glued_term H (explicit A' (compose h q)) a1 P n) by (exists i,C; auto).
    pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ Harg)) as Hnn.
    destruct (covariant_application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx HA HA' EAA HB HB'
      HRA HRB HRB' Hcast Hhq EA EA' HV HF0 HRF0 _ _ HPn'
      (glued_term_inhabits _ _ _ _ _ Harg) Harg) as (b & v & Eb & Ev & Hrv).
    destruct (Hcl _ Hnn) as (b' & Q & Eb' & HQ & HEq).
    assert (b' = b) by eauto using eval_exp_unique. subst b'.
    pose proof (wf_application_congruence_under_sub _ _ _ _ _ _ _ _ _ _ Hx HA' HB' HHq EN1 HPn') as EApp.
    pose proof (ws_ext _ _ _ _ _ _ _ Hz Hq HEA HPn) as Hqz.
    pose proof (rename_lift_apply _ _ _ _ _ _ _ _ _ _ Hx Hz Hh Hq HA' HPn) as Hlift.
    pose proof (wf_type_sub _ _ _ _ _ Hqz HEB) as HOutput.
    assert (EOutput : wf_exp_eq H (typ i) (explicit B' (extend (compose h q) x P))
      (explicit (explicit B' (rename_lift h x z)) (extend q z P))).
    { eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ Hqz HL HB')].
      apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ Hqz HL) Hlift (exp_eq_refl _ _ _ HB')). }
    exists v. split; [exact Ev|]. apply (proj2 HEq).
    exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HQ (glued_term_at _ _ _ _ _ _ _ HQ Hrv)
      HOutput EOutput (wf_exp_eq_conv _ _ _ _ _ _ EApp HOutput EOutput)). }
  assert (Hread : value_realizes G (explicit b1 f) c1 F m).
  { intros E g Hw.
    pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    pose proof (wf_type_sub _ _ _ _ _ Hg HBf) as HTy.
    pose proof (wt_sub _ _ _ _ _ Hg HF') as HM.
    destruct (Hviews _ _ _ _ _ Hw HTy HM (exp_eq_refl _ _ _ HTy) (exp_eq_refl _ _ _ HM)) as
      (HDA & HDB & EP & HCA' & Happ).
    exact (quote_function_from_actions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl HDA HDB
      (wf_type_cumul _ _ _ _ HTy (Nat.le_max_r i i)) EP HM HC HCA' HT Hcl Happ). }
  exists i,(stable_candidate c1 (function_candidate a1 r x B' C S)).
  split; [exact HCpi|].
  split; [exact HCP|]. split; [exact Hread|]. split; [exact Hp'|].
  intros E g T N j Hw HTy ET HN EN.
  destruct (stable_candidate_type_here _ _ _ _
    (stable_type_convert _ _ _ _ _ _ (stable_type_weaken _ _ _ _ _ _ HCP Hw) HTy ET)) as [HRT HTview].
  split; [exact HRT|]. split; [exact HTview|]. split; [exact HN|].
  split; [exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HTy ET EN
    (value_realizes_weaken _ _ _ _ _ _ _ HF' Hw Hread))|]. split; [exact Hp'|].
  destruct (Hviews _ _ _ _ _ Hw HTy HN ET EN) as (HDA & HDB & EP & HCA' & Happ).
  exists (explicit A' (compose f g)),(fresh (root_scope E)),
    (explicit B' (rename_lift (compose f g) x (fresh (root_scope E)))),(Nat.max i j).
  repeat split; try assumption; apply fresh_new.
Qed.

Lemma glued_covariant_pair D A A' x B B' i :
  new D x -> wf_exp D (typ i) A -> wf_exp D (typ i) A' -> wf_exp_eq D (typ i) A A' ->
  wf_exp ((x,A)::D) (typ i) B -> wf_exp ((x,A')::D) (typ i) B' ->
  wf_subtyp ((x,A')::D) B B' -> realizing_subtype glued_term ((x,A')::D) B B' ->
  realizing_term glued_term D (typ i) A -> realizing_term glued_term D (typ i) A' ->
  realizing_term glued_term ((x,A)::D) (typ i) B -> realizing_term glued_term ((x,A')::D) (typ i) B' ->
  realizing_subtype glued_term D (sigma A x B) (sigma A' x B').
Proof.
  intros Hx HA HA' EAA HB HB' Hsub Hcast HRA HRA' HRB HRB' G f r c d F m Hf Ec Ed HF Hp HGF.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA Hf) as (a0 & C0 & EA & HC0 & HCA0 & HRa0).
  destruct (glued_type_evaluates _ _ _ _ _ _ HA' HRA' Hf) as (a1 & C & EA' & HC & HCA & HRa).
  assert (c = d_sigma a0 r x B) by (eapply eval_exp_unique; [exact Ec|now constructor]). subst c.
  assert (d = d_sigma a1 r x B') by (eapply eval_exp_unique; [exact Ed|now constructor]). subst d.
  pose proof (proj1 Hf) as HFsub. pose proof (proj1 (proj2 Hf)) as Hr.
  destruct (type_equality_evaluates_related _ _ _ _ _ _ _ EAA Hr EA EA') as (V & HV).
  destruct (semantic_type_of_eval _ _ _ _ _ HA' Hr EA') as (R & HT).
  pose proof (evaluated_closure_has_candidate _ _ _ _ _ _ _ _ Hr EA' HT HB') as Hcl.
  destruct (glued_pi_sigma_candidates _ _ _ _ _ _ _ _ _ _ _ Hx HA' HB' HRA' HRB' Hf EA' HC HT HCA)
    as (_ & HRsig & _ & HCP).
  set (b0 := sigma A x B). set (b1 := sigma A' x B').
  set (c1 := d_sigma a1 r x B').
  set (S := closure_candidate (lower_candidates i) i r x B').
  pose proof (wt_sigma _ _ _ _ _ Hx HA HB) as HB0.
  pose proof (wt_sigma _ _ _ _ _ Hx HA' HB') as HB1.
  pose proof (wst_sigma _ _ _ _ _ _ _ Hx HA HA' EAA HB HB' Hsub) as HSub.
  pose proof (wf_type_sub _ _ _ _ _ HFsub HB1) as HBf.
  pose proof (wt_subtyp _ _ _ _ _ HF HBf (wf_subtyp_under_sub _ _ _ HSub _ _ HFsub)) as HF'.
  pose proof (semantic_subtype_inhabitant _ _ _ _ _ _ _ HSub Hr Ec Ed Hp) as Hp'.
  pose proof (sc_pair _ _ _ _ _ _ _ _ _ HT HC Hcl) as HCsig.
  assert (Hviews : forall E g T N j, context_weakening E G g ->
    wf_exp E (typ j) T -> wf_exp E T N ->
    wf_exp_eq E (typ j) (explicit (explicit b1 f) g) T -> wf_exp_eq E T (explicit F g) N ->
    let h := compose f g in let z := fresh (root_scope E) in
    wf_exp E (typ (Nat.max i j)) (explicit A' h) /\
    wf_exp ((z,explicit A' h)::E) (typ (Nat.max i j)) (explicit B' (rename_lift h x z)) /\
    wf_exp_eq E (typ (Nat.max i j)) T (sigma (explicit A' h) z (explicit B' (rename_lift h x z))) /\
    candidate_type C E (explicit A' h) /\
    (forall H q P n, context_weakening H E q -> wf_exp H (explicit (explicit A' h) q) P ->
      candidate_term C H (explicit (explicit A' h) q) P n ->
      candidate_type (S n) H (explicit (explicit B' (rename_lift h x z)) (extend q z P))) /\
    pair_actions C S E (explicit A' h) z (explicit B' (rename_lift h x z)) N m).
  { intros E g T N j Hw HTy HN ET EN. cbv zeta.
    set (z := fresh (root_scope E)). set (h := compose f g).
    pose proof (fresh_new E) as Hz.
    pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
      glued_term_respects_weakening Hf Hw) as Hh.
    pose proof (proj1 Hh) as HH.
    pose proof (wf_type_sub _ _ _ _ _ HH HA') as HEA.
    pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx HH HA') as HL.
    pose proof (wf_type_sub _ _ _ _ _ HL HB') as HEB.
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hg HFsub HA') as EAg.
    pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HEA (we_sym _ _ _ _ EAg)) as HCAg.
    assert (ET' : wf_exp_eq E (typ (Nat.max i j)) T (sigma (explicit A' h) z (explicit B' (rename_lift h x z)))).
    { eapply we_trans; [apply we_sym; exact (wf_type_eq_cumul _ _ _ _ _ ET (Nat.le_max_r i j))|].
      apply wf_type_eq_cumul with (i := i); [|apply Nat.le_max_l].
      eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hg HFsub HB1)|].
      exact (wf_exp_eq_sigma_sub_fresh _ _ _ _ _ _ _ _ Hz Hx HH HA' HB'). }
    split; [exact (wf_type_cumul _ _ _ _ HEA (Nat.le_max_l i j))|].
    split; [exact (wf_type_cumul _ _ _ _ HEB (Nat.le_max_l i j))|].
    split; [exact ET'|]. split; [exact HCAg|].
    split; [exact (glued_fibre_under_renamed_lift _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz HA' HB' HRB' Hh EA' HC HT)|].
    intros H q Hw'.
    destruct (covariant_subject_under_weakening glued_term G D E H f g q r b0 b1 F T N
      (d_sigma a0 r x B) m i j glued_term_respects_equations glued_term_respects_weakening
      Hf Hw Hw' HB0 HB1 HSub HF HGF HTy HN ET EN)
      as (Hhq & HF0 & HRF0 & HF1 & HN1 & EN1).
    pose proof (context_weakening_sub _ _ _ Hw') as Hq.
    pose proof (proj1 Hhq) as HHq.
    destruct (covariant_projections _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx HA HA' EAA HB HB'
      HRA HRB HRB' Hcast Hhq EA EA' HV HF0 HRF0) as (u & b' & v & Eu & Eb' & Ev & Hfu & Hsv).
    destruct (substituted_sigma_projection_congruence _ _ _ _ _ _ _ _ _ Hx HHq HA' HB' HF1 HN1 EN1)
      as (EFst & ESnd & EB1).
    destruct (substituted_sigma_projections _ _ _ _ _ _ _ _ Hx HHq HA' HB' HN1) as (HFst & HSnd).
    pose proof (wf_type_comp _ _ _ _ _ _ _ Hq HH HA') as EAq.
    pose proof (wf_type_sub _ _ _ _ _ Hq HEA) as HAq.
    pose proof (wf_exp_conv _ _ _ _ _ HFst HAq EAq) as Hf'.
    pose proof (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HC (glued_term_at _ _ _ _ _ _ _ HC Hfu)
      HAq EAq (wf_exp_eq_conv _ _ _ _ _ _ EFst HAq EAq)) as HCf.
    pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ Hfu)) as Huu.
    destruct (Hcl _ Huu) as (b & Q & Eb & HQ & HEq).
    assert (b' = b) by eauto using eval_exp_unique. subst b'.
    pose proof (ws_ext _ _ _ _ _ _ _ Hz Hq HEA Hf') as Hqz.
    pose proof (rename_lift_apply _ _ _ _ _ _ _ _ _ _ Hx Hz HH Hq HA' Hf') as Hlift.
    pose proof (wf_type_sub _ _ _ _ _ Hqz HEB) as HBq.
    assert (EB2 : wf_exp_eq H (typ i) (explicit B' (extend (compose h q) x (fst_tm (explicit N q))))
      (explicit (explicit B' (rename_lift h x z)) (extend q z (fst_tm (explicit N q))))).
    { eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ Hqz HL HB')].
      apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ Hqz HL) Hlift (exp_eq_refl _ _ _ HB')). }
    pose proof (we_trans _ _ _ _ _ EB1 EB2) as EBq.
    exists u,v. split; [exact Eu|]. split; [exact Ev|]. split; [exact HCf|].
    apply (proj2 HEq).
    exact (semantic_candidate_term_convert _ _ _ _ _ _ _ _ _ _ _ HQ (glued_term_at _ _ _ _ _ _ _ HQ Hsv)
      HBq EBq (wf_exp_eq_conv _ _ _ _ _ _ ESnd HBq EBq)). }
  assert (Hread : value_realizes G (explicit b1 f) c1 F m).
  { intros E g Hw.
    pose proof (context_weakening_sub _ _ _ Hw) as Hg.
    pose proof (wf_type_sub _ _ _ _ _ Hg HBf) as HTy.
    pose proof (wt_sub _ _ _ _ _ Hg HF') as HM.
    destruct (Hviews _ _ _ _ _ Hw HTy HM (exp_eq_refl _ _ _ HTy) (exp_eq_refl _ _ _ HM)) as
      (HDA & HDB & EP & HCA' & Hfib & Hproj).
    exact (quote_pair_from_actions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl HDA HDB
      (wf_type_cumul _ _ _ _ HTy (Nat.le_max_r i i)) EP HM HC HCA' HT Hcl Hfib Hproj). }
  exists i,(stable_candidate c1 (pair_candidate a1 r x B' C S)).
  split; [exact HCsig|].
  split; [exact HCP|]. split; [exact Hread|]. split; [exact Hp'|].
  intros E g T N j Hw HTy ET HN EN.
  destruct (stable_candidate_type_here _ _ _ _
    (stable_type_convert _ _ _ _ _ _ (stable_type_weaken _ _ _ _ _ _ HCP Hw) HTy ET)) as [HRT HTview].
  split; [exact HRT|]. split; [exact HTview|]. split; [exact HN|].
  split; [exact (value_realizes_respects_equations _ _ _ _ _ _ _ _ HTy ET EN
    (value_realizes_weaken _ _ _ _ _ _ _ HF' Hw Hread))|]. split; [exact Hp'|].
  destruct (Hviews _ _ _ _ _ Hw HTy HN ET EN) as (HDA & HDB & EP & HCA' & Hfib & Hproj).
  exists (explicit A' (compose f g)),(fresh (root_scope E)),
    (explicit B' (rename_lift (compose f g) x (fresh (root_scope E)))),(Nat.max i j).
  repeat split; try assumption; apply fresh_new.
Qed.

Lemma glued_realizing_conversion D A B M i :
  wf_exp D A M -> wf_exp D (typ i) B -> wf_exp_eq D (typ i) A B ->
  realizing_term glued_term D A M -> realizing_term glued_term D B M.
Proof.
  intros HM HB EQ. apply realizing_term_subtype; [exact HM|exact (wst_eq _ _ _ _ HB EQ)|].
  now apply glued_subtype_eq with (i := i).
Qed.

Lemma glued_realizing_type_substitution D E f A i :
  wf_sub D E f -> wf_exp E (typ i) A -> realizing_substitution_map glued_term D E f ->
  realizing_term glued_term E (typ i) A -> realizing_term glued_term D (typ i) (explicit A f).
Proof.
  intros Hf HA Hmap HR.
  eapply glued_realizing_conversion.
  - exact (wt_sub _ _ _ _ _ Hf HA).
  - exact (wt_univ _ i (proj1 (wf_sub_ctx _ _ _ Hf))).
  - exact (we_typ_sub _ _ _ i Hf).
  - exact (realizing_term_substitute _ _ _ _ _ _ glued_term_respects_equations Hf HA Hmap HR).
Qed.

Lemma glued_instantiation_map G A x M i :
  new G x -> wf_exp G (typ i) A -> wf_exp G A M -> realizing_term glued_term G A M ->
  realizing_substitution_map glued_term G ((x,A)::G) (extend identity x M).
Proof.
  intros Hx HA HM HR.
  pose proof (ws_id _ (wf_exp_ctx _ _ _ HA)) as HI.
  pose proof (wf_type_sub _ _ _ _ _ HI HA) as HT.
  pose proof (we_sym _ _ _ _ (we_id _ _ _ HA)) as HE.
  eapply realizing_substitution_map_extend; [exact glued_term_respects_equations|exact Hx|exact HI|exact HA| | |].
  - exact (wf_exp_conv _ _ _ _ _ HM HT HE).
  - exact (realizing_substitution_map_id _ _ glued_term_respects_equations).
  - exact (glued_realizing_conversion _ _ _ _ _ HM HT HE HR).
Qed.

Lemma glued_realizing_instantiation_type G A x B M i j :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ j) B -> wf_exp G A M ->
  realizing_term glued_term ((x,A)::G) (typ j) B -> realizing_term glued_term G A M ->
  realizing_term glued_term G (typ j) (inst B x M).
Proof.
  intros Hx HA HB HM HRB HRM. unfold inst.
  exact (glued_realizing_type_substitution _ _ _ _ _ (ws_inst _ _ _ _ _ Hx HA HM) HB
    (glued_instantiation_map _ _ _ _ _ Hx HA HM HRM) HRB).
Qed.

Lemma glued_realizing_eq_result_type G A x y q B U V P i j :
  new_triple G A x y q -> wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
  wf_exp (eq_ctx G A x y q) (typ j) B -> wf_exp G (eq_ty A U V) P ->
  realizing_term glued_term (eq_ctx G A x y q) (typ j) B ->
  realizing_term glued_term G A U -> realizing_term glued_term G A V ->
  realizing_term glued_term G (eq_ty A U V) P ->
  realizing_term glued_term G (typ j) (eq_result B identity x y q U V P).
Proof.
  intros Hx HA HU HV HB HP HRB HRU HRV HRP.
  destruct (wf_eq_result_prefix _ _ _ _ _ _ _ _ Hx HA HU HV) as (Hg & E1 & HQ & E2).
  pose proof (ws_inst _ _ _ _ _ (proj1 Hx) HA HU) as Hf.
  pose proof (glued_instantiation_map _ _ _ _ _ (proj1 Hx) HA HU HRU) as Hmf.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ Hf))) as Hw.
  pose proof (wf_type_sub _ _ _ _ _ Hw HA) as HAw.
  pose proof (wf_type_sub _ _ _ _ _ Hf HAw) as HT1.
  pose proof (wf_type_sub _ _ _ _ _ Hg HQ) as HT2.
  pose proof (glued_realizing_conversion _ _ _ _ _ HV HT1 (we_sym _ _ _ _ E1) HRV) as HRV'.
  pose proof (glued_realizing_conversion _ _ _ _ _ HP HT2 (we_sym _ _ _ _ E2) HRP) as HRP'.
  pose proof (realizing_substitution_map_extend _ _ _ _ _ _ _ _ glued_term_respects_equations
    (proj1 (proj2 Hx)) Hf HAw (wf_exp_conv _ _ _ _ _ HV HT1 (we_sym _ _ _ _ E1)) Hmf HRV') as Hmg.
  pose proof (realizing_substitution_map_extend _ _ _ _ _ _ _ _ glued_term_respects_equations
    (proj2 (proj2 Hx)) Hg HQ (wf_exp_conv _ _ _ _ _ HP HT2 (we_sym _ _ _ _ E2)) Hmg HRP') as Hmq.
  unfold eq_result. exact (glued_realizing_type_substitution _ _ _ _ _
    (wf_eq_result_substitution _ _ _ _ _ _ _ _ _ Hx HA HU HV HP) HB Hmq HRB).
Qed.

Lemma glued_realizing_universe_cumul D A i j :
  i <= j -> wf_exp D (typ i) A -> realizing_term glued_term D (typ i) A ->
  realizing_term glued_term D (typ j) A.
Proof.
  intros Hij HA HR.
  destruct (Nat.eq_dec i j) as [->|Hneq]; [exact HR|].
  pose proof (wf_exp_ctx _ _ _ HA) as HD.
  assert (Hlt : i < j) by lia.
  exact (realizing_term_subtype _ _ _ _ _ HA (wst_univ _ _ _ HD Hlt) (glued_subtype_universe _ _ _ HD Hlt) HR).
Qed.

Definition glued_checked_type G A :=
  exists i, wf_exp G (typ i) A /\ realizing_term glued_term G (typ i) A.

Definition glued_typing G A M :=
  realizing_term glued_term G A M /\ glued_checked_type G A.

Definition glued_context_types G := forall x A, ctx_lookup x A G -> glued_checked_type G A.

Lemma glued_context_types_cons G x A i :
  new G x -> wf_exp G (typ i) A -> realizing_term glued_term G (typ i) A ->
  glued_context_types G -> glued_context_types ((x,A)::G).
Proof.
  intros Hx HA HRA HC y B Hlookup.
  pose proof (wc_cons _ _ _ _ Hx (wf_exp_ctx _ _ _ HA) HA) as HD.
  pose proof (ws_weaken _ _ _ HD) as Hw.
  inversion Hlookup; subst.
  - exists i. split; [exact (wf_type_sub _ _ _ _ _ Hw HA)|].
    exact (glued_realizing_type_substitution _ _ _ _ _ Hw HA
      (realizing_substitution_map_weaken _ _ _ _ glued_term_respects_equations) HRA).
  - match goal with HX : ctx_lookup y ?T G |- _ => destruct (HC _ _ HX) as (j & HT & HRT) end.
    exists j. split; [exact (wf_type_sub _ _ _ _ _ Hw HT)|].
    exact (glued_realizing_type_substitution _ _ _ _ _ Hw HT
      (realizing_substitution_map_weaken _ _ _ _ glued_term_respects_equations) HRT).
Qed.

Lemma glued_checked_universe G i : wf_ctx G -> glued_checked_type G (typ i).
Proof.
  intro HG. exists (S i). split; [exact (wt_univ _ _ HG)|apply glued_realizing_universe].
Qed.

Lemma glued_checked_nat G : wf_ctx G -> glued_checked_type G nat_type.
Proof.
  intro HG. exists 0. split; [exact (wt_nat _ HG)|apply glued_realizing_nat].
Qed.

Lemma glued_checked_pi G A x B i :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (typ i) A -> realizing_term glued_term ((x,A)::G) (typ i) B ->
  glued_checked_type G (pi A x B).
Proof.
  intros Hx HA HB HRA HRB. exists i.
  split; [exact (wt_pi _ _ _ _ _ Hx HA HB)|exact (proj1 (glued_realizing_pi_sigma _ _ _ _ _ Hx HA HB HRA HRB))].
Qed.

Lemma glued_checked_sigma G A x B i :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (typ i) A -> realizing_term glued_term ((x,A)::G) (typ i) B ->
  glued_checked_type G (sigma A x B).
Proof.
  intros Hx HA HB HRA HRB. exists i.
  split; [exact (wt_sigma _ _ _ _ _ Hx HA HB)|exact (proj2 (glued_realizing_pi_sigma _ _ _ _ _ Hx HA HB HRA HRB))].
Qed.

Lemma glued_checked_inst G A x B M i j :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ j) B -> wf_exp G A M ->
  realizing_term glued_term ((x,A)::G) (typ j) B -> realizing_term glued_term G A M ->
  glued_checked_type G (inst B x M).
Proof.
  intros Hx HA HB HM HRB HRM. exists j.
  split; [exact (wf_type_inst _ _ _ _ _ _ _ Hx HA HB HM)|].
  exact (glued_realizing_instantiation_type _ _ _ _ _ _ _ Hx HA HB HM HRB HRM).
Qed.

Lemma glued_checked_alpha G A B :
  alpha [] A B -> glued_checked_type G A -> glued_checked_type G B.
Proof.
  intros EQ (i & HA & HRA).
  exists i. split.
  - exact (wt_alpha _ _ _ _ _ HA (exp_alpha_refl _) EQ).
  - exact (glued_realizing_alpha _ _ _ _ _ HA (exp_alpha_refl _) EQ HRA).
Qed.

Definition glued_natrec_rule :=
  forall G x h A i Z K M, new G x -> new ((x,nat_type)::G) h ->
    wf_exp ((x,nat_type)::G) (typ i) A -> wf_exp G (inst A x zero) Z ->
    wf_exp ((h,A)::(x,nat_type)::G) (nat_step_type A x) K -> wf_exp G nat_type M ->
    realizing_term glued_term ((x,nat_type)::G) (typ i) A ->
    realizing_term glued_term G (inst A x zero) Z ->
    realizing_term glued_term ((h,A)::(x,nat_type)::G) (nat_step_type A x) K ->
    realizing_term glued_term G nat_type M ->
    realizing_term glued_term G (inst A x M) (natrec x A Z x h K M).

Definition glued_eqrec_rule :=
  forall G A x y q B BR U V P i j, new_triple G A x y q ->
    wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
    wf_exp (eq_ctx G A x y q) (typ j) B ->
    wf_exp ((x,A)::G) (eq_branch_type A B x y q) BR -> wf_exp G (eq_ty A U V) P ->
    realizing_term glued_term G (typ i) A -> realizing_term glued_term G A U ->
    realizing_term glued_term G A V -> realizing_term glued_term (eq_ctx G A x y q) (typ j) B ->
    realizing_term glued_term ((x,A)::G) (eq_branch_type A B x y q) BR ->
    realizing_term glued_term G (eq_ty A U V) P ->
    realizing_term glued_term G (eq_result B identity x y q U V P)
      (eqrec A x y q B x BR U V P).

Lemma glued_realizing_pi G A x B i :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (typ i) A -> realizing_term glued_term ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (typ i) (pi A x B).
Proof.
  intros Hx HA HB HRA HRB.
  exact (proj1 (glued_realizing_pi_sigma _ _ _ _ _ Hx HA HB HRA HRB)).
Qed.

Lemma glued_realizing_sigma G A x B i :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (typ i) A -> realizing_term glued_term ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (typ i) (sigma A x B).
Proof.
  intros Hx HA HB HRA HRB.
  exact (proj2 (glued_realizing_pi_sigma _ _ _ _ _ Hx HA HB HRA HRB)).
Qed.

Lemma glued_realizing_fst G A x B M i :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B -> wf_exp G (sigma A x B) M ->
  realizing_term glued_term G (typ i) A -> realizing_term glued_term ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (sigma A x B) M -> realizing_term glued_term G A (fst_tm M).
Proof.
  intros Hx HA HB HM HRA HRB HRM.
  exact (proj1 (glued_realizing_projections _ _ _ _ _ _ Hx HA HB HM HRA HRB HRM)).
Qed.

Lemma glued_realizing_snd G A x B M i :
  new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B -> wf_exp G (sigma A x B) M ->
  realizing_term glued_term G (typ i) A -> realizing_term glued_term ((x,A)::G) (typ i) B ->
  realizing_term glued_term G (sigma A x B) M ->
  realizing_term glued_term G (inst B x (fst_tm M)) (snd_tm M).
Proof.
  intros Hx HA HB HM HRA HRB HRM.
  exact (proj2 (glued_realizing_projections _ _ _ _ _ _ Hx HA HB HM HRA HRB HRM)).
Qed.

Lemma glued_fundamental_from_eliminators :
  glued_natrec_rule -> glued_eqrec_rule ->
  (forall G, wf_ctx G -> glued_context_types G) /\
  (forall G D, wf_ctx_sub G D -> realizing_context_map glued_term G D) /\
  (forall G A M, wf_exp G A M -> glued_typing G A M) /\
  (forall G D f, wf_sub G D f -> realizing_substitution_map glued_term G D f) /\
  (forall G A M N, wf_exp_eq G A M N -> True) /\
  (forall G D f g, wf_sub_eq G D f g -> True) /\
  (forall G A B, wf_subtyp G A B -> realizing_subtype glued_term G A B).
Proof.
  intros Hnat Hid; apply typing_ind; intros; try exact I.
  all: repeat match goal with H : glued_typing _ _ _ |- _ => destruct H end.
  all: try solve [eauto 7 using glued_context_types_cons, realizing_context_cons,
    glued_term_respects_equations, realizing_substitution_map_id, realizing_substitution_map_weaken,
    realizing_substitution_map_compose, realizing_substitution_map_extend, realizing_substitution_map_context,
    glued_covariant_function, glued_covariant_pair, glued_subtype_eq, glued_subtype_trans, glued_subtype_universe].
  - intros ? ? H. inversion H.
  - unfold realizing_context_map. auto.
  - split; [apply glued_realizing_universe|now apply glued_checked_universe].
  - split; [apply glued_realizing_nat|now apply glued_checked_universe].
  - split; [apply glued_realizing_zero|now apply glued_checked_nat].
  - split; [eauto using glued_realizing_succ|assumption].
  - split.
    + eapply Hnat; eassumption.
    + eapply glued_checked_inst with (i := 0); eauto using wt_nat, wf_exp_ctx.
  - split; [eapply glued_realizing_pi; eassumption|].
    apply glued_checked_universe. eauto using wf_exp_ctx.
  - match goal with
    | H : glued_checked_type ((?x,?A)::?G) ?B, HA : wf_exp ?G (typ ?i) ?A,
      HRA : realizing_term glued_term ?G (typ ?i) ?A |- _ =>
      destruct H as (j & HB & HRB);
      pose proof (wf_type_cumul _ _ _ _ HA (Nat.le_max_l i j)) as HA';
      pose proof (wf_type_cumul _ _ _ _ HB (Nat.le_max_r i j)) as HB';
      pose proof (glued_realizing_universe_cumul _ _ _ _ (Nat.le_max_l i j) HA HRA) as HRA';
      pose proof (glued_realizing_universe_cumul _ _ _ _ (Nat.le_max_r i j) HB HRB) as HRB'
    end.
    split; [eapply glued_realizing_function; eassumption|eapply glued_checked_pi; eassumption].
  - split; [eapply glued_realizing_application; eassumption|eapply glued_checked_inst; eassumption].
  - split; [eapply glued_realizing_sigma; eassumption|].
    apply glued_checked_universe. eauto using wf_exp_ctx.
  - split; [eapply glued_realizing_pair; eassumption|eapply glued_checked_sigma; eassumption].
  - split.
    + eapply glued_realizing_fst; eassumption.
    + eexists; split; eassumption.
  - match goal with H : wf_exp ?G (sigma ?A ?x ?B) ?M |- _ =>
      assert (HF : realizing_term glued_term G A (fst_tm M))
        by (eapply glued_realizing_fst; eassumption)
    end.
    split.
    + eapply glued_realizing_snd; eassumption.
    + eapply glued_checked_inst; eauto using wt_fst.
  - split; [now apply realizing_term_variable|eauto].
  - split; [eapply glued_realizing_identity_type; eassumption|apply glued_checked_universe; eauto using wf_exp_ctx].
  - split; [eapply glued_realizing_refl; eassumption|].
    eexists; split; [eapply wt_eq|eapply glued_realizing_identity_type]; eassumption.
  - assert (HT : new_triple G A x y q) by (repeat split; assumption).
    split; [eapply Hid; eassumption|].
    eexists; split; [eapply wf_eq_result|eapply glued_realizing_eq_result_type]; eassumption.
  - split; [eapply realizing_term_substitute; eauto using glued_term_respects_equations|].
    match goal with H : glued_checked_type _ _ |- _ => destruct H as (i & HA & HRA); exists i end.
    split; [eapply wf_type_sub|eapply glued_realizing_type_substitution]; eassumption.
  - split; [eapply realizing_term_subtype; eassumption|eexists; split; eassumption].
  - split; [eapply glued_realizing_alpha; eassumption|eapply glued_checked_alpha; eassumption].
Qed.

Lemma soundness_from_eliminators :
  glued_natrec_rule -> glued_eqrec_rule ->
  forall G A M, wf_exp G A M ->
    exists W, nbe G M A W /\ wf_exp_eq G A M (nf_to_exp W).
Proof.
  intros Hnat Heq G A M HM.
  pose proof (proj1 (proj2 (proj2 (glued_fundamental_from_eliminators Hnat Heq)))) as HF.
  eapply glued_realizing_readback; [|exact all_glued_types_reflect|exact HM|].
  - intros. exact (proj1 (HF _ _ _ H)).
  - exact (proj1 (HF _ _ _ HM)).
Qed.

(* Transport of the natural-number motive and step under substitution. *)

Lemma nat_step_instantiation_type G A x h M I i :
  new G x -> new ((x,nat_type)::G) h ->
  wf_exp ((x,nat_type)::G) (typ i) A -> wf_exp G nat_type M ->
  wf_exp G (inst A x M) I ->
  wf_exp_eq G (typ i)
    (explicit (nat_step_type A x) (extend (extend identity x M) h I)) (inst A x (succ M)).
Proof.
  intros Hx Hh HA HM HI.
  pose proof (wf_exp_ctx _ _ _ HM) as HG.
  pose proof (wt_nat _ HG) as Hnat.
  pose proof (ws_id _ HG) as Hid.
  pose proof (wf_exp_conv _ _ _ _ _ HM (wf_type_sub _ _ _ _ _ Hid Hnat)
    (we_sym _ _ _ _ (we_id _ _ _ Hnat))) as HM'.
  set (f := extend identity x M).
  pose proof (ws_inst _ _ _ _ _ Hx Hnat HM) as Hf.
  set (s := extend f h I).
  pose proof (ws_ext _ _ _ _ _ _ _ Hh Hf HA HI) as Hs.
  pose proof (proj2 (wf_sub_ctx _ _ _ Hs)) as HDh.
  pose proof (proj2 (wf_sub_ctx _ _ _ Hf)) as HDx.
  pose proof (ws_weaken _ _ _ HDh) as Hwh.
  pose proof (ws_weaken _ _ _ HDx) as Hwx.
  pose proof (ws_comp _ _ _ _ _ Hwh Hwx) as HW.
  set (p := succ (var x)).
  assert (Hvar : wf_exp ((h,A)::(x,nat_type)::G) nat_type (var x)).
  { assert (Hne : x <> h).
    { intro E. subst h. apply Hh. unfold names. simpl. auto. }
    eapply wf_exp_conv with (A := explicit (explicit nat_type weaken) weaken).
    - exact (wt_var _ _ _ HDh (lookup_there _ _ _ _ _ Hne (lookup_here _ _ _))).
    - exact (wt_nat _ HDh).
    - eapply we_trans; [|exact (we_nat_sub _ _ _ Hwh)].
      exact (wf_type_eq_sub _ _ _ _ _ _ _ Hwh (sub_eq_refl _ _ _ Hwh) (we_nat_sub _ _ _ Hwx)). }
  pose proof (wt_succ _ _ Hvar) as Hp.
  pose proof (wf_exp_conv _ _ _ _ _ Hp (wf_type_sub _ _ _ _ _ HW Hnat)
    (we_sym _ _ _ _ (we_nat_sub _ _ _ HW))) as Hp'.
  pose proof (ws_ext _ _ _ _ _ _ _ Hx HW Hnat Hp') as HL.
  assert (Ebase : wf_sub_eq G G (compose (compose weaken weaken) s) identity).
  { eapply wse_trans; [exact (wse_assoc _ _ _ _ _ _ _ Hwx Hwh Hs)|].
    eapply wse_trans.
    - exact (wse_comp _ _ _ _ _ _ _ (wse_drop _ _ _ _ _ _ _ Hh Hf HA HI)
        (sub_eq_refl _ _ _ Hwx)).
    - exact (wse_drop _ _ _ _ _ _ _ Hx Hid Hnat HM'). }
  assert (EVty : wf_exp_eq G (typ 0) (explicit (explicit nat_type weaken) f) nat_type).
  { eapply we_trans; [|exact (we_nat_sub _ _ _ Hf)].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ Hf (sub_eq_refl _ _ _ Hf) (we_nat_sub _ _ _ Hwx)). }
  assert (EV : wf_exp_eq G nat_type (explicit (var x) s) M).
  { eapply we_trans.
    - exact (wf_exp_eq_conv _ _ _ _ _ _ (we_there _ _ _ _ _ _ _ _ _ Hh Hf HA HI (lookup_here _ _ _))
        Hnat EVty).
    - exact (wf_exp_eq_conv _ _ _ _ _ _ (we_here _ _ _ _ _ _ _ Hx Hid Hnat HM') Hnat (we_id _ _ _ Hnat)). }
  assert (EP : wf_exp_eq G nat_type (explicit p s) (succ M)).
  { eapply we_trans; [exact (we_succ_sub _ _ _ _ Hs Hvar)|now apply we_succ]. }
  assert (Esub : wf_sub_eq G ((x,nat_type)::G)
    (compose (extend (compose weaken weaken) x p) s) (extend identity x (succ M))).
  { eapply wse_trans; [exact (wse_ext_comp _ _ _ _ _ _ _ _ _ Hx HW Hnat Hp' Hs)|].
    eapply wse_ext; [exact Hx|exact Ebase|exact Hnat|].
    exact (wf_exp_eq_conv _ _ _ _ _ _ EP (wf_type_sub _ _ _ _ _ (ws_comp _ _ _ _ _ Hs HW) Hnat)
      (we_sym _ _ _ _ (we_nat_sub _ _ _ (ws_comp _ _ _ _ _ Hs HW)))). }
  unfold nat_step_type, inst.
  eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hs HL HA)|].
  exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ Hs HL) Esub (exp_eq_refl _ _ _ HA)).
Qed.

Lemma wf_nat_lift G D f x z :
  new D x -> new G z -> wf_sub G D f ->
  wf_sub ((z,nat_type)::G) ((x,nat_type)::D) (rename_lift f x z).
Proof.
  intros Hx Hz Hf. destruct (wf_sub_ctx _ _ _ Hf) as [HG HD].
  pose proof (wc_cons _ _ _ _ Hz HG (wt_nat _ HG)) as HZ.
  pose proof (ws_weaken _ _ _ HZ) as Hw.
  pose proof (ws_comp _ _ _ _ _ Hw Hf) as Hfw.
  unfold rename_lift. eapply ws_ext; [exact Hx|exact Hfw|exact (wt_nat _ HD)|].
  eapply wf_exp_conv with (A := explicit nat_type weaken).
  - exact (wt_var _ _ _ HZ (lookup_here _ _ _)).
  - exact (wf_type_sub _ _ _ _ _ Hfw (wt_nat _ HD)).
  - eapply we_trans; [exact (we_nat_sub _ _ _ Hw)|].
    exact (we_sym _ _ _ _ (we_nat_sub _ _ _ Hfw)).
Qed.

Lemma nat_previous_variable G z k A :
  wf_ctx ((k,A)::(z,nat_type)::G) -> wf_exp ((k,A)::(z,nat_type)::G) nat_type (var z).
Proof.
  intro H. inversion H; subst.
  assert (Hzk : z <> k).
  { intro E. subst k. match goal with Hnew : new ((z,nat_type)::G) z |- _ =>
      apply Hnew; unfold names; simpl; auto end. }
  pose proof (ws_weaken _ _ _ H) as Hwk.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ Hwk))) as Hwz.
  eapply wf_exp_conv with (A := explicit (explicit nat_type weaken) weaken).
  - exact (wt_var _ _ _ H (lookup_there _ _ _ _ _ Hzk (lookup_here _ _ _))).
  - exact (wt_nat _ H).
  - eapply we_trans; [|exact (we_nat_sub _ _ _ Hwk)].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ Hwk (sub_eq_refl _ _ _ Hwk) (we_nat_sub _ _ _ Hwz)).
Qed.

Lemma wf_nat_step_sub G A x h :
  new G x -> wf_ctx ((h,A)::(x,nat_type)::G) ->
  wf_sub ((h,A)::(x,nat_type)::G) ((x,nat_type)::G)
    (extend (compose weaken weaken) x (succ (var x))).
Proof.
  intros Hx HG.
  pose proof (ws_weaken _ _ _ HG) as Hwh.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ Hwh))) as Hwx.
  pose proof (ws_comp _ _ _ _ _ Hwh Hwx) as Hww.
  pose proof (wt_nat _ (proj2 (wf_sub_ctx _ _ _ Hww))) as Hnat.
  eapply ws_ext; [exact Hx|exact Hww|exact Hnat|].
  exact (wf_exp_conv _ _ _ _ _ (wt_succ _ _ (nat_previous_variable _ _ _ _ HG))
    (wf_type_sub _ _ _ _ _ Hww Hnat) (we_sym _ _ _ _ (we_nat_sub _ _ _ Hww))).
Qed.

Lemma nat_step_lift_type G D f A x h z k i :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp_eq ((k,explicit A (rename_lift f x z))::(z,nat_type)::G) (typ i)
    (explicit (nat_step_type A x) (rename_lift (rename_lift f x z) h k))
    (nat_step_type (explicit A (rename_lift f x z)) z).
Proof.
  intros Hx Hh Hz Hk Hf HA.
  set (f1 := rename_lift f x z).
  set (E := (z,nat_type)::G).
  set (D1 := (x,nat_type)::D).
  set (E2 := (k,explicit A f1)::E).
  set (D2 := (h,A)::D1).
  set (f2 := rename_lift f1 h k).
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz Hf) as HF1.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hk Hh HF1 HA) as HF2.
  destruct (wf_sub_ctx _ _ _ HF1) as (HE & HD1).
  destruct (wf_sub_ctx _ _ _ HF2) as (HE2 & HD2).
  pose proof (ws_weaken _ _ _ HE) as HzW.
  pose proof (ws_weaken _ _ _ HE2) as HkW.
  pose proof (ws_weaken _ _ _ HD1) as HxW.
  pose proof (ws_weaken _ _ _ HD2) as HhW.
  pose proof (ws_comp _ _ _ _ _ HzW Hf) as HFw.
  pose proof (ws_comp _ _ _ _ _ HkW HF1) as HF1w.
  pose proof (ws_comp _ _ _ _ _ HkW HzW) as HEww.
  pose proof (ws_comp _ _ _ _ _ HhW HxW) as HDww.
  pose proof (wt_nat _ (proj2 (wf_sub_ctx _ _ _ Hf))) as HNatD.
  pose proof (wt_nat _ (proj1 (wf_sub_ctx _ _ _ Hf))) as HNatG.
  pose proof (wt_nat _ HE2) as HNatE2.
  pose proof (wf_nat_step_sub _ _ _ _ Hx HD2) as HL.
  pose proof (wf_nat_step_sub _ _ _ _ Hz HE2) as HK.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_var _ _ _ HE (lookup_here _ _ _))
    (wf_type_sub _ _ _ _ _ HFw HNatD)
    (we_trans _ _ _ _ _ (we_nat_sub _ _ _ HzW) (we_sym _ _ _ _ (we_nat_sub _ _ _ HFw)))) as Hvar.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_var _ _ _ HE2 (lookup_here _ _ _))
    (wf_type_sub _ _ _ _ _ HF1w HA)
    (we_sym _ _ _ _ (wf_type_comp _ _ _ _ _ _ _ HkW HF1 HA))) as Hvar2.
  pose proof (wse_drop _ _ _ _ _ _ _ Hx HFw HNatD Hvar) as EF1.
  pose proof (wse_drop _ _ _ _ _ _ _ Hh HF1w HA Hvar2) as EF2.
  assert (EL : wf_sub_eq E2 D (compose (compose weaken weaken) f2) (compose f (compose weaken weaken))).
  { eapply wse_trans; [exact (wse_assoc _ _ _ _ _ _ _ HxW HhW HF2)|].
    eapply wse_trans; [exact (wse_comp _ _ _ _ _ _ _ EF2 (sub_eq_refl _ _ _ HxW))|].
    eapply wse_trans; [apply wse_sym; exact (wse_assoc _ _ _ _ _ _ _ HxW HF1 HkW)|].
    eapply wse_trans; [exact (wse_comp _ _ _ _ _ _ _ (sub_eq_refl _ _ _ HkW) EF1)|].
    exact (wse_assoc _ _ _ _ _ _ _ Hf HzW HkW). }
  pose proof (nat_previous_variable _ _ _ _ HD2) as Hvarx.
  pose proof (nat_previous_variable _ _ _ _ HE2) as Hvarz.
  pose proof (wt_succ _ _ Hvarx) as Hpx.
  pose proof (wt_succ _ _ Hvarz) as Hpz.
  pose proof (wf_exp_conv _ _ _ _ _ Hpx (wf_type_sub _ _ _ _ _ HDww HNatD)
    (we_sym _ _ _ _ (we_nat_sub _ _ _ HDww))) as Hpx'.
  pose proof (wf_exp_conv _ _ _ _ _ Hpz (wf_type_sub _ _ _ _ _ HEww HNatG)
    (we_sym _ _ _ _ (we_nat_sub _ _ _ HEww))) as Hpz'.
  pose proof (wse_drop _ _ _ _ _ _ _ Hz HEww HNatG Hpz') as EK.
  assert (ER : wf_sub_eq E2 D (compose (compose f weaken) (extend (compose weaken weaken) z (succ (var z))))
    (compose f (compose weaken weaken))).
  { eapply wse_trans; [exact (wse_assoc _ _ _ _ _ _ _ Hf HzW HK)|].
    exact (wse_comp _ _ _ _ _ _ _ EK (sub_eq_refl _ _ _ Hf)). }
  assert (EV1 : wf_exp_eq E nat_type (explicit (var x) f1) (var z)).
  { exact (wf_exp_eq_conv _ _ _ _ _ _ (we_here _ _ _ _ _ _ _ Hx HFw HNatD Hvar)
      (wt_nat _ HE) (we_nat_sub _ _ _ HFw)). }
  assert (EV2 : wf_exp_eq E2 nat_type (explicit (var x) f2) (var z)).
  { eapply we_trans.
    - eapply wf_exp_eq_conv; [exact (we_there _ _ _ _ _ _ _ _ _ Hh HF1w HA Hvar2 (lookup_here _ _ _))
        |exact HNatE2|].
      eapply we_trans; [eapply wf_type_eq_sub; [exact HF1w|exact (sub_eq_refl _ _ _ HF1w)|exact (we_nat_sub _ _ _ HxW)]|].
      exact (we_nat_sub _ _ _ HF1w).
    - eapply we_trans.
      + eapply wf_exp_eq_conv.
        * exact (we_comp _ _ _ _ _ _ _ HkW HF1 (wt_var _ _ _ HD1 (lookup_here _ _ _))).
        * exact HNatE2.
        * eapply we_trans; [eapply wf_type_eq_sub; [exact HF1w|exact (sub_eq_refl _ _ _ HF1w)|exact (we_nat_sub _ _ _ HxW)]|].
          exact (we_nat_sub _ _ _ HF1w).
      + eapply we_trans.
        * exact (wf_eq_nat_under_sub _ _ _ _ _ HkW EV1).
        * eapply wf_exp_eq_conv.
          -- exact (we_wk _ _ _ _ _ Hk HE2 (lookup_here _ _ _)).
          -- exact HNatE2.
          -- eapply we_trans; [eapply wf_type_eq_sub; [exact HkW|exact (sub_eq_refl _ _ _ HkW)|exact (we_nat_sub _ _ _ HzW)]|].
             exact (we_nat_sub _ _ _ HkW). }
  assert (EP1 : wf_exp_eq E2 nat_type (explicit (succ (var x)) f2) (succ (var z))) by
    (eapply we_trans; [exact (we_succ_sub _ _ _ _ HF2 Hvarx)|now apply we_succ]).
  assert (EP2 : wf_exp_eq E2 nat_type (explicit (var z) (extend (compose weaken weaken) z (succ (var z))))
    (succ (var z))).
  { exact (wf_exp_eq_conv _ _ _ _ _ _ (we_here _ _ _ _ _ _ _ Hz HEww HNatG Hpz')
      HNatE2 (we_nat_sub _ _ _ HEww)). }
  assert (Esub : wf_sub_eq E2 D1
    (compose (extend (compose weaken weaken) x (succ (var x))) f2)
    (compose f1 (extend (compose weaken weaken) z (succ (var z))))).
  { eapply wse_trans; [exact (wse_ext_comp _ _ _ _ _ _ _ _ _ Hx HDww HNatD Hpx' HF2)|].
    eapply wse_trans; [|apply wse_sym; exact (wse_ext_comp _ _ _ _ _ _ _ _ _ Hx HFw HNatD Hvar HK)].
    eapply wse_ext; [exact Hx|exact (wse_trans _ _ _ _ _ EL (wse_sym _ _ _ _ ER))|exact HNatD|].
    exact (wf_exp_eq_conv _ _ _ _ _ _ (we_trans _ _ _ _ _ EP1 (we_sym _ _ _ _ EP2))
      (wf_type_sub _ _ _ _ _ (ws_comp _ _ _ _ _ HF2 HDww) HNatD)
      (we_sym _ _ _ _ (we_nat_sub _ _ _ (ws_comp _ _ _ _ _ HF2 HDww)))) . }
  unfold nat_step_type.
  eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HF2 HL HA)|].
  eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ HK HF1 HA)].
  exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HF2 HL) Esub (exp_eq_refl _ _ _ HA)).
Qed.

Lemma wf_rename_lift_components G D f A B z i :
  new G z -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp G (typ i) B -> wf_exp_eq G (typ i) B (explicit A f) ->
  wf_sub ((z,B)::G) D (compose f weaken) /\
  wf_exp ((z,B)::G) (explicit A (compose f weaken)) (var z).
Proof.
  intros Hz HF HA HB E.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HB) HB) as HGz.
  pose proof (ws_weaken _ _ _ HGz) as HW.
  pose proof (ws_comp _ _ _ _ _ HW HF) as HL.
  split; [exact HL|].
  eapply wf_exp_conv; [exact (wt_var _ _ _ HGz (lookup_here _ _ _))|
    exact (wf_type_sub _ _ _ _ _ HL HA)|].
  eapply we_trans.
  - exact (wf_type_eq_sub _ _ _ _ _ _ _ HW (sub_eq_refl _ _ _ HW) E).
  - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ HW HF HA).
Qed.

Lemma wf_sub_rename_lift_as G D f A B x z i :
  new D x -> new G z -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp G (typ i) B -> wf_exp_eq G (typ i) B (explicit A f) ->
  wf_sub ((z,B)::G) ((x,A)::D) (rename_lift f x z).
Proof.
  intros Hx Hz Hf HA HB E.
  destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz Hf HA HB E) as (HF & HV).
  exact (ws_ext _ _ _ _ _ _ _ Hx HF HA HV).
Qed.

Lemma rename_lift_apply_as G D E f g A B x z N i :
  new D x -> new G z -> wf_sub G D f -> wf_sub E G g -> wf_exp D (typ i) A ->
  wf_exp G (typ i) B -> wf_exp_eq G (typ i) B (explicit A f) ->
  wf_exp E (explicit B g) N ->
  wf_sub_eq E ((x,A)::D) (compose (rename_lift f x z) (extend g z N))
    (extend (compose f g) x N).
Proof.
  intros Hx Hz Hf Hg HA HB EB HN.
  destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz Hf HA HB EB) as (Hfw & HV).
  pose proof (ws_ext _ _ _ _ _ _ _ Hz Hg HB HN) as HS.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ HS))) as HW.
  pose proof (ws_comp _ _ _ _ _ HS Hfw) as HC.
  pose proof (wse_drop _ _ _ _ _ _ _ Hz Hg HB HN) as ED.
  assert (EQ : wf_sub_eq E D (compose (compose f weaken) (extend g z N)) (compose f g)).
  { eapply wse_trans; [exact (wse_assoc _ _ _ _ _ _ _ Hf HW HS)|].
    exact (wse_comp _ _ _ _ _ _ _ ED (sub_eq_refl _ _ _ Hf)). }
  unfold rename_lift. eapply wse_trans.
  - exact (wse_ext_comp _ _ _ _ _ _ _ _ _ Hx Hfw HA HV HS).
  - apply (wse_ext _ _ _ _ _ _ _ _ i Hx EQ HA).
    eapply wf_exp_eq_conv.
    + exact (we_here _ _ _ _ _ _ _ Hz Hg HB HN).
    + exact (wf_type_sub _ _ _ _ _ HC HA).
    + eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ Hg (sub_eq_refl _ _ _ Hg) EB)|].
      eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ Hg Hf HA)|].
      apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ HC EQ (exp_eq_refl _ _ _ HA)).
Qed.

Lemma rename_lift_compose_as G D E f g A B C x y z i :
  new D x -> new G y -> new E z ->
  wf_sub G D f -> wf_sub E G g -> wf_exp D (typ i) A ->
  wf_exp G (typ i) B -> wf_exp E (typ i) C ->
  wf_exp_eq G (typ i) B (explicit A f) ->
  wf_exp_eq E (typ i) C (explicit B g) ->
  wf_sub_eq ((z,C)::E) ((x,A)::D)
    (compose (rename_lift f x y) (rename_lift g y z))
    (rename_lift (compose f g) x z).
Proof.
  intros Hx Hy Hz HF HG HA HB HC EB EC.
  destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz HG HB HC EC) as (Hgw & HV).
  pose proof (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ Hgw))) as HW.
  pose proof (ws_comp _ _ _ _ _ Hgw HF) as HFGW.
  pose proof (wse_assoc _ _ _ _ _ _ _ HF HG HW) as Efg.
  eapply wse_trans.
  - exact (rename_lift_apply_as _ _ _ _ _ _ _ _ _ _ _ Hx Hy HF Hgw HA HB EB HV).
  - unfold rename_lift. eapply wse_ext; [exact Hx|apply wse_sym; exact Efg|exact HA|].
    apply exp_eq_refl. eapply wf_exp_conv; [exact HV|exact (wf_type_sub _ _ _ _ _ HFGW HA)|].
    eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ Hgw (sub_eq_refl _ _ _ Hgw) EB)|].
    apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hgw HF HA).
Qed.

Lemma rename_lift_congruent G D f g A B x z i :
  new D x -> new G z -> wf_sub G D f -> wf_sub_eq G D f g ->
  wf_exp D (typ i) A -> wf_exp G (typ i) B ->
  wf_exp_eq G (typ i) B (explicit A f) ->
  wf_sub_eq ((z,B)::G) ((x,A)::D) (rename_lift f x z) (rename_lift g x z).
Proof.
  intros Hx Hz HF E HA HB EB.
  destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz HF HA HB EB) as (HFW & HV).
  pose proof (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HFW))) as HW.
  unfold rename_lift. eapply wse_ext; [exact Hx| |exact HA|exact (exp_eq_refl _ _ _ HV)].
  exact (wse_comp _ _ _ _ _ _ _ (sub_eq_refl _ _ _ HW) E).
Qed.

Lemma wf_type_inst_nat_lift G D f A x z N i :
  new D x -> new G z -> wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp G nat_type N ->
  wf_exp_eq G (typ i) (inst (explicit A (rename_lift f x z)) z N)
    (explicit A (extend f x N)).
Proof.
  intros Hx Hz HF HA HN.
  destruct (wf_sub_ctx _ _ _ HF) as (HG & HD).
  pose proof (wt_nat _ HG) as HNG.
  pose proof (wt_nat _ HD) as HND.
  pose proof (ws_id _ HG) as HI.
  pose proof (ws_inst _ _ _ _ _ Hz HNG HN) as HS.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as HL.
  assert (HN' : wf_exp G (explicit nat_type identity) N).
  { eapply wf_exp_conv; [exact HN|exact (wf_type_sub _ _ _ _ _ HI HNG)|].
    apply we_sym. exact (we_nat_sub _ _ _ HI). }
  pose proof (rename_lift_apply_as _ _ _ _ _ _ _ _ _ _ _ Hx Hz HF HI HND HNG
    (we_sym _ _ _ _ (we_nat_sub _ _ _ HF)) HN') as E.
  assert (E' : wf_sub_eq G ((x,nat_type)::D) (extend (compose f identity) x N) (extend f x N)).
  { eapply wse_ext; [exact Hx|now apply wse_id_l|exact HND|].
    apply exp_eq_refl. eapply wf_exp_conv; [exact HN|eapply wf_type_sub; [eapply ws_comp; eassumption|exact HND]|].
    apply we_sym. eapply we_nat_sub, ws_comp; eassumption. }
  unfold inst. eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HS HL HA)|].
  eapply wf_type_eq_sub; [exact (ws_comp _ _ _ _ _ HS HL)|exact (wse_trans _ _ _ _ _ E E')|now apply exp_eq_refl].
Qed.

Lemma rename_lift_identity G f A x i :
  new G x -> wf_ctx G -> wf_exp G (typ i) A ->
  wf_sub G G f -> wf_sub_eq G G f identity ->
  wf_sub_eq ((x,A)::G) ((x,A)::G) (rename_lift f x x) identity.
Proof.
  intros Hx HG HA HF EF.
  pose proof (wc_cons _ _ _ _ Hx HG HA) as HX.
  pose proof (ws_weaken _ _ _ HX) as HW.
  pose proof (ws_comp _ _ _ _ _ HW HF) as HFW.
  assert (E : wf_sub_eq ((x,A)::G) G (compose f weaken) weaken).
  { eapply wse_trans; [exact (wse_comp _ _ _ _ _ _ _ (sub_eq_refl _ _ _ HW) EF)|].
    now apply wse_id_r. }
  eapply wse_trans with (g := rename_head x x).
  - unfold rename_lift, rename_head. eapply wse_ext; [exact Hx|exact E|exact HA|].
    apply exp_eq_refl. eapply wf_exp_conv; [exact (wt_var _ _ _ HX (lookup_here _ _ _))|
      exact (wf_type_sub _ _ _ _ _ HFW HA)|].
    apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ HFW E (exp_eq_refl _ _ _ HA)).
  - exact (wf_sub_eq_rename_head_same _ _ _ _ Hx HA).
Qed.

Lemma wf_exp_eq_self_sub G A M f :
  wf_exp G A M -> wf_sub G G f -> wf_sub_eq G G f identity ->
  wf_exp_eq G A M (explicit M f).
Proof.
  intros HM HF EF.
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  eapply we_sym, we_trans; [|exact (we_id _ _ _ HM)].
  eapply wf_exp_eq_conv; [exact (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) EF)|exact HA|].
  eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ HF EF (exp_eq_refl _ _ _ HA))|now apply we_id].
Qed.

Lemma wf_exp_eq_compose_sub G D E f g h A M :
  wf_sub G D g -> wf_sub D E f -> wf_exp E A M ->
  wf_sub G E h -> wf_sub_eq G E (compose f g) h ->
  wf_exp_eq G (explicit A h) (explicit (explicit M f) g) (explicit M h).
Proof.
  intros Hg Hf HM Hh EE.
  destruct (wf_exp_type _ _ _ HM) as (i & HA).
  eapply wf_exp_eq_conv.
  - eapply we_trans; [apply we_sym; exact (we_comp _ _ _ _ _ _ _ Hg Hf HM)|].
    exact (we_sub _ _ _ _ _ _ _ (exp_eq_refl _ _ _ HM) EE).
  - exact (wf_type_sub _ _ _ _ _ Hh HA).
  - exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ Hg Hf) EE (exp_eq_refl _ _ _ HA)).
Qed.

Lemma wf_exp_eq_natrec_rename D x h A Z K M z k i :
  new D x -> new ((x,nat_type)::D) h ->
  wf_exp ((x,nat_type)::D) (typ i) A -> wf_exp D (inst A x zero) Z ->
  wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K -> wf_exp D nat_type M ->
  wf_exp_eq D (inst A x M) (natrec x A Z x h K M)
    (natrec z (explicit A (rename_lift identity x z)) Z z k
      (explicit K (rename_lift (rename_lift identity x z) h k)) M).
Proof.
  intros Hx Hh HA HZ HK HM.
  pose proof (wf_exp_ctx _ _ _ HM) as HD.
  pose proof (ws_id _ HD) as HI.
  pose proof (wt_nat _ HD) as HN.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hx HI) as HL.
  pose proof (rename_lift_identity _ _ _ _ _ Hx HD HN HI (wse_id _ HD)) as EL.
  pose proof (wf_type_sub _ _ _ _ _ HL HA) as HAD.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HL EL (exp_eq_refl _ _ _ HA)) as EA.
  assert (EA' : wf_exp_eq ((x,nat_type)::D) (typ i) A (explicit A (rename_lift identity x x))).
  { exact (wf_exp_eq_self_sub _ _ _ _ HA HL EL). }
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hh Hh HL HA HA EA') as HKL.
  pose proof (rename_lift_identity _ _ _ _ _ Hh (wf_exp_ctx _ _ _ HA) HA HL EL) as EK.
  eapply we_alpha with (A := inst A x M) (M := natrec x A Z x h K M)
    (N := natrec x (explicit A (rename_lift identity x x)) Z x h
    (explicit K (rename_lift (rename_lift identity x x) h h)) M).
  - apply we_natrec with (i := i); [exact Hx|exact Hh|exact HA|exact EA'|
      exact (exp_eq_refl _ _ _ HZ)|exact (wf_exp_eq_self_sub _ _ _ _ HK HKL EK)|exact (exp_eq_refl _ _ _ HM)].
  - apply exp_alpha_refl.
  - apply exp_alpha_refl.
  - simpl. repeat split; try apply exp_alpha_refl; try (rewrite !Nat.eqb_refl; reflexivity).
    + exact (proj1 alpha_reflexive A [x]).
    + exact (proj1 alpha_reflexive K [h;x]).
Qed.

Lemma wf_nat_lift_base G D f A Z x z i :
  new D x -> new G z -> wf_sub G D f ->
  wf_exp ((x,nat_type)::D) (typ i) A -> wf_exp D (inst A x zero) Z ->
  wf_exp G (inst (explicit A (rename_lift f x z)) z zero) (explicit Z f).
Proof.
  intros Hx Hz HF HA HZ.
  destruct (wf_sub_ctx _ _ _ HF) as (HG & HD).
  pose proof (wt_nat _ HG) as HNG. pose proof (wt_nat _ HD) as HND.
  pose proof (wt_zero _ HG) as H0.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as HL.
  eapply wf_exp_conv; [exact (wt_sub _ _ _ _ _ HF HZ)|
    exact (wf_type_inst _ _ _ _ _ _ _ Hz HNG (wf_type_sub _ _ _ _ _ HL HA) H0)|].
  eapply we_trans; [exact (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HF HND HA (wt_zero _ HD))|].
  eapply we_trans; [|apply we_sym; exact (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA H0)].
  eapply wf_type_eq_sub.
  - eapply ws_ext; [exact Hx|exact HF|exact HND|exact (wt_sub _ _ _ _ _ HF (wt_zero _ HD))].
  - eapply wse_ext; [exact Hx|now apply sub_eq_refl|exact HND|exact (wf_exp_eq_conv _ _ _ _ _ _ (we_zero_sub _ _ _ HF)
      (wf_type_sub _ _ _ _ _ HF HND) (we_sym _ _ _ _ (we_nat_sub _ _ _ HF)))].
  - exact (exp_eq_refl _ _ _ HA).
Qed.

Lemma wf_nat_lift_step G D f A K x h z k i :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  wf_exp ((k,explicit A (rename_lift f x z))::(z,nat_type)::G)
    (nat_step_type (explicit A (rename_lift f x z)) z)
    (explicit K (rename_lift (rename_lift f x z) h k)).
Proof.
  intros Hx Hh Hz Hk HF HA HK.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HL HA) as HAT.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hk Hh HL HA) as HL2.
  eapply wf_exp_conv; [exact (wt_sub _ _ _ _ _ HL2 HK)| |exact
    (nat_step_lift_type _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA)].
  exact (wf_type_sub _ _ _ _ _ (wf_nat_step_sub _ _ _ _ Hz (proj1 (wf_sub_ctx _ _ _ HL2))) HAT).
Qed.

Lemma wf_exp_eq_natrec_lift G D f x h A Z K M z k i :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  new D z -> new ((z,nat_type)::D) k ->
  wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A -> wf_exp D (inst A x zero) Z ->
  wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K -> wf_exp D nat_type M ->
  wf_exp_eq G (explicit (inst A x M) f) (explicit (natrec x A Z x h K M) f)
    (natrec z (explicit A (rename_lift f x z)) (explicit Z f) z k
      (explicit K (rename_lift (rename_lift f x z) h k)) (explicit M f)).
Proof.
  intros Hx Hh Hz Hk HzD HkD HF HA HZ HK HM.
  destruct (wf_sub_ctx _ _ _ HF) as (HG & HD).
  pose proof (wt_nat _ HG) as HNG. pose proof (wt_nat _ HD) as HND.
  pose proof (ws_id _ HD) as HI.
  pose proof (wf_nat_under_sub _ _ _ _ HF HM) as HMT.
  pose proof (wf_nat_lift _ _ _ _ _ Hx HzD HI) as SL.
  pose proof (wf_nat_lift _ _ _ _ _ HzD Hz HF) as FL.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as GL.
  set (p := rename_lift identity x z) in *.
  set (q := rename_lift f z z) in *.
  set (s := rename_lift f x z) in *.
  set (P := explicit A p).
  set (Q := explicit A s).
  pose proof (wf_type_sub _ _ _ _ _ SL HA) as HP.
  pose proof (wf_type_sub _ _ _ _ _ GL HA) as HQ.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ HkD Hh SL HA) as SK.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hk Hh GL HA) as GK.
  assert (EPQ : wf_sub_eq ((z,nat_type)::G) ((x,nat_type)::D) (compose p q) s).
  { eapply wse_trans.
    - exact (rename_lift_compose_as _ _ _ _ _ _ _ _ _ _ _ _ Hx HzD Hz HI HF HND HND HNG
        (we_sym _ _ _ _ (we_nat_sub _ _ _ HI)) (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))).
    - eapply rename_lift_congruent; [exact Hx|exact Hz|exact (ws_comp _ _ _ _ _ HF HI)|
        exact (wse_id_r _ _ _ HF)|exact HND|exact HNG|].
      apply we_sym. exact (we_nat_sub _ _ _ (ws_comp _ _ _ _ _ HF HI)). }
  assert (EA : wf_exp_eq ((z,nat_type)::G) (typ i) (explicit P q) Q).
  { unfold P,Q. eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ FL SL HA)|].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ FL SL) EPQ (exp_eq_refl _ _ _ HA)). }
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ HkD Hk FL HP HQ (we_sym _ _ _ _ EA)) as FK.
  assert (EK : wf_sub_eq ((k,Q)::(z,nat_type)::G) ((h,A)::(x,nat_type)::D)
    (compose (rename_lift p h k) (rename_lift q k k)) (rename_lift s h k)).
  { eapply wse_trans.
    - exact (rename_lift_compose_as _ _ _ _ _ _ _ _ _ _ _ _ Hh HkD Hk SL FL HA HP HQ
        (exp_eq_refl _ _ _ HP) (we_sym _ _ _ _ EA)).
    - eapply rename_lift_congruent; [exact Hh|exact Hk|exact (ws_comp _ _ _ _ _ FL SL)|
        exact EPQ|exact HA|exact HQ|].
      apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ FL SL) EPQ (exp_eq_refl _ _ _ HA)). }
  assert (HZD : wf_exp D (inst P z zero) Z).
  { eapply wf_exp_conv; [exact HZ|exact (wf_type_inst _ _ _ _ _ _ _ HzD HND HP (wt_zero _ HD))|].
    apply we_sym. exact (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx HzD HI HA (wt_zero _ HD)). }
  pose proof (wf_nat_lift_step _ _ _ _ _ _ _ _ _ _ Hx Hh HzD HkD HI HA HK) as HKD.
  pose proof (wf_nat_lift_base _ _ _ _ _ _ _ _ Hx Hz HF HA HZ) as HZG.
  pose proof (wf_nat_lift_step _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HK) as HKG.
  pose proof (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HF HND HA HM) as ER.
  pose proof (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HMT) as EQ.
  pose proof (wf_type_sub _ _ _ _ _ HF (wf_type_inst _ _ _ _ _ _ _ Hx HND HA HM)) as HR.
  assert (ED : wf_exp_eq G (typ i) (explicit P (extend f z (explicit M f))) (explicit (inst A x M) f)).
  { eapply we_trans; [apply we_sym; exact (wf_type_inst_sub _ _ _ _ _ _ _ _ _ HzD HF HND HP HM)|].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ HF (sub_eq_refl _ _ _ HF)
      (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx HzD HI HA HM)). }
  eapply we_trans.
  - exact (we_sub _ _ _ _ _ _ _ (wf_exp_eq_natrec_rename _ _ _ _ _ _ _ z k _ Hx Hh HA HZ HK HM)
      (sub_eq_refl _ _ _ HF)).
  - eapply we_trans.
    + eapply wf_exp_eq_conv; [exact (we_natrec_sub _ _ _ _ _ _ _ _ _ _ Hz Hk HzD HkD HF HP HZD HKD HM)|exact HR|exact ED].
    + apply we_sym. eapply wf_exp_eq_conv; [|exact HR|exact (we_trans _ _ _ _ _ EQ (we_sym _ _ _ _ ER))].
      apply we_natrec with (i := i); try assumption; try now apply exp_eq_refl.
      * now apply we_sym.
      * apply we_sym. eapply wf_exp_eq_conv.
        -- exact (wf_exp_eq_compose_sub _ _ _ _ _ _ _ _ FK SK HK GK EK).
        -- exact (wf_type_sub _ _ _ _ _ (wf_nat_step_sub _ _ _ _ Hz (proj1 (wf_sub_ctx _ _ _ GK))) HQ).
        -- exact (nat_step_lift_type _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA).
Qed.

(* Natural-number elimination in the glued model. *)

Lemma nat_neutral_eliminator_readable r x h A Z K i a n mz :
  related_nat_motive r r x A A i -> base_values r r x A A Z Z i ->
  step_values r r x h A A K K i ->
  natural_values (d_neut a n) (d_neut a n) -> eval_exp Z r mz ->
  neutral_relation (d_natrec r x A mz x h K n) (d_natrec r x A mz x h K n).
Proof.
  intros Hmot Hbase Hstep Hn Ez s.
  inversion Hn as [| |u v Hnv]; subst.
  destruct Hnv as (a1 & a2 & n1 & n2 & E1 & E2 & Hnn).
  inversion E1; inversion E2; subst.
  destruct Hbase as (bz & bz' & T & z & z' & Ebz & Ebz' & HT & EZ & EZ' & Hzz).
  assert (z = mz) by eauto using eval_exp_unique. subst z.
  set (w := reflect_at d_nat s).
  assert (Hw : natural_values w w) by (apply nv_neut, neutral_value_intro, neutral_var_related).
  destruct (Hmot _ _ Hw) as (d & d' & R & Ed & Ed' & HR).
  destruct (type_at_readback _ _ _ _ HR) as (HD & _ & Href).
  destruct (HD (under s)) as (D & RD & _).
  destruct (proj1 (proj2 (type_at_readback _ _ _ _ HT)) _ _ Hzz s) as (WZ & RZ & _).
  destruct (Hstep _ _ d d' R (reflect_at d (under s)) (reflect_at d' (under s)) Hw Ed HR
    (Href _ _ (neutral_var_related _))) as (e & e' & U & v & v' & Ee & Ee' & HU & EV & EV' & Hvv).
  destruct (proj1 (proj2 (type_at_readback _ _ _ _ HU)) _ _ Hvv (under (under s))) as (WK & RK & _).
  destruct (Hnn s) as (N & RN & _).
  exists (ne_natrec (fresh s) D WZ (fresh s) (fresh (under s)) WK N).
  split; exact (re_natrec s r x A mz x h K _ d D bz WZ e v WK N Ed RD Ebz RZ Ee EV RK RN).
Qed.

Lemma glued_nat_from_realizer G D f M m :
  wf_sub G D f -> natural_realizes G M m -> natural_values m m ->
  glued_term G (explicit nat_type f) d_nat M m.
Proof.
  intros HF HM Hm.
  pose proof (wt_nat _ (proj1 (wf_sub_ctx _ _ _ HF))) as HN.
  pose proof (wf_type_sub _ _ _ _ _ HF (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF)))) as HT.
  pose proof (we_sym _ _ _ _ (we_nat_sub _ _ _ HF)) as ET.
  eapply glued_term_respects_equations; [exact HT|exact ET| |].
  - apply exp_eq_refl. exact (wf_exp_conv _ _ _ _ _ (natural_realizes_typed _ _ _ HM) HT ET).
  - exact (glued_natural_intro _ _ _ _ (ex_intro _ 0 (conj HN (type_realizes_nat _)))
      (natural_realizes_typed _ _ _ HM) (natural_realizes_quote _ _ _ HM) HM Hm).
Qed.

Lemma glued_nat_lift_realizing G D f r x z :
  new D x -> new G z -> realizing_substitution glued_term G D f r ->
  realizing_substitution glued_term ((z,nat_type)::G) ((x,nat_type)::D) (rename_lift f x z)
    ((x,reflect_at d_nat (root_scope G))::r).
Proof.
  intros Hx Hz HR.
  destruct (wf_sub_ctx _ _ _ (proj1 HR)) as (HG & HD).
  pose proof (wt_nat _ HG) as HNG. pose proof (wt_nat _ HD) as HND.
  pose proof (realizing_substitution_weaken_head _ _ _ _ _ _ _ _ glued_term_respects_equations
    glued_term_respects_weakening HR Hz HNG) as HW.
  pose proof (proj1 HW) as HF.
  pose proof (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HF))) as HWk.
  pose proof (wt_var _ _ _ (proj1 (wf_sub_ctx _ _ _ HF)) (lookup_here _ _ _)) as HV.
  assert (NV : natural_realizes ((z,nat_type)::G) (var z) (reflect_at d_nat (root_scope G))).
  { apply nr_neutral.
    - exact (wf_exp_conv _ _ _ _ _ HV (wt_nat _ (wf_exp_ctx _ _ _ HV)) (we_nat_sub _ _ _ HWk)).
    - eapply neutral_realizes_subtyp; [exact (neutral_realizes_head _ _ _ _ Hz HNG)|
        exact (wt_nat _ (wf_exp_ctx _ _ _ HV))|].
      apply wst_eq with (i := 0); [exact (wt_nat _ (wf_exp_ctx _ _ _ HV))|exact (we_nat_sub _ _ _ HWk)]. }
  assert (HN : natural_values (reflect_at d_nat (root_scope G)) (reflect_at d_nat (root_scope G)))
    by (apply nv_neut, neutral_value_intro, neutral_var_related).
  pose proof (wf_exp_conv _ _ _ _ _ (natural_realizes_typed _ _ _ NV)
    (wf_type_sub _ _ _ _ _ HF HND) (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))) as HV'.
  exact (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _
    glued_term_respects_equations HW Hx HND HV' (ee_nat _) (st_nat (lower_universes 0) 0)
    HN (glued_nat_from_realizer _ _ _ _ _ HF NV HN)).
Qed.

Definition lifted_natrec A Z K x h f z k N :=
  natrec z (explicit A (rename_lift f x z)) (explicit Z f) z k
    (explicit K (rename_lift (rename_lift f x z) h k)) N.

Lemma wf_nat_lift_result G D f A x z N i :
  new D x -> new G z -> wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp G nat_type N -> wf_exp G (typ i) (explicit A (extend f x N)).
Proof.
  intros Hx Hz HF HA HN.
  eapply wf_type_sub; [|exact HA].
  eapply ws_ext; [exact Hx|exact HF|exact (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF)))|].
  eapply wf_exp_conv; [exact HN|exact (wf_type_sub _ _ _ _ _ HF (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF))))|].
  apply we_sym. exact (we_nat_sub _ _ _ HF).
Qed.

Lemma lifted_natrec_typed G D f A Z K x h z k N i :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp D (inst A x zero) Z -> wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  wf_exp G nat_type N ->
  wf_exp G (explicit A (extend f x N)) (lifted_natrec A Z K x h f z k N).
Proof.
  intros Hx Hh Hz Hk HF HA HZ HK HN.
  eapply wf_exp_conv; [|exact (wf_nat_lift_result _ _ _ _ _ _ _ _ Hx Hz HF HA HN)|
    exact (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HN)].
  unfold lifted_natrec. eapply wt_natrec; [exact Hz|exact Hk| | | |exact HN].
  - exact (wf_type_sub _ _ _ _ _ (wf_nat_lift _ _ _ _ _ Hx Hz HF) HA).
  - exact (wf_nat_lift_base _ _ _ _ _ _ _ _ Hx Hz HF HA HZ).
  - exact (wf_nat_lift_step _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HK).
Qed.

Lemma nat_lift_fusion G D E f g A Z K x h z k y l N i :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  new E y -> new ((y,nat_type)::E) l ->
  wf_sub G D f -> wf_sub E G g ->
  wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp D (inst A x zero) Z -> wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  wf_exp E nat_type N ->
  wf_exp_eq E (inst (explicit A (rename_lift (compose f g) x y)) y N)
    (lifted_natrec A Z K x h (compose f g) y l N)
    (lifted_natrec (explicit A (rename_lift f x z)) (explicit Z f)
      (explicit K (rename_lift (rename_lift f x z) h k)) z k g y l N).
Proof.
  intros Hx Hh Hz Hk Hy Hl HF HG HA HZ HK HN.
  pose proof (ws_comp _ _ _ _ _ HG HF) as HC.
  set (p := rename_lift f x z).
  set (q := rename_lift g z y).
  set (s := rename_lift (compose f g) x y).
  set (P := explicit A p).
  set (S := explicit A s).
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as HP.
  pose proof (wf_nat_lift _ _ _ _ _ Hz Hy HG) as HQ.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hy HC) as HS.
  pose proof (wf_type_sub _ _ _ _ _ HP HA) as HAP.
  pose proof (wf_type_sub _ _ _ _ _ HS HA) as HAS.
  pose proof (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF))) as HND.
  pose proof (wt_nat _ (proj1 (wf_sub_ctx _ _ _ HF))) as HNG.
  pose proof (wt_nat _ (proj1 (wf_sub_ctx _ _ _ HG))) as HNE.
  pose proof (rename_lift_compose_as _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz Hy HF HG HND HNG HNE
    (we_sym _ _ _ _ (we_nat_sub _ _ _ HF)) (we_sym _ _ _ _ (we_nat_sub _ _ _ HG))) as ES.
  assert (EA : wf_exp_eq ((y,nat_type)::E) (typ i) S (explicit P q)).
  { apply we_sym. eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HQ HP HA)|].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HQ HP) ES (exp_eq_refl _ _ _ HA)). }
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hk Hh HP HA) as HP2.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hk Hl HQ HAP HAS EA) as HQ2.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hl Hh HS HA) as HS2.
  assert (E2 : wf_sub_eq ((l,S)::(y,nat_type)::E) ((h,A)::(x,nat_type)::D)
    (compose (rename_lift p h k) (rename_lift q k l)) (rename_lift s h l)).
  { eapply wse_trans.
    - exact (rename_lift_compose_as _ _ _ _ _ _ _ _ _ _ _ _ Hh Hk Hl HP HQ HA HAP HAS (exp_eq_refl _ _ _ HAP) EA).
    - eapply rename_lift_congruent; [exact Hh|exact Hl|exact (ws_comp _ _ _ _ _ HQ HP)|exact ES|exact HA|exact HAS|].
      apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HQ HP) ES (exp_eq_refl _ _ _ HA)). }
  unfold lifted_natrec. apply we_natrec with (i := i); try assumption.
  - eapply wf_exp_eq_conv.
    + exact (we_comp _ _ _ _ _ _ _ HG HF HZ).
    + exact (wf_type_inst _ _ _ _ _ _ _ Hy HNE HAS (wt_zero _ (wf_exp_ctx _ _ _ HN))).
    + eapply we_trans; [exact (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HC HND HA (wt_zero _ (wf_exp_ctx _ _ _ HND)))|].
      eapply we_trans; [|apply we_sym; eapply wf_type_inst_nat_lift; eauto using wt_zero, wf_exp_ctx].
      eapply wf_type_eq_sub; [| |exact (exp_eq_refl _ _ _ HA)].
      * eapply ws_ext; [exact Hx|exact HC|exact HND|exact (wt_sub _ _ _ _ _ HC (wt_zero _ (wf_exp_ctx _ _ _ HND)))].
      * eapply wse_ext; [exact Hx|exact (sub_eq_refl _ _ _ HC)|exact HND|exact (wf_exp_eq_conv _ _ _ _ _ _ (we_zero_sub _ _ _ HC)
          (wf_type_sub _ _ _ _ _ HC HND) (we_sym _ _ _ _ (we_nat_sub _ _ _ HC)))].
  - apply we_sym. eapply wf_exp_eq_conv.
    + exact (wf_exp_eq_compose_sub _ _ _ _ _ _ _ _ HQ2 HP2 HK HS2 E2).
    + exact (wf_type_sub _ _ _ _ _ (wf_nat_step_sub _ _ _ _ Hy (proj1 (wf_sub_ctx _ _ _ HS2))) HAS).
    + exact (nat_step_lift_type _ _ _ _ _ _ _ _ _ Hx Hh Hy Hl HC HA).
  - exact (exp_eq_refl _ _ _ HN).
Qed.

Lemma glued_reflected_lift G D f r A x z i j a C R :
  new D x -> new G z -> wf_exp D (typ i) A ->
  realizing_substitution glued_term G D f r -> eval_exp A r a ->
  candidate_at i a C -> candidate_type C G (explicit A f) -> type_at j a a R ->
  realizing_substitution glued_term ((z,explicit A f)::G) ((x,A)::D) (rename_lift f x z)
    ((x,reflect_at a (root_scope G))::r).
Proof.
  intros Hx Hz HA Hf Ea HC HCA HT.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 Hf) HA) as HA'.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HA') HA') as HGz.
  pose proof (wt_var _ _ _ HGz (lookup_here _ _ _)) as Hvar.
  pose proof (ws_weaken _ _ _ HGz) as Hwk.
  destruct (context_weakening_head_eq _ _ _ _ Hz HA') as (Hw & EQ).
  pose proof (wf_type_sub _ _ _ _ _ Hwk HA') as HU.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ (context_weakening_sub _ _ _ Hw) EQ
    (exp_eq_refl _ _ _ HA')) as HE.
  assert (HCb : glued_type ((z,explicit A f)::G) (explicit (explicit A f) weaken) a).
  { exists i,C. split; [exact HC|].
    exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCA Hw) HU HE). }
  pose proof (all_glued_types_reflect _ _ _ _ _ HCb (ex_intro _ j (ex_intro _ R HT)) Hvar
    (neutral_realizes_head _ _ _ _ Hz HA') (neutral_var_related (length (root_scope G)))) as HRvar.
  pose proof (proj2 (proj2 (type_at_readback _ _ _ _ HT)) _ _
    (neutral_var_related (length (root_scope G)))) as Hn.
  exact (realizing_substitution_rename_lift _ _ _ _ _ _ _ _ _ _ _ _ _
    glued_term_respects_equations glued_term_respects_weakening Hf Hx Hz HA Ea HT Hn HRvar).
Qed.

Lemma nat_eliminator_root_readback G D f r x h A Z K z k N i n mz :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp D (inst A x zero) Z -> wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  realizing_term glued_term ((x,nat_type)::D) (typ i) A ->
  realizing_term glued_term D (inst A x zero) Z ->
  realizing_term glued_term ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  realizing_substitution glued_term G D f r ->
  wf_exp G nat_type N -> neutral_realizes G nat_type N n -> eval_exp Z r mz ->
  exists W, read_ne (root_scope G) (d_natrec r x A mz x h K n) W /\
    wf_exp_eq G (inst (explicit A (rename_lift f x z)) z N) (lifted_natrec A Z K x h f z k N) (ne_to_exp W).
Proof.
  intros Hx Hh Hz Hk HA HZ HK HRA HRZ HRK HR HN Hn Ez.
  pose proof (proj1 HR) as HF.
  pose proof (glued_nat_lift_realizing _ _ _ _ _ _ Hx Hz HR) as HL.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA HL) as (b & C & Eb & HC & HCT & HRa).
  destruct (semantic_type_of_eval _ _ _ _ _ HA (proj1 (proj2 HL)) Eb) as (R & HT).
  pose proof (glued_reflected_lift _ _ _ _ _ _ _ _ _ _ _ _ Hh Hk HA HL Eb HC HCT HT) as HL2.
  destruct (HRK _ _ _ HL2) as (bs & ms & ES & EK & HRs).
  destruct (HRZ _ _ _ HR) as (bz & mz' & EZ & EZ' & HRz).
  assert (mz' = mz) by eauto using eval_exp_unique. subst mz'.
  assert (Hxne : x <> h).
  { intro E. subst h. apply Hh. unfold names. simpl. auto. }
  destruct (valid_nat_inputs _ _ _ _ _ _ _ _ _ _ Hxne
    (well_typed_terms_are_valid _ _ _ HA) (well_typed_terms_are_valid _ _ _ HA)
    (well_typed_terms_are_valid _ _ _ HZ) (well_typed_terms_are_valid _ _ _ HK) _ _ (proj1 (proj2 HR)))
    as (Hmot & Hbase & Hstep).
  destruct (Hmot _ _ nv_zero) as (cz & cz' & RZ & Ecz & Ecz' & HTZ).
  assert (cz = bz) by (eapply eval_exp_unique; [apply eval_inst with (m := d_zero); [constructor|exact Ecz]|exact EZ]).
  subst cz.
  assert (Hv : natural_values (reflect_at d_nat (root_scope G)) (reflect_at d_nat (root_scope G)))
    by (apply nv_neut, neutral_value_intro, neutral_var_related).
  destruct (Hmot _ _ (nv_succ _ _ Hv)) as (cs & cs' & RS & Ecs & Ecs' & HTS).
  assert (cs = bs) by (eapply eval_exp_unique; [eapply eval_nat_step; [exact Hxne|exact Ecs]|exact ES]).
  subst cs.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 HL) HA) as HAT.
  pose proof (wf_nat_lift_base _ _ _ _ _ _ _ _ Hx Hz HF HA HZ) as HZT.
  pose proof (wf_nat_lift_step _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HK) as HKT.
  assert (EB : wf_exp_eq G (typ i) (explicit (inst A x zero) f)
      (inst (explicit A (rename_lift f x z)) z zero)).
  { eapply we_trans; [exact (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HF
      (wt_nat _ (wf_exp_ctx _ _ _ HZ)) HA (wt_zero _ (wf_exp_ctx _ _ _ HZ)))|].
    eapply we_trans; [|apply we_sym; exact (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA
      (wt_zero _ (wf_exp_ctx _ _ _ HN)))].
    eapply wf_type_eq_sub; [| |exact (exp_eq_refl _ _ _ HA)].
    - eapply ws_ext; [exact Hx|exact HF|exact (wt_nat _ (wf_exp_ctx _ _ _ HZ))|
        exact (wt_sub _ _ _ _ _ HF (wt_zero _ (wf_exp_ctx _ _ _ HZ)))].
    - eapply wse_ext; [exact Hx|exact (sub_eq_refl _ _ _ HF)|exact (wt_nat _ (wf_exp_ctx _ _ _ HZ))|].
      eapply wf_exp_eq_conv; [exact (we_zero_sub _ _ _ HF)|exact (wf_type_sub _ _ _ _ _ HF (wt_nat _ (wf_exp_ctx _ _ _ HZ)))|
        apply we_sym; exact (we_nat_sub _ _ _ HF)]. }
  assert (HZread : value_realizes G (inst (explicit A (rename_lift f x z)) z zero) bz (explicit Z f) mz).
  { eapply value_realizes_subtyp; [exact (glued_term_readable _ _ _ _ _ HRz)| |].
    - exact (wf_type_inst _ _ _ _ _ _ _ Hz (wt_nat _ (wf_exp_ctx _ _ _ HZT)) HAT (wt_zero _ (wf_exp_ctx _ _ _ HZT))).
    - eapply wst_eq; [|exact EB]. exact (wf_type_inst _ _ _ _ _ _ _ Hz (wt_nat _ (wf_exp_ctx _ _ _ HZT)) HAT
        (wt_zero _ (wf_exp_ctx _ _ _ HZT))). }
  assert (HKread : value_realizes ((k,explicit A (rename_lift f x z))::(z,nat_type)::G)
    (nat_step_type (explicit A (rename_lift f x z)) z) bs
    (explicit K (rename_lift (rename_lift f x z) h k)) ms).
  { pose proof (wf_type_sub _ _ _ _ _
      (wf_nat_step_sub _ _ _ _ Hz (wf_exp_ctx _ _ _ HKT)) HAT) as HstepT.
    eapply value_realizes_subtyp; [exact (glued_term_readable _ _ _ _ _ HRs)|exact HstepT|].
    exact (wst_eq _ _ _ _ HstepT (nat_step_lift_type _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA)). }
  exact (neutral_natrec_quote _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x h A K Hz Hk HAT HZT HKT HN
    Eb Ecz Ecs EK HRa HZread HKread Hn).
Qed.

Lemma wf_nat_extension G D f x N :
  new D x -> wf_sub G D f -> wf_exp G nat_type N ->
  wf_sub G ((x,nat_type)::D) (extend f x N).
Proof.
  intros Hx HF HN.
  pose proof (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF))) as HD.
  eapply ws_ext; [exact Hx|exact HF|exact HD|].
  exact (wf_exp_conv _ _ _ _ _ HN (wf_type_sub _ _ _ _ _ HF HD)
    (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))).
Qed.

Lemma nat_lift_step_compose G D f A x h z k N I i :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp G nat_type N -> wf_exp G (explicit A (extend f x N)) I ->
  wf_sub_eq G ((h,A)::(x,nat_type)::D)
    (compose (rename_lift (rename_lift f x z) h k) (extend (extend identity z N) k I))
    (extend (extend f x N) h I).
Proof.
  intros Hx Hh Hz Hk HF HA HN HI.
  destruct (wf_sub_ctx _ _ _ HF) as (HG & HD).
  pose proof (wt_nat _ HG) as HNG. pose proof (wt_nat _ HD) as HND.
  pose proof (ws_id _ HG) as Hid.
  pose proof (ws_inst _ _ _ _ _ Hz HNG HN) as HQ.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HL HA) as HB.
  pose proof (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HN) as ET.
  pose proof (wf_type_sub _ _ _ _ _ HQ HB) as HIT.
  pose proof (wf_exp_conv _ _ _ _ _ HI HIT (we_sym _ _ _ _ ET)) as HI'.
  pose proof (wf_nat_extension _ _ _ _ _ Hx HF HN) as Hext.
  assert (E : wf_sub_eq G ((x,nat_type)::D) (compose (rename_lift f x z) (extend identity z N)) (extend f x N)).
  { eapply wse_trans.
    - eapply rename_lift_apply_as; [exact Hx|exact Hz|exact HF|exact Hid|exact HND|exact HNG|
        apply we_sym; exact (we_nat_sub _ _ _ HF)|].
      exact (wf_exp_conv _ _ _ _ _ HN (wf_type_sub _ _ _ _ _ Hid HNG) (we_sym _ _ _ _ (we_nat_sub _ _ _ Hid))).
    - eapply wse_ext; [exact Hx|exact (wse_id_l _ _ _ HF)|exact HND|].
      apply exp_eq_refl. exact (wf_exp_conv _ _ _ _ _ HN
        (wf_type_sub _ _ _ _ _ (ws_comp _ _ _ _ _ Hid HF) HND)
        (we_sym _ _ _ _ (we_nat_sub _ _ _ (ws_comp _ _ _ _ _ Hid HF)))). }
  eapply wse_trans.
  - exact (rename_lift_apply _ _ _ _ _ _ _ _ _ _ Hh Hk HL HQ HA HI').
  - eapply wse_ext; [exact Hh|exact E|exact HA|].
    apply exp_eq_refl. eapply wf_exp_conv; [exact HI|exact (wf_type_sub _ _ _ _ _ (ws_comp _ _ _ _ _ HQ HL) HA)|].
    apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HQ HL) E (exp_eq_refl _ _ _ HA)).
Qed.

Lemma lifted_natrec_neutral G D f r x h A Z K z k N i n mz :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp D (inst A x zero) Z -> wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  realizing_term glued_term ((x,nat_type)::D) (typ i) A ->
  realizing_term glued_term D (inst A x zero) Z ->
  realizing_term glued_term ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  realizing_substitution glued_term G D f r ->
  wf_exp G nat_type N -> neutral_realizes G nat_type N n -> eval_exp Z r mz ->
  neutral_realizes G (explicit A (extend f x N)) (lifted_natrec A Z K x h f z k N)
    (d_natrec r x A mz x h K n).
Proof.
  intros Hx Hh Hz Hk HA HZ HK HRA HRZ HRK HR HN Hn Ez E g HW.
  pose proof (proj1 HR) as HF.
  pose proof (context_weakening_sub _ _ _ HW) as HG.
  pose proof (ws_comp _ _ _ _ _ HG HF) as HFG.
  pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
    glued_term_respects_weakening HR HW) as HRW.
  destruct (fresh_for_contexts E G) as (y & Hy & HyG).
  destruct (fresh_for_contexts ((y,nat_type)::E) ((y,nat_type)::G)) as (l & Hl & HlG).
  pose proof (wf_nat_under_sub _ _ _ _ HG HN) as HNW.
  pose proof (wt_nat _ (wf_exp_ctx _ _ _ HNW)) as HNE.
  pose proof (neutral_realizes_weaken _ _ _ _ _ _ HN HW Hn) as HnW.
  pose proof (neutral_realizes_subtyp _ _ _ _ _ _ HnW HNE
    (wst_eq _ _ _ _ HNE (we_nat_sub _ _ _ HG))) as Hnew.
  destruct (nat_eliminator_root_readback _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hy Hl
    HA HZ HK HRA HRZ HRK HRW HNW Hnew Ez) as (V & RV & EV).
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HL HA) as HAT.
  pose proof (wf_nat_lift_base _ _ _ _ _ _ _ _ Hx Hz HF HA HZ) as HZT.
  pose proof (wf_nat_lift_step _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HK) as HKT.
  pose proof (wf_exp_eq_natrec_lift _ _ _ _ _ _ _ _ _ _ _ _ Hz Hk Hy Hl HyG HlG HG HAT HZT HKT HN) as E1.
  pose proof (nat_lift_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk Hy Hl HF HG HA HZ HK HNW) as E2.
  pose proof (wf_nat_extension _ _ _ _ _ Hx HF HN) as Hext.
  pose proof (wf_type_sub _ _ _ _ _ HG (wf_type_sub _ _ _ _ _ Hext HA)) as HT.
  pose proof (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HN) as ET.
  assert (ET2 : wf_exp_eq E (typ i) (inst (explicit A (rename_lift (compose f g) x y)) y (explicit N g))
    (explicit (explicit A (extend f x N)) g)).
  { eapply we_trans; [exact (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hy HFG HA HNW)|].
    eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ HG Hext HA)].
    apply we_sym. eapply wf_type_eq_sub; [exact (ws_comp _ _ _ _ _ HG Hext)| |exact (exp_eq_refl _ _ _ HA)].
    eapply wse_ext_comp; [exact Hx|exact HF|exact (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF)))| |exact HG].
    exact (wf_exp_conv _ _ _ _ _ HN (wf_type_sub _ _ _ _ _ HF (wt_nat _ (proj2 (wf_sub_ctx _ _ _ HF))))
      (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))). }
  exists V. split; [exact RV|].
  eapply we_trans.
  - exact (wf_exp_eq_conv _ _ _ _ _ _ E1 HT (wf_type_eq_sub _ _ _ _ _ _ _ HG (sub_eq_refl _ _ _ HG) ET)).
  - exact (wf_exp_eq_conv _ _ _ _ _ _ (we_trans _ _ _ _ _ (we_sym _ _ _ _ E2) EV) HT ET2).
Qed.

Lemma glued_natrec_under_sub G D f r x h A Z K z k i :
  new D x -> new ((x,nat_type)::D) h -> new G z -> new ((z,nat_type)::G) k ->
  wf_exp ((x,nat_type)::D) (typ i) A ->
  wf_exp D (inst A x zero) Z -> wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  realizing_term glued_term ((x,nat_type)::D) (typ i) A ->
  realizing_term glued_term D (inst A x zero) Z ->
  realizing_term glued_term ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
  realizing_substitution glued_term G D f r ->
  forall N m, natural_realizes G N m -> natural_values m m ->
  exists b v, eval_exp A ((x,m)::r) b /\ eval_natrec x A Z x h K m r v /\
    glued_term G (explicit A (extend f x N)) b (lifted_natrec A Z K x h f z k N) v.
Proof.
  intros Hx Hh Hz Hk HA HZ HK HRA HRZ HRK HR.
  pose proof (proj1 HR) as HF.
  destruct (wf_sub_ctx _ _ _ HF) as (HG & HD).
  pose proof (wt_nat _ HG) as HNG. pose proof (wt_nat _ HD) as HND.
  pose proof (wf_nat_lift _ _ _ _ _ Hx Hz HF) as HL.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hk Hh HL HA) as HL2.
  pose proof (wf_type_sub _ _ _ _ _ HL HA) as HAT.
  pose proof (wf_nat_lift_base _ _ _ _ _ _ _ _ Hx Hz HF HA HZ) as HZT.
  pose proof (wf_nat_lift_step _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HK) as HKT.
  pose proof (wf_exp_type _ _ _ HK) as (j & HStep).
  assert (HStepI : wf_exp ((h,A)::(x,nat_type)::D) (typ i) (nat_step_type A x)).
  { exact (wf_type_sub _ _ _ _ _ (wf_nat_step_sub _ _ _ _ Hx (wf_exp_ctx _ _ _ HK)) HA). }
  assert (Hxne : x <> h).
  { intro E. subst h. apply Hh. unfold names. simpl. auto. }
  destruct (valid_nat_inputs _ _ _ _ _ _ _ _ _ _ Hxne
    (well_typed_terms_are_valid _ _ _ HA) (well_typed_terms_are_valid _ _ _ HA)
    (well_typed_terms_are_valid _ _ _ HZ) (well_typed_terms_are_valid _ _ _ HK) _ _ (proj1 (proj2 HR)))
    as (Hmot & Hbase & Hstep).
  destruct (HRZ _ _ _ HR) as (bz & mz & EzTy & Ez & HRz).
  assert (transport : forall U V b w, wf_exp G nat_type U -> wf_exp G nat_type V -> wf_exp_eq G nat_type U V ->
    glued_term G (explicit A (extend f x V)) b (lifted_natrec A Z K x h f z k V) w ->
    glued_term G (explicit A (extend f x U)) b (lifted_natrec A Z K x h f z k U) w).
  { intros U V b w HU HV EUV HVw.
    assert (ET : wf_exp_eq G (typ i) (explicit A (extend f x U)) (explicit A (extend f x V))).
    { eapply wf_type_eq_sub; [exact (wf_nat_extension _ _ _ _ _ Hx HF HU)| |exact (exp_eq_refl _ _ _ HA)].
      eapply wse_ext; [exact Hx|exact (sub_eq_refl _ _ _ HF)|exact HND|].
      exact (wf_exp_eq_conv _ _ _ _ _ _ EUV (wf_type_sub _ _ _ _ _ HF HND) (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))). }
    pose proof (wf_nat_lift_result _ _ _ _ _ _ _ _ Hx Hz HF HA HU) as HT.
    eapply glued_term_respects_equations; [exact HT|exact (we_sym _ _ _ _ ET)| |exact HVw].
    apply we_sym. exact (wf_exp_eq_conv _ _ _ _ _ _
      (wf_natrec_argument _ _ _ _ _ _ _ _ _ Hz Hk HAT HZT HKT EUV) HT
      (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HU)). }
  intros N m Hreal. induction Hreal as [N HN EN|N U m HN EN HU IH|N a n HN Hn]; intro Hval.
  - destruct (Hmot _ _ nv_zero) as (b & b' & T & Eb & Eb' & HT).
    assert (bz = b) by (eapply eval_exp_unique; [exact EzTy|apply eval_inst with (m := d_zero); [constructor|exact Eb]]).
    subst bz. exists b,mz. split; [exact Eb|]. split; [now apply en_zero|].
    apply (transport N zero b mz HN (wt_zero _ HG) EN).
    pose proof (wf_nat_lift_result _ _ _ _ _ _ _ _ Hx Hz HF HA (wt_zero _ HG)) as HT0.
    eapply glued_term_respects_equations; [exact HT0| | |exact HRz].
    + eapply we_trans; [exact (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HF HND HA (wt_zero _ HD))|].
      eapply wf_type_eq_sub; [exact (wf_nat_extension _ _ _ _ _ Hx HF (wf_nat_under_sub _ _ _ _ HF (wt_zero _ HD)))|
        |exact (exp_eq_refl _ _ _ HA)].
      eapply wse_ext; [exact Hx|exact (sub_eq_refl _ _ _ HF)|exact HND|].
      exact (wf_exp_eq_conv _ _ _ _ _ _ (we_zero_sub _ _ _ HF) (wf_type_sub _ _ _ _ _ HF HND)
        (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))).
    + apply we_sym. exact (wf_exp_eq_conv _ _ _ _ _ _
        (we_nat_beta_zero _ _ _ _ _ _ _ Hz Hk HAT HZT HKT) HT0
        (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA (wt_zero _ HG))).
  - inversion Hval as [|u u' HvalU|u u' Hne]; subst.
    2: destruct Hne as (? & ? & ? & ? & E & _); discriminate E.
    destruct (IH HvalU) as (b & v & Eb & Ev & HRv).
    pose proof (natural_realizes_typed _ _ _ HU) as HUT.
    pose proof (wt_succ _ _ HUT) as HSU.
    set (I := lifted_natrec A Z K x h f z k U) in *.
    pose proof (lifted_natrec_typed _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HZ HK HUT) as HIT.
    pose proof (wf_nat_extension _ _ _ _ _ Hx HF HUT) as HFU.
    pose proof (wf_exp_conv _ _ _ _ _ HUT (wf_type_sub _ _ _ _ _ HF HND)
      (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))) as HUT'.
    pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations HR Hx HND HUT'
      (ee_nat _) (st_nat (lower_universes 0) 0) HvalU (glued_nat_from_realizer _ _ _ _ _ HF HU HvalU)) as HExt.
    destruct (glued_term_inhabits _ _ _ _ _ HRv) as (jv & R & HV & Hv).
    pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations HExt Hh HA HIT
      Eb HV Hv HRv) as HExt2.
    destruct (HRK _ _ _ HExt2) as (c & w & Ec & Ew & HRw).
    destruct (Hmot _ _ Hval) as (c0 & c' & T & Ec0 & Ec' & HT).
    assert (c0 = c) by (eapply eval_exp_unique; [eapply eval_nat_step; [exact Hxne|exact Ec0]|exact Ec]). subst c0.
    exists c,w. split; [exact Ec0|]. split; [eapply en_succ; eassumption|].
    apply (transport N (succ U) c w HN HSU EN).
    set (q := extend identity z U).
    set (p := rename_lift (rename_lift f x z) h k).
    pose proof (ws_inst _ _ _ _ _ Hz HNG HUT) as HQ.
    pose proof (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HUT) as EI.
    pose proof (wf_exp_conv _ _ _ _ _ HIT (wf_type_sub _ _ _ _ _ HQ HAT) (we_sym _ _ _ _ EI)) as HI.
    pose proof (ws_ext _ _ _ _ _ _ _ Hk HQ HAT HI) as HS.
    pose proof (nat_lift_step_compose _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HUT HIT) as ES.
    pose proof (wf_nat_lift_result _ _ _ _ _ _ _ _ Hx Hz HF HA HSU) as HTS.
    eapply glued_term_respects_equations; [exact HTS| | |exact HRw].
    + eapply we_trans; [apply we_sym; exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HS HL2) ES
        (exp_eq_refl _ _ _ HStepI))|].
      eapply we_trans; [exact (wf_type_comp _ _ _ _ _ _ _ HS HL2 HStepI)|].
      eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ HS (sub_eq_refl _ _ _ HS)
        (nat_step_lift_type _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA))|].
      exact (we_trans _ _ _ _ _ (nat_step_instantiation_type _ _ _ _ _ _ _ Hz Hk HAT HUT HI)
        (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HSU)).
    + apply we_sym. eapply we_trans.
      * exact (wf_exp_eq_conv _ _ _ _ _ _ (we_nat_beta_succ _ _ _ _ _ _ _ _ Hz Hk HAT HZT HKT HUT)
          HTS (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HSU)).
      * eapply wf_exp_eq_conv.
        -- exact (wf_exp_eq_compose_sub _ _ _ _ _ _ _ _ HS HL2 HK (proj1 HExt2) ES).
        -- exact HTS.
        -- eapply we_trans; [apply we_sym; exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HS HL2)
            ES (exp_eq_refl _ _ _ HStepI))|].
           eapply we_trans; [exact (wf_type_comp _ _ _ _ _ _ _ HS HL2 HStepI)|].
           eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ HS (sub_eq_refl _ _ _ HS)
             (nat_step_lift_type _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA))|].
           exact (we_trans _ _ _ _ _ (nat_step_instantiation_type _ _ _ _ _ _ _ Hz Hk HAT HUT HI)
             (wf_type_inst_nat_lift _ _ _ _ _ _ _ _ Hx Hz HF HA HSU)).
  - pose proof (wf_exp_conv _ _ _ _ _ HN (wf_type_sub _ _ _ _ _ HF HND)
      (we_sym _ _ _ _ (we_nat_sub _ _ _ HF))) as HN'.
    pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations HR Hx HND HN'
      (ee_nat _) (st_nat (lower_universes 0) 0) Hval
      (glued_nat_from_realizer _ _ _ _ _ HF (nr_neutral _ _ _ _ HN Hn) Hval)) as HExt.
    destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA HExt) as (b & C & Eb & HC & HCT & _).
    destruct (semantic_type_of_eval _ _ _ _ _ HA (proj1 (proj2 HExt)) Eb) as (R & HRT).
    exists b,(d_neut b (d_natrec r x A mz x h K n)). split; [exact Eb|]. split; [eapply en_neut; eassumption|].
    eapply all_glued_types_reflect.
    + exists i,C. auto.
    + exists i,R. exact HRT.
    + exact (lifted_natrec_typed _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HF HA HZ HK HN).
    + exact (lifted_natrec_neutral _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HA HZ HK HRA HRZ HRK HR HN Hn Ez).
    + exact (nat_neutral_eliminator_readable _ _ _ _ _ _ _ _ _ _ Hmot Hbase Hstep Hval Ez).
Qed.

Lemma glued_natrec : glued_natrec_rule.
Proof.
  intros D x h A i Z K M Hx Hh HA HZ HK HM HRA HRZ HRK HRM G f r HR.
  pose proof (proj1 HR) as HF.
  destruct (HRM _ _ _ HR) as (a & m & Ea & Em & HRm).
  inversion Ea; subst a.
  pose proof (glued_natural_eliminate _ _ _ _ (wt_sub _ _ _ _ _ HF HM) HRm) as Hm.
  destruct (glued_term_inhabits _ _ _ _ _ HRm) as (j & R & HT & Hself).
  assert (HV : natural_values m m) by (inversion HT; subst; assumption).
  destruct (fresh_for_contexts G D) as (z & Hz & HzD).
  destruct (fresh_for_contexts ((z,nat_type)::G) ((z,nat_type)::D)) as (k & Hk & HkD).
  destruct (glued_natrec_under_sub _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HA HZ HK HRA HRZ HRK HR _ _ Hm HV)
    as (b & v & Eb & Ev & H).
  exists b,v. split; [exact (eval_inst _ _ _ _ _ _ Em Eb)|]. split; [eapply ee_natrec; eassumption|].
  pose proof (wf_type_inst_sub _ _ _ _ _ _ _ _ _ Hx HF (wt_nat _ (wf_exp_ctx _ _ _ HM)) HA HM) as ET.
  pose proof (wf_type_sub _ _ _ _ _ HF (wf_type_inst _ _ _ _ _ _ _ Hx (wt_nat _ (wf_exp_ctx _ _ _ HM)) HA HM)) as HT'.
  eapply glued_term_respects_equations; [exact HT'|exact (we_sym _ _ _ _ ET)| |exact H].
  apply we_sym. exact (wf_exp_eq_natrec_lift _ _ _ _ _ _ _ _ _ _ _ _ Hx Hh Hz Hk HzD HkD HF HA HZ HK HM).
Qed.

(* Substitution and freshening for the equality eliminator telescope. *)

Lemma wf_push_extension G D E f g p A x M i :
  new E x -> wf_sub D E f -> wf_sub G D g ->
  wf_exp E (typ i) A -> wf_exp D (explicit A f) M ->
  wf_sub G E p -> wf_sub_eq G E (compose f g) p ->
  wf_sub G ((x,A)::E) (extend p x (explicit M g)) /\
  wf_sub_eq G ((x,A)::E) (compose (extend f x M) g) (extend p x (explicit M g)).
Proof.
  intros Hx HF HG HA HM HP EQ.
  pose proof (ws_comp _ _ _ _ _ HG HF) as HC.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HC EQ (exp_eq_refl _ _ _ HA)) as EA.
  pose proof (wf_type_comp _ _ _ _ _ _ _ HG HF HA) as EC.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ HG HM)
    (wf_type_sub _ _ _ _ _ HC HA) (we_sym _ _ _ _ EC)) as HCm.
  split.
  - exact (ws_ext _ _ _ _ _ _ _ Hx HP HA
      (wf_exp_conv _ _ _ _ _ HCm (wf_type_sub _ _ _ _ _ HP HA) EA)).
  - eapply wse_trans; [exact (wse_ext_comp _ _ _ _ _ _ _ _ _ Hx HF HA HM HG)|].
    exact (wse_ext _ _ _ _ _ _ _ _ _ Hx EQ HA (exp_eq_refl _ _ _ HCm)).
Qed.

Lemma wf_eq_result_under_sub G D f A x y q B U V P i j :
  new_triple D A x y q -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp D A U -> wf_exp D A V -> wf_exp D (eq_ty A U V) P ->
  wf_exp (eq_ctx D A x y q) (typ j) B ->
  wf_sub G (eq_ctx D A x y q) (extend (extend (extend f x (explicit U f)) y (explicit V f)) q (explicit P f)) /\
  wf_exp_eq G (typ j) (explicit (eq_result B identity x y q U V P) f)
    (eq_result B f x y q (explicit U f) (explicit V f) (explicit P f)).
Proof.
  intros Hnew HF HA HU HV HP HB.
  destruct (wf_eq_result_prefix _ _ _ _ _ _ _ _ Hnew HA HU HV) as (HXY & EV & HQ & EP).
  pose proof (ws_id _ (wf_exp_ctx _ _ _ HA)) as HI.
  pose proof (ws_inst _ _ _ _ _ (proj1 Hnew) HA HU) as HX.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ HX))) as HW.
  pose proof (wf_type_sub _ _ _ _ _ HW HA) as HAw.
  pose proof (wf_exp_conv _ _ _ _ _ HU (wf_type_sub _ _ _ _ _ HI HA)
    (we_sym _ _ _ _ (we_id _ _ _ HA))) as HU'.
  pose proof (wf_exp_conv _ _ _ _ _ HV (wf_type_sub _ _ _ _ _ HX HAw) (we_sym _ _ _ _ EV)) as HV'.
  pose proof (wf_exp_conv _ _ _ _ _ HP (wf_type_sub _ _ _ _ _ HXY HQ) (we_sym _ _ _ _ EP)) as HP'.
  destruct (wf_push_extension _ _ _ _ _ _ _ _ _ _ (proj1 Hnew) HI HF HA HU' HF (wse_id_r _ _ _ HF))
    as (HSX & ESX).
  destruct (wf_push_extension _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 Hnew)) HX HF HAw HV' HSX ESX)
    as (HSY & ESY).
  destruct (wf_push_extension _ _ _ _ _ _ _ _ _ _ (proj2 (proj2 Hnew)) HXY HF HQ HP' HSY ESY)
    as (HSQ & ESQ).
  split; [exact HSQ|]. unfold eq_result.
  pose proof (ws_ext _ _ _ _ _ _ _ (proj2 (proj2 Hnew)) HXY HQ HP') as HDQ.
  eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HF HDQ HB)|].
  exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HF HDQ) ESQ (exp_eq_refl _ _ _ HB)).
Qed.

Lemma wf_eq_lift_endpoint_as G D f A A0 x z i :
  new D x -> new G z -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp G (typ i) A0 -> wf_exp_eq G (typ i) A0 (explicit A f) ->
  wf_exp_eq ((z,A0)::G) (typ i) (explicit A0 weaken)
    (explicit (explicit A weaken) (rename_lift f x z)).
Proof.
  intros Hx Hz HF HA HAT EA.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hx Hz HF HA HAT EA) as HL.
  destruct (wf_sub_ctx _ _ _ HL) as (HG & HD).
  pose proof (ws_weaken _ _ _ HG) as HwG.
  pose proof (ws_weaken _ _ _ HD) as HwD.
  destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz HF HA HAT EA) as (HFW & HV).
  pose proof (wse_drop _ _ _ _ _ _ _ Hx HFW HA HV) as ED.
  apply we_sym. eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HL HwD HA)|].
  eapply we_trans.
  - exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HL HwD) ED (exp_eq_refl _ _ _ HA)).
  - eapply we_trans; [exact (wf_type_comp _ _ _ _ _ _ _ HwG HF HA)|].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ HwG (sub_eq_refl _ _ _ HwG) (we_sym _ _ _ _ EA)).
Qed.

Lemma wf_eq_lift_endpoint G D f A x z i :
  new D x -> new G z -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp_eq ((z,explicit A f)::G) (typ i) (explicit (explicit A f) weaken)
    (explicit (explicit A weaken) (rename_lift f x z)).
Proof.
  intros. eapply wf_eq_lift_endpoint_as; eauto using wf_type_sub, exp_eq_refl.
Qed.

Lemma wf_eq_lift_prefix_as G D f A A0 x y z k i :
  new D x -> new ((x,A)::D) y -> new G z -> new ((z,A0)::G) k ->
  wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp G (typ i) A0 -> wf_exp_eq G (typ i) A0 (explicit A f) ->
  wf_sub ((k,explicit A0 weaken)::(z,A0)::G)
    ((y,explicit A weaken)::(x,A)::D) (rename_lift (rename_lift f x z) y k).
Proof.
  intros Hx Hy Hz Hk HF HA HA' EA.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hx Hz HF HA HA' EA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ HL))) HA) as HAW.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HL)))
    HA') as HBW.
  exact (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hy Hk HL HAW HBW
    (wf_eq_lift_endpoint_as _ _ _ _ _ _ _ _ Hx Hz HF HA HA' EA)).
Qed.

Lemma wf_eq_lift_prefix G D f A x y z k i :
  new D x -> new ((x,A)::D) y -> new G z -> new ((z,explicit A f)::G) k ->
  wf_sub G D f -> wf_exp D (typ i) A ->
  wf_sub ((k,explicit (explicit A f) weaken)::(z,explicit A f)::G)
    ((y,explicit A weaken)::(x,A)::D) (rename_lift (rename_lift f x z) y k).
Proof.
  intros. eapply wf_eq_lift_prefix_as; eauto using wf_type_sub, exp_eq_refl.
Qed.

Lemma eq_prefix_variables G A x y i :
  new G x -> new ((x,A)::G) y -> wf_exp G (typ i) A ->
  let E := (y,explicit A weaken)::(x,A)::G in
  let B := explicit A (compose weaken weaken) in
  wf_exp E (typ i) B /\ wf_exp E B (var x) /\ wf_exp E B (var y).
Proof.
  intros Hx Hy HA. cbv zeta.
  pose proof (wc_cons _ _ _ _ Hx (wf_exp_ctx _ _ _ HA) HA) as HX.
  pose proof (ws_weaken _ _ _ HX) as WX.
  pose proof (wf_type_sub _ _ _ _ _ WX HA) as HAW.
  pose proof (wc_cons _ _ _ _ Hy HX HAW) as HY.
  pose proof (ws_weaken _ _ _ HY) as WY.
  pose proof (wf_type_sub _ _ _ _ _ (ws_comp _ _ _ _ _ WY WX) HA) as HAW2.
  pose proof (wf_type_comp _ _ _ _ _ _ _ WY WX HA) as EQ.
  assert (Hne : x <> y).
  { intro E. subst y. apply Hy. unfold names. simpl. auto. }
  split; [exact HAW2|]. split.
  - exact (wf_exp_conv _ _ _ _ _ (wt_var _ _ _ HY (lookup_there _ _ _ _ _ Hne (lookup_here _ _ _)))
      HAW2 (we_sym _ _ _ _ EQ)).
  - exact (wf_exp_conv _ _ _ _ _ (wt_var _ _ _ HY (lookup_here _ _ _)) HAW2 (we_sym _ _ _ _ EQ)).
Qed.

Lemma wf_eq_lift_proof_as G D f A A0 x y z k i :
  new D x -> new ((x,A)::D) y -> new G z -> new ((z,A0)::G) k ->
  wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp G (typ i) A0 -> wf_exp_eq G (typ i) A0 (explicit A f) ->
  wf_exp_eq ((k,explicit A0 weaken)::(z,A0)::G) (typ i)
    (eq_ty (explicit A0 (compose weaken weaken)) (var z) (var k))
    (explicit (eq_ty (explicit A (compose weaken weaken)) (var x) (var y))
      (rename_lift (rename_lift f x z) y k)).
Proof.
  intros Hx Hy Hz Hk HF HA HA' EA.
  set (p := rename_lift f x z).
  set (s := rename_lift p y k).
  set (B := explicit A weaken).
  set (B' := explicit A0 weaken).
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hx Hz HF HA HA' EA) as HP.
  pose proof (wf_eq_lift_prefix_as _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA HA' EA) as HS.
  destruct (wf_sub_ctx _ _ _ HP) as (HG1 & HD1).
  destruct (wf_sub_ctx _ _ _ HS) as (HG2 & HD2).
  pose proof (ws_weaken _ _ _ HG1) as WG1.
  pose proof (ws_weaken _ _ _ HG2) as WG2.
  pose proof (ws_weaken _ _ _ HD1) as WD1.
  pose proof (ws_weaken _ _ _ HD2) as WD2.
  pose proof (wf_type_sub _ _ _ _ _ WD1 HA) as HB.
  pose proof (wf_type_sub _ _ _ _ _ WG1 HA') as HB'.
  pose proof (wf_eq_lift_endpoint_as _ _ _ _ _ _ _ _ Hx Hz HF HA HA' EA) as E.
  destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hk HP HB HB' E) as (HPW & Wvar).
  pose proof (wse_drop _ _ _ _ _ _ _ Hy HPW HB Wvar) as ES.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HB0 & HVx & HVy).
  destruct (eq_prefix_variables _ _ _ _ _ Hz Hk HA') as (HB1 & HVz & HVk).
  pose proof (wf_type_sub _ _ _ _ _ HS HB0) as Hshift.
  assert (Etail : wf_exp_eq ((k,B')::(z,A0)::G) (typ i)
    (explicit B (compose p weaken)) (explicit A0 (compose weaken weaken))).
  { eapply we_trans; [exact (wf_type_comp _ _ _ _ _ _ _ WG2 HP HB)|].
    eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ WG2 (sub_eq_refl _ _ _ WG2) (we_sym _ _ _ _ E))|].
    apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ WG2 WG1 HA'). }
  assert (Etype : wf_exp_eq ((k,B')::(z,A0)::G) (typ i)
    (explicit (explicit A (compose weaken weaken)) s) (explicit A0 (compose weaken weaken))).
  { eapply we_trans.
    - exact (wf_type_eq_sub _ _ _ _ _ _ _ HS (sub_eq_refl _ _ _ HS) (wf_type_comp _ _ _ _ _ _ _ WD2 WD1 HA)).
    - eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HS WD2 HB)|].
      eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HS WD2) ES (exp_eq_refl _ _ _ HB))|].
      exact Etail. }
  assert (EX : wf_exp_eq ((z,A0)::G) (explicit B p) (explicit (var x) p) (var z)).
  { destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz HF HA HA' EA) as (HFw & Vz).
    eapply wf_exp_eq_conv.
    - exact (we_here _ _ _ _ _ _ _ Hx HFw HA Vz).
    - exact (wf_type_sub _ _ _ _ _ HP HB).
    - apply we_sym. eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HP WD1 HA)|].
      exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HP WD1)
        (wse_drop _ _ _ _ _ _ _ Hx HFw HA Vz) (exp_eq_refl _ _ _ HA)). }
  assert (EX2 : wf_exp_eq ((k,B')::(z,A0)::G) (explicit A0 (compose weaken weaken))
    (explicit (var x) s) (var z)).
  { eapply we_trans.
    - exact (wf_exp_eq_conv _ _ _ _ _ _ (we_there _ _ _ _ _ _ _ _ _ Hy HPW HB Wvar (lookup_here _ _ _)) HB1 Etail).
    - eapply we_trans.
      + exact (wf_exp_eq_conv _ _ _ _ _ _ (we_comp _ _ _ _ _ _ _ WG2 HP (wt_var _ _ _ HD1 (lookup_here _ _ _))) HB1 Etail).
      + eapply we_trans.
        * eapply wf_exp_eq_conv; [exact (we_sub _ _ _ _ _ _ _ EX (sub_eq_refl _ _ _ WG2))|exact HB1|].
          eapply we_trans; [|apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ WG2 WG1 HA')].
          exact (wf_type_eq_sub _ _ _ _ _ _ _ WG2 (sub_eq_refl _ _ _ WG2) (we_sym _ _ _ _ E)).
        * exact (wf_exp_eq_conv _ _ _ _ _ _ (we_wk _ _ _ _ _ Hk HG2 (lookup_here _ _ _)) HB1
            (we_sym _ _ _ _ (wf_type_comp _ _ _ _ _ _ _ WG2 WG1 HA'))). }
  assert (EY2 : wf_exp_eq ((k,B')::(z,A0)::G) (explicit A0 (compose weaken weaken))
    (explicit (var y) s) (var k)).
  { exact (wf_exp_eq_conv _ _ _ _ _ _ (we_here _ _ _ _ _ _ _ Hy HPW HB Wvar) HB1 Etail). }
  apply we_sym. eapply we_trans; [exact (we_eq_sub _ _ _ _ _ _ _ HS HB0 HVx HVy)|].
  eapply we_eq; [exact Etype| |].
  - exact (wf_exp_eq_conv _ _ _ _ _ _ EX2 Hshift (we_sym _ _ _ _ Etype)).
  - exact (wf_exp_eq_conv _ _ _ _ _ _ EY2 Hshift (we_sym _ _ _ _ Etype)).
Qed.

Lemma wf_eq_lift_proof G D f A x y z k i :
  new D x -> new ((x,A)::D) y -> new G z -> new ((z,explicit A f)::G) k ->
  wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp_eq ((k,explicit (explicit A f) weaken)::(z,explicit A f)::G) (typ i)
    (eq_ty (explicit (explicit A f) (compose weaken weaken)) (var z) (var k))
    (explicit (eq_ty (explicit A (compose weaken weaken)) (var x) (var y))
      (rename_lift (rename_lift f x z) y k)).
Proof.
  intros. eapply wf_eq_lift_proof_as; eauto using wf_type_sub, exp_eq_refl.
Qed.

Lemma wf_eq_lift_telescope_as G D f A A0 x y q z k l i :
  new_triple D A x y q -> new_triple G A0 z k l ->
  wf_sub G D f -> wf_exp D (typ i) A ->
  wf_exp G (typ i) A0 -> wf_exp_eq G (typ i) A0 (explicit A f) ->
  wf_sub (eq_ctx G A0 z k l) (eq_ctx D A x y q)
    (rename_lift (rename_lift (rename_lift f x z) y k) q l).
Proof.
  intros (Hx & Hy & Hq) (Hz & Hk & Hl) HF HA HA' EA.
  pose proof (wf_eq_lift_prefix_as _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA HA' EA) as HS.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HAww & HX & HY).
  destruct (eq_prefix_variables _ _ _ _ _ Hz Hk HA') as (HBww & HZ & HK).
  unfold eq_ctx.
  exact (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hq Hl HS (wt_eq _ _ _ _ _ HAww HX HY)
    (wt_eq _ _ _ _ _ HBww HZ HK) (wf_eq_lift_proof_as _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA HA' EA)).
Qed.

Lemma wf_eq_lift_telescope G D f A x y q z k l i :
  new_triple D A x y q -> new_triple G (explicit A f) z k l ->
  wf_sub G D f -> wf_exp D (typ i) A ->
  wf_sub (eq_ctx G (explicit A f) z k l) (eq_ctx D A x y q)
    (rename_lift (rename_lift (rename_lift f x z) y k) q l).
Proof.
  intros. eapply wf_eq_lift_telescope_as; eauto using wf_type_sub, exp_eq_refl.
Qed.

Lemma rename_lift_assign G D E f g p A B x z N i :
  new D x -> new G z -> wf_sub G D f -> wf_sub E G g -> wf_exp D (typ i) A ->
  wf_exp G (typ i) B -> wf_exp_eq G (typ i) B (explicit A f) ->
  wf_exp E (explicit B g) N ->
  wf_sub E D p -> wf_sub_eq E D (compose f g) p ->
  wf_sub E ((x,A)::D) (extend p x N) /\
  wf_sub_eq E ((x,A)::D) (compose (rename_lift f x z) (extend g z N)) (extend p x N).
Proof.
  intros Hx Hz HF HG HA HB EB HN HP EP.
  pose proof (ws_comp _ _ _ _ _ HG HF) as HC.
  assert (EQ : wf_exp_eq E (typ i) (explicit B g) (explicit A (compose f g))).
  { eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ HG (sub_eq_refl _ _ _ HG) EB)|].
    apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ HG HF HA). }
  pose proof (wf_exp_conv _ _ _ _ _ HN (wf_type_sub _ _ _ _ _ HC HA) EQ) as HN'.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HC EP (exp_eq_refl _ _ _ HA)) as EQ'.
  split.
  - exact (ws_ext _ _ _ _ _ _ _ Hx HP HA
      (wf_exp_conv _ _ _ _ _ HN' (wf_type_sub _ _ _ _ _ HP HA) EQ')).
  - eapply wse_trans; [exact (rename_lift_apply_as _ _ _ _ _ _ _ _ _ _ _ Hx Hz HF HG HA HB EB HN)|].
    exact (wse_ext _ _ _ _ _ _ _ _ _ Hx EP HA (exp_eq_refl _ _ _ HN')).
Qed.

Definition rename_eq_lift f x y q z k l :=
  rename_lift (rename_lift (rename_lift f x z) y k) q l.

Lemma wf_eq_result_lift G D f A B x y q z k l U V P i j :
  new_triple D A x y q -> new_triple G (explicit A f) z k l ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp (eq_ctx D A x y q) (typ j) B ->
  wf_exp G (explicit A f) U -> wf_exp G (explicit A f) V ->
  wf_exp G (eq_ty (explicit A f) U V) P ->
  wf_sub G (eq_ctx D A x y q) (extend (extend (extend f x U) y V) q P) /\
  wf_exp_eq G (typ j) (eq_result (explicit B (rename_eq_lift f x y q z k l)) identity z k l U V P)
    (eq_result B f x y q U V P).
Proof.
  intros HD HG HF HA HB HU HV HP.
  destruct HD as (Hx & Hy & Hq). destruct HG as (Hz & Hk & Hl).
  set (A' := explicit A f).
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HA'.
  pose proof (ws_id _ (wf_exp_ctx _ _ _ HA')) as HI.
  pose proof (ws_inst _ _ _ _ _ Hz HA' HU) as HX.
  destruct (wf_eq_result_prefix _ _ _ _ _ _ _ _ (conj Hz (conj Hk Hl)) HA' HU HV) as (HXY & EY & HQ & EP).
  pose proof (wf_eq_result_substitution _ _ _ _ _ _ _ _ _ (conj Hz (conj Hk Hl)) HA' HU HV HP) as HXYZ.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx HF HA) as HL.
  pose proof (wf_eq_lift_prefix _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA) as HL2.
  pose proof (wf_eq_lift_telescope _ _ _ _ _ _ _ _ _ _ _ (conj Hx (conj Hy Hq)) (conj Hz (conj Hk Hl)) HF HA) as HL3.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ HL))) HA) as HAw.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HL))) HA') as HBw.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HAww & Hvarx & Hvary).
  pose proof (wf_exp_conv _ _ _ _ _ HU (wf_type_sub _ _ _ _ _ HI HA') (we_sym _ _ _ _ (we_id _ _ _ HA'))) as HU'.
  pose proof (wf_exp_conv _ _ _ _ _ HV (wf_type_sub _ _ _ _ _ HX HBw) (we_sym _ _ _ _ EY)) as HV'.
  pose proof (wf_exp_conv _ _ _ _ _ HP (wf_type_sub _ _ _ _ _ HXY HQ) (we_sym _ _ _ _ EP)) as HP'.
  destruct (rename_lift_assign _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz HF HI HA HA' (exp_eq_refl _ _ _ HA') HU' HF (wse_id_l _ _ _ HF))
    as (HS1 & ES1).
  destruct (rename_lift_assign _ _ _ _ _ _ _ _ _ _ _ _ Hy Hk HL HX HAw HBw
    (wf_eq_lift_endpoint _ _ _ _ _ _ _ Hx Hz HF HA) HV' HS1 ES1) as (HS2 & ES2).
  destruct (rename_lift_assign _ _ _ _ _ _ _ _ _ _ _ _ Hq Hl HL2 HXY (wt_eq _ _ _ _ _ HAww Hvarx Hvary) HQ
    (wf_eq_lift_proof _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA) HP' HS2 ES2) as (HS3 & ES3).
  split; [exact HS3|]. unfold eq_result. unfold rename_eq_lift.
  eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HXYZ HL3 HB)|].
  exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HXYZ HL3) ES3 (exp_eq_refl _ _ _ HB)).
Qed.

Definition eq_branch_sub A x y q :=
  extend (extend identity y (var x)) q (refl_tm (explicit A weaken) (var x)).

Lemma wf_eq_branch_prefix G A x y q i :
  new_triple G A x y q -> wf_exp G (typ i) A ->
  let D := (x,A)::G in
  let B := explicit A weaken in
  let s := extend identity y (var x) in
  let Q := eq_ty (explicit A (compose weaken weaken)) (var x) (var y) in
  wf_exp D (typ i) B /\ wf_exp D B (var x) /\
  wf_exp D (explicit B identity) (var x) /\
  wf_sub D ((y,B)::D) s /\ wf_exp ((y,B)::D) (typ i) Q /\
  wf_exp_eq D (typ i) (explicit Q s) (eq_ty B (var x) (var x)) /\
  wf_exp D (explicit Q s) (refl_tm B (var x)).
Proof.
  intros (Hx & Hy & Hq) HA. cbv zeta.
  set (D := (x,A)::G).
  set (B := explicit A weaken).
  set (s := extend identity y (var x)).
  set (Q := eq_ty (explicit A (compose weaken weaken)) (var x) (var y)).
  pose proof (wc_cons _ _ _ _ Hx (wf_exp_ctx _ _ _ HA) HA) as HD.
  pose proof (ws_weaken _ _ _ HD) as W1.
  pose proof (ws_id _ HD) as HI.
  pose proof (wf_type_sub _ _ _ _ _ W1 HA) as HB.
  pose proof (wt_var _ _ _ HD (lookup_here _ _ _)) as HX.
  pose proof (wf_exp_conv _ _ _ _ _ HX (wf_type_sub _ _ _ _ _ HI HB)
    (we_sym _ _ _ _ (we_id _ _ _ HB))) as HX'.
  pose proof (ws_ext _ _ _ _ _ _ _ Hy HI HB HX') as HS.
  pose proof (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ HS))) as W2.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HT & HX2 & HY2).
  pose proof (wt_eq _ _ _ _ _ HT HX2 HY2) as HQ.
  pose proof (wse_drop _ _ _ _ _ _ _ Hy HI HB HX') as ED.
  assert (ET : wf_exp_eq D (typ i) (explicit (explicit A (compose weaken weaken)) s) B).
  { eapply we_trans.
    - exact (wf_type_eq_sub _ _ _ _ _ _ _ HS (sub_eq_refl _ _ _ HS) (wf_type_comp _ _ _ _ _ _ _ W2 W1 HA)).
    - eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HS W2 HB)|].
      eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HS W2) ED (exp_eq_refl _ _ _ HB))|].
      exact (we_id _ _ _ HB). }
  assert (Ex : wf_exp_eq D B (explicit (var x) s) (var x)).
  { eapply we_trans; [|exact (we_id _ _ _ HX)].
    exact (wf_exp_eq_conv _ _ _ _ _ _ (we_there _ _ _ _ _ _ _ _ _ Hy HI HB HX' (lookup_here _ _ _))
      HB (we_id _ _ _ HB)). }
  pose proof (wf_exp_eq_conv _ _ _ _ _ _ (we_here _ _ _ _ _ _ _ Hy HI HB HX') HB (we_id _ _ _ HB)) as Ey.
  assert (EQ : wf_exp_eq D (typ i) (explicit Q s) (eq_ty B (var x) (var x))).
  { eapply we_trans; [exact (we_eq_sub _ _ _ _ _ _ _ HS HT HX2 HY2)|].
    eapply we_eq; [exact ET| |].
    - exact (wf_exp_eq_conv _ _ _ _ _ _ Ex (wf_type_sub _ _ _ _ _ HS HT) (we_sym _ _ _ _ ET)).
    - exact (wf_exp_eq_conv _ _ _ _ _ _ Ey (wf_type_sub _ _ _ _ _ HS HT) (we_sym _ _ _ _ ET)). }
  repeat split; try assumption.
  exact (wf_exp_conv _ _ _ _ _ (wt_refl _ _ _ _ HB HX) (wf_type_sub _ _ _ _ _ HS HQ) (we_sym _ _ _ _ EQ)).
Qed.

Lemma wf_eq_branch_substitution G A x y q i :
  new_triple G A x y q -> wf_exp G (typ i) A ->
  wf_sub ((x,A)::G) (eq_ctx G A x y q) (eq_branch_sub A x y q).
Proof.
  intros Hnew HA.
  destruct (wf_eq_branch_prefix _ _ _ _ _ _ Hnew HA) as (_ & _ & _ & HS & HQ & _ & HP).
  exact (ws_ext _ _ _ _ _ _ _ (proj2 (proj2 Hnew)) HS HQ HP).
Qed.

Lemma wf_eq_lift_branch G D f A B x y q z k l i j :
  new_triple D A x y q -> new_triple G (explicit A f) z k l ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp (eq_ctx D A x y q) (typ j) B ->
  wf_exp_eq ((z,explicit A f)::G) (typ j)
    (explicit (eq_branch_type A B x y q) (rename_lift f x z))
    (eq_branch_type (explicit A f) (explicit B (rename_eq_lift f x y q z k l)) z k l).
Proof.
  intros HD HG HF HA HB.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HA'.
  destruct (wf_eq_branch_prefix _ _ _ _ _ _ HD HA) as (HAw & HX & HX' & HS & HQ & EQ & HP).
  destruct (wf_eq_branch_prefix _ _ _ _ _ _ HG HA') as (HA'w & HZ & HZ' & HT & HK & EK & HR).
  pose proof (wf_eq_branch_substitution _ _ _ _ _ _ HD HA) as HBS.
  pose proof (wf_eq_branch_substitution _ _ _ _ _ _ HG HA') as HBT.
  destruct HD as (Hx & Hy & Hq). destruct HG as (Hz & Hk & Hl).
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ Hz Hx HF HA) as HL.
  pose proof (wf_eq_lift_prefix _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA) as HL2.
  pose proof (wf_eq_lift_telescope _ _ _ _ _ _ _ _ _ _ _ (conj Hx (conj Hy Hq)) (conj Hz (conj Hk Hl)) HF HA) as HL3.
  destruct (wf_sub_ctx _ _ _ HL) as (HG1 & HD1).
  pose proof (ws_id _ HG1) as IG.
  pose proof (ws_id _ HD1) as ID.
  pose proof (wf_eq_lift_endpoint _ _ _ _ _ _ _ Hx Hz HF HA) as E.
  destruct (rename_lift_assign _ _ _ _ _ _ _ _ _ _ _ _ Hy Hk HL IG HAw HA'w E HZ' HL (wse_id_l _ _ _ HL))
    as (Hk' & Ek').
  destruct (rename_lift_assign _ _ _ _ _ _ _ _ _ _ _ _ Hq Hl HL2 HT HQ HK
    (wf_eq_lift_proof _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA) HR Hk' Ek') as (Hq' & Eq').
  assert (EV : wf_exp_eq ((z,explicit A f)::G) (explicit (explicit A weaken) (rename_lift f x z))
    (explicit (var x) (rename_lift f x z)) (var z)).
  { destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz HF HA HA' (exp_eq_refl _ _ _ HA')) as (HFw & HV).
    eapply wf_exp_eq_conv; [exact (we_here _ _ _ _ _ _ _ Hx HFw HA HV)|exact (wf_type_sub _ _ _ _ _ HL HAw)|].
    eapply we_trans; [exact (wf_type_comp _ _ _ _ _ _ _ (ws_weaken _ _ _ HG1) HF HA)|exact E]. }
  destruct (wf_push_extension _ _ _ _ _ _ _ _ _ _ Hy ID HL HAw HX' HL (wse_id_r _ _ _ HL))
    as (HSp & ESp).
  assert (ESp' : wf_sub_eq ((z,explicit A f)::G) ((y,explicit A weaken)::(x,A)::D)
    (compose (extend identity y (var x)) (rename_lift f x z)) (extend (rename_lift f x z) y (var z))).
  { eapply wse_trans; [exact ESp|].
    exact (wse_ext _ _ _ _ _ _ _ _ _ Hy (sub_eq_refl _ _ _ HL) HAw EV). }
  assert (ERP : wf_exp_eq ((z,explicit A f)::G) (explicit (eq_ty (explicit A weaken) (var x) (var x))
      (rename_lift f x z))
    (explicit (refl_tm (explicit A weaken) (var x)) (rename_lift f x z))
    (refl_tm (explicit (explicit A f) weaken) (var z))).
  { eapply we_trans; [exact (we_refl_sub _ _ _ _ _ _ HL HAw HX)|].
    eapply wf_exp_eq_conv.
    - exact (we_refl _ _ _ _ _ _ (we_sym _ _ _ _ E) EV).
    - exact (wf_type_sub _ _ _ _ _ HL (wt_eq _ _ _ _ _ HAw HX HX)).
    - apply we_sym. exact (we_eq_sub _ _ _ _ _ _ _ HL HAw HX HX). }
  destruct (wf_push_extension _ _ _ _ _ _ _ _ _ _ Hq HS HL HQ HP Hk' ESp') as (HTp & EPp).
  assert (EPP : wf_sub_eq ((z,explicit A f)::G) (eq_ctx D A x y q)
    (compose (eq_branch_sub A x y q) (rename_lift f x z))
    (extend (extend (rename_lift f x z) y (var z)) q (refl_tm (explicit (explicit A f) weaken) (var z)))).
  { eapply wse_trans; [exact EPp|]. eapply wse_ext; [exact Hq|exact (sub_eq_refl _ _ _ Hk')|exact HQ|].
    eapply wf_exp_eq_conv; [exact ERP|exact (wf_type_sub _ _ _ _ _ Hk' HQ)|].
    apply we_sym. eapply we_trans.
    - apply we_sym. exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HL HS) ESp' (exp_eq_refl _ _ _ HQ)).
    - eapply we_trans; [exact (wf_type_comp _ _ _ _ _ _ _ HL HS HQ)|].
      exact (wf_type_eq_sub _ _ _ _ _ _ _ HL (sub_eq_refl _ _ _ HL) EQ). }
  unfold eq_branch_type. change (wf_exp_eq ((z,explicit A f)::G) (typ j) (explicit (explicit B (eq_branch_sub A x y q)) (rename_lift f x z))
    (explicit (explicit B (rename_eq_lift f x y q z k l)) (eq_branch_sub (explicit A f) z k l))).
  eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HL HBS HB)|].
  eapply we_trans; [|exact (wf_type_comp _ _ _ _ _ _ _ HBT HL3 HB)].
  eapply wf_type_eq_sub; [exact (ws_comp _ _ _ _ _ HL HBS)| |exact (exp_eq_refl _ _ _ HB)].
  exact (wse_trans _ _ _ _ _ EPP (wse_sym _ _ _ _ Eq')).
Qed.

Lemma wf_eq_lift_reflexive D A x y q i :
  new_triple D A x y q -> wf_exp D (typ i) A ->
  wf_sub (eq_ctx D A x y q) (eq_ctx D A x y q) (rename_eq_lift identity x y q x y q) /\
  wf_sub_eq (eq_ctx D A x y q) (eq_ctx D A x y q) (rename_eq_lift identity x y q x y q) identity.
Proof.
  intros (Hx & Hy & Hq) HA.
  pose proof (wf_exp_ctx _ _ _ HA) as HD.
  pose proof (ws_id _ HD) as HI.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hx Hx HI HA HA (we_sym _ _ _ _ (we_id _ _ _ HA))) as HL.
  pose proof (rename_lift_identity _ _ _ _ _ Hx HD HA HI (wse_id _ HD)) as EL.
  pose proof (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HL))) as HW.
  pose proof (wf_type_sub _ _ _ _ _ HW HA) as HB.
  pose proof (wf_exp_eq_self_sub _ _ _ _ HB HL EL) as EB.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hy Hy HL HB HB EB) as HL2.
  pose proof (rename_lift_identity _ _ _ _ _ Hy (wf_exp_ctx _ _ _ HB) HB HL EL) as EL2.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HT & HX & HY).
  pose proof (wt_eq _ _ _ _ _ HT HX HY) as HQ.
  pose proof (wf_exp_eq_self_sub _ _ _ _ HQ HL2 EL2) as EQ.
  unfold rename_eq_lift, eq_ctx.
  split.
  - exact (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hq Hq HL2 HQ HQ EQ).
  - exact (rename_lift_identity _ _ _ _ _ Hq (wf_exp_ctx _ _ _ HQ) HQ HL2 EL2).
Qed.

Lemma wf_exp_eq_eqrec_rename D A x y q B BR U V P z k l i j :
  new_triple D A x y q -> wf_exp D (typ i) A -> wf_exp D A U -> wf_exp D A V ->
  wf_exp (eq_ctx D A x y q) (typ j) B -> wf_exp ((x,A)::D) (eq_branch_type A B x y q) BR ->
  wf_exp D (eq_ty A U V) P ->
  wf_exp_eq D (eq_result B identity x y q U V P) (eqrec A x y q B x BR U V P)
    (eqrec (explicit A identity) z k l (explicit B (rename_eq_lift identity x y q z k l))
      z (explicit BR (rename_lift identity x z)) U V P).
Proof.
  intros Hnew HA HU HV HB HBR HP.
  pose proof (wf_exp_ctx _ _ _ HA) as HD.
  pose proof (ws_id _ HD) as HI.
  pose proof (we_sym _ _ _ _ (we_id _ _ _ HA)) as EA.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ (proj1 Hnew) (proj1 Hnew) HI HA HA EA) as HL.
  pose proof (rename_lift_identity _ _ _ _ _ (proj1 Hnew) HD HA HI (wse_id _ HD)) as EL.
  destruct (wf_eq_lift_reflexive _ _ _ _ _ _ Hnew HA) as (HL3 & EL3).
  eapply we_alpha with (A := eq_result B identity x y q U V P) (M := eqrec A x y q B x BR U V P)
    (N := eqrec (explicit A identity) x y q (explicit B (rename_eq_lift identity x y q x y q))
      x (explicit BR (rename_lift identity x x)) U V P).
  - eapply we_eqrec; [exact Hnew|exact HA|exact HU|exact HV|exact EA|exact (exp_eq_refl _ _ _ HU)|
      exact (exp_eq_refl _ _ _ HV)|exact (wf_exp_eq_self_sub _ _ _ _ HB HL3 EL3)|
      exact (wf_exp_eq_self_sub _ _ _ _ HBR HL EL)|exact (exp_eq_refl _ _ _ HP)].
  - apply exp_alpha_refl.
  - apply exp_alpha_refl.
  - unfold rename_eq_lift. simpl. repeat split; try apply exp_alpha_refl; try (rewrite !Nat.eqb_refl; reflexivity).
    + exact (proj1 alpha_reflexive B [q;y;x]).
    + exact (proj1 alpha_reflexive BR [x]).
Qed.

Lemma wf_exp_eq_eqrec_lift G D f A x y q B BR U V P z k l i j :
  new_triple D A x y q -> new_triple D (explicit A identity) z k l ->
  new_triple G (explicit (explicit A identity) f) z k l ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp D A U -> wf_exp D A V ->
  wf_exp (eq_ctx D A x y q) (typ j) B -> wf_exp ((x,A)::D) (eq_branch_type A B x y q) BR ->
  wf_exp D (eq_ty A U V) P ->
  wf_exp_eq G (explicit (eq_result B identity x y q U V P) f) (explicit (eqrec A x y q B x BR U V P) f)
    (eqrec (explicit (explicit A identity) f) z k l
      (explicit (explicit B (rename_eq_lift identity x y q z k l)) (rename_eq_lift f z k l z k l))
      z (explicit (explicit BR (rename_lift identity x z)) (rename_lift f z z))
      (explicit U f) (explicit V f) (explicit P f)).
Proof.
  intros Hnew HD HG HF HA HU HV HB HBR HP.
  pose proof (ws_id _ (wf_exp_ctx _ _ _ HA)) as HI.
  pose proof (wf_type_sub _ _ _ _ _ HI HA) as HA'.
  pose proof (we_sym _ _ _ _ (we_id _ _ _ HA)) as EA.
  pose proof (wf_exp_conv _ _ _ _ _ HU HA' EA) as HU'.
  pose proof (wf_exp_conv _ _ _ _ _ HV HA' EA) as HV'.
  pose proof (wt_eq _ _ _ _ _ HA' HU' HV') as HPty.
  pose proof (wf_exp_conv _ _ _ _ _ HP HPty
    (we_eq _ _ _ _ _ _ _ _ EA (exp_eq_refl _ _ _ HU) (exp_eq_refl _ _ _ HV))) as HP'.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ (proj1 HD) (proj1 Hnew) HI HA) as HL.
  pose proof (wf_eq_lift_telescope _ _ _ _ _ _ _ _ _ _ _ Hnew HD HI HA) as HL3.
  pose proof (wf_type_sub _ _ _ _ _ HL3 HB) as HB'.
  pose proof (wf_eq_branch_substitution _ _ _ _ _ _ HD HA') as HBsub.
  pose proof (wf_type_sub _ _ _ _ _ HBsub HB') as HBRty.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ HL HBR) HBRty
    (wf_eq_lift_branch _ _ _ _ _ _ _ _ _ _ _ _ _ Hnew HD HI HA HB)) as HBR'.
  destruct (wf_eq_result_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hnew HD HI HA HB HU' HV' HP') as (_ & ER).
  destruct (wf_eq_result_under_sub _ _ _ _ _ _ _ _ _ _ _ _ _ HD HF HA' HU' HV' HP' HB') as (_ & E).
  pose proof (wf_type_sub _ _ _ _ _ HF (wf_eq_result _ _ _ _ _ _ _ _ _ _ _ Hnew HA HU HV HB HP)) as HT.
  eapply we_trans.
  - exact (we_sub _ _ _ _ _ _ _ (wf_exp_eq_eqrec_rename _ _ _ _ _ _ _ _ _ _ z k l _ _ Hnew HA HU HV HB HBR HP)
      (sub_eq_refl _ _ _ HF)).
  - eapply wf_exp_eq_conv; [exact (we_eqrec_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA' HU' HV' HB' HBR' HP')|exact HT|].
    eapply we_trans; [apply we_sym; exact E|].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ HF (sub_eq_refl _ _ _ HF) ER).
Qed.

Lemma fresh_eq_labels G D : exists z k l,
  new_triple G nat_type z k l /\ new_triple D nat_type z k l.
Proof.
  destruct (fresh_for_contexts G D) as (z & Hz & Hz').
  destruct (fresh_for_contexts ((z,nat_type)::G) ((z,nat_type)::D)) as (k & Hk & Hk').
  destruct (fresh_for_contexts ((k,nat_type)::(z,nat_type)::G) ((k,nat_type)::(z,nat_type)::D)) as (l & Hl & Hl').
  exists z,k,l. repeat split; assumption.
Qed.

Lemma wf_type_eq_compose_target G D E f g A B C i :
  wf_sub G D g -> wf_sub D E f -> wf_exp E (typ i) A ->
  wf_exp_eq D (typ i) B (explicit A f) ->
  wf_exp_eq G (typ i) C (explicit B g) ->
  wf_exp_eq G (typ i) C (explicit A (compose f g)).
Proof.
  intros HG HF HA EB EC.
  eapply we_trans; [exact EC|]. eapply we_trans.
  - exact (wf_type_eq_sub _ _ _ _ _ _ _ HG (sub_eq_refl _ _ _ HG) EB).
  - apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ HG HF HA).
Qed.

Lemma wf_eq_lift_compose G D E f g A A1 A2 x y q z k l s t v i :
  new_triple D A x y q -> new_triple G A1 z k l -> new_triple E A2 s t v ->
  wf_sub G D f -> wf_sub E G g ->
  wf_exp D (typ i) A -> wf_exp G (typ i) A1 -> wf_exp E (typ i) A2 ->
  wf_exp_eq G (typ i) A1 (explicit A f) -> wf_exp_eq E (typ i) A2 (explicit A1 g) ->
  wf_sub_eq ((s,A2)::E) ((x,A)::D) (compose (rename_lift f x z) (rename_lift g z s))
    (rename_lift (compose f g) x s) /\
  wf_sub_eq (eq_ctx E A2 s t v) (eq_ctx D A x y q)
    (compose (rename_eq_lift f x y q z k l) (rename_eq_lift g z k l s t v))
    (rename_eq_lift (compose f g) x y q s t v).
Proof.
  intros (Hx & Hy & Hq) (Hz & Hk & Hl) (Hs & Ht & Hv) HF HG HA H1 H2 E1 E2.
  pose proof (rename_lift_compose_as _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz Hs HF HG HA H1 H2 E1 E2) as EX.
  split; [exact EX|].
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hx Hz HF HA H1 E1) as HP.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hz Hs HG H1 H2 E2) as HR.
  pose proof (wf_eq_lift_endpoint_as _ _ _ _ _ _ _ _ Hx Hz HF HA H1 E1) as EAw.
  pose proof (wf_eq_lift_endpoint_as _ _ _ _ _ _ _ _ Hz Hs HG H1 H2 E2) as EBw.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ HP))) HA) as HAw.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HP))) H1) as H1w.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HR))) H2) as H2w.
  set (p := rename_lift f x z) in *.
  set (r := rename_lift g z s) in *.
  assert (EY : wf_sub_eq ((t,explicit A2 weaken)::(s,A2)::E) ((y,explicit A weaken)::(x,A)::D)
    (compose (rename_lift p y k) (rename_lift r k t)) (rename_lift (rename_lift (compose f g) x s) y t)).
  { eapply wse_trans.
    - exact (rename_lift_compose_as _ _ _ _ _ _ _ _ _ _ _ _ Hy Hk Ht HP HR HAw H1w H2w EAw EBw).
    - exact (rename_lift_congruent _ _ _ _ _ _ _ _ _ Hy Ht (ws_comp _ _ _ _ _ HR HP) EX HAw H2w
        (wf_type_eq_compose_target _ _ _ _ _ _ _ _ _ HR HP HAw EAw EBw)). }
  pose proof (wf_eq_lift_prefix_as _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA H1 E1) as HP2.
  pose proof (wf_eq_lift_prefix_as _ _ _ _ _ _ _ _ _ _ Hz Hk Hs Ht HG H1 H2 E2) as HR2.
  pose proof (wf_eq_lift_proof_as _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA H1 E1) as EAq.
  pose proof (wf_eq_lift_proof_as _ _ _ _ _ _ _ _ _ _ Hz Hk Hs Ht HG H1 H2 E2) as EBq.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HT & HX & HY).
  destruct (eq_prefix_variables _ _ _ _ _ Hz Hk H1) as (HT1 & HX1 & HY1).
  destruct (eq_prefix_variables _ _ _ _ _ Hs Ht H2) as (HT2 & HX2 & HY2).
  pose proof (wt_eq _ _ _ _ _ HT HX HY) as HQA.
  pose proof (wt_eq _ _ _ _ _ HT1 HX1 HY1) as HQ1.
  pose proof (wt_eq _ _ _ _ _ HT2 HX2 HY2) as HQ2.
  unfold eq_ctx, rename_eq_lift. eapply wse_trans.
  - exact (rename_lift_compose_as _ _ _ _ _ _ _ _ _ _ _ _ Hq Hl Hv HP2 HR2 HQA HQ1 HQ2 EAq EBq).
  - exact (rename_lift_congruent _ _ _ _ _ _ _ _ _ Hq Hv (ws_comp _ _ _ _ _ HR2 HP2) EY HQA HQ2
      (wf_type_eq_compose_target _ _ _ _ _ _ _ _ _ HR2 HP2 HQA EAq EBq)).
Qed.

Lemma wf_eq_lift_compose_identity G D f A x y q z k l i :
  new_triple D A x y q -> new_triple D (explicit A identity) z k l ->
  new_triple G (explicit A f) z k l -> wf_sub G D f -> wf_exp D (typ i) A ->
  wf_sub_eq ((z,explicit A f)::G) ((x,A)::D)
    (compose (rename_lift identity x z) (rename_lift f z z)) (rename_lift f x z) /\
  wf_sub_eq (eq_ctx G (explicit A f) z k l) (eq_ctx D A x y q)
    (compose (rename_eq_lift identity x y q z k l) (rename_eq_lift f z k l z k l))
    (rename_eq_lift f x y q z k l).
Proof.
  intros HD HD1 HG HF HA.
  pose proof (ws_id _ (wf_exp_ctx _ _ _ HA)) as HI.
  pose proof (ws_comp _ _ _ _ _ HF HI) as HIF.
  pose proof (wf_type_sub _ _ _ _ _ HI HA) as HA1.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HA2.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HF (sub_eq_refl _ _ _ HF) (we_sym _ _ _ _ (we_id _ _ _ HA))) as EA.
  destruct (wf_eq_lift_compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1 HG HI HF HA HA1 HA2
    (exp_eq_refl _ _ _ HA1) EA) as (EX & EQ).
  destruct HD as (Hx & Hy & Hq). destruct HG as (Hz & Hk & Hl).
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HIF (wse_id_r _ _ _ HF) (exp_eq_refl _ _ _ HA)) as ET.
  pose proof (rename_lift_congruent _ _ _ _ _ _ _ _ _ Hx Hz HIF (wse_id_r _ _ _ HF) HA HA2
    (we_sym _ _ _ _ ET)) as E1.
  split; [exact (wse_trans _ _ _ _ _ EX E1)|].
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ Hx Hz HIF HA HA2 (we_sym _ _ _ _ ET)) as HL.
  pose proof (wf_eq_lift_prefix_as _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HIF HA HA2 (we_sym _ _ _ _ ET)) as HL2.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ HL))) HA) as HAw.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ HL))) HA2) as HBw.
  pose proof (wf_eq_lift_endpoint_as _ _ _ _ _ _ _ _ Hx Hz HIF HA HA2 (we_sym _ _ _ _ ET)) as Ew.
  pose proof (rename_lift_congruent _ _ _ _ _ _ _ _ _ Hy Hk HL E1 HAw HBw Ew) as E2.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HT & HX & HY).
  destruct (eq_prefix_variables _ _ _ _ _ Hz Hk HA2) as (HT' & HZ & HK).
  eapply wse_trans; [exact EQ|].
  unfold rename_eq_lift, eq_ctx.
  exact (rename_lift_congruent _ _ _ _ _ _ _ _ _ Hq Hl HL2 E2 (wt_eq _ _ _ _ _ HT HX HY)
    (wt_eq _ _ _ _ _ HT' HZ HK) (wf_eq_lift_proof_as _ _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HIF HA HA2 (we_sym _ _ _ _ ET))).
Qed.

Definition lifted_eqrec A x y q B BR f z k l U V P :=
  eqrec (explicit A f) z k l (explicit B (rename_eq_lift f x y q z k l)) z
    (explicit BR (rename_lift f x z)) U V P.

Lemma wf_eq_lift_branch_term G D f A B BR x y q z k l i j :
  new_triple D A x y q -> new_triple G (explicit A f) z k l ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp (eq_ctx D A x y q) (typ j) B ->
  wf_exp ((x,A)::D) (eq_branch_type A B x y q) BR ->
  wf_exp ((z,explicit A f)::G)
    (eq_branch_type (explicit A f) (explicit B (rename_eq_lift f x y q z k l)) z k l)
    (explicit BR (rename_lift f x z)).
Proof.
  intros HD HG HF HA HB HBR.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ (proj1 HG) (proj1 HD) HF HA) as H.
  pose proof (wf_eq_lift_telescope _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA) as HL.
  pose proof (wf_eq_branch_substitution _ _ _ _ _ _ HG (wf_type_sub _ _ _ _ _ HF HA)) as HGs.
  exact (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ H HBR)
    (wf_type_sub _ _ _ _ _ HGs (wf_type_sub _ _ _ _ _ HL HB))
    (wf_eq_lift_branch _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB)).
Qed.

Lemma wf_exp_eq_eqrec_lift_flat G D f A x y q B BR U V P z k l i j :
  new_triple D A x y q -> new_triple D (explicit A identity) z k l ->
  new_triple G (explicit A f) z k l ->
  wf_sub G D f -> wf_exp D (typ i) A -> wf_exp D A U -> wf_exp D A V ->
  wf_exp (eq_ctx D A x y q) (typ j) B -> wf_exp ((x,A)::D) (eq_branch_type A B x y q) BR ->
  wf_exp D (eq_ty A U V) P ->
  wf_exp_eq G (explicit (eq_result B identity x y q U V P) f) (explicit (eqrec A x y q B x BR U V P) f)
    (lifted_eqrec A x y q B BR f z k l (explicit U f) (explicit V f) (explicit P f)).
Proof.
  intros HD HD1 HG HF HA HU HV HB HBR HP.
  set (A2 := explicit A f).
  pose proof (ws_id _ (wf_exp_ctx _ _ _ HA)) as HI.
  pose proof (wf_type_sub _ _ _ _ _ HI HA) as HA1.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HA2.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ HF (sub_eq_refl _ _ _ HF) (we_sym _ _ _ _ (we_id _ _ _ HA))) as EA.
  pose proof (wt_sub _ _ _ _ _ HF HU) as HU2.
  pose proof (wt_sub _ _ _ _ _ HF HV) as HV2.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ HF HP) (wt_eq _ _ _ _ _ HA2 HU2 HV2)
    (we_eq_sub _ _ _ _ _ _ _ HF HA HU HV)) as HP2.
  pose proof (wf_eq_lift_telescope _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA) as HT.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ (proj1 HG) (proj1 HD) HF HA) as HL.
  pose proof (wf_type_sub _ _ _ _ _ HT HB) as HB2.
  pose proof (wf_eq_lift_branch_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB HBR) as HBR2.
  destruct (wf_eq_lift_compose_identity _ _ _ _ _ _ _ _ _ _ _ HD HD1 HG HF HA) as (EX & EQ).
  pose proof (wf_eq_lift_telescope _ _ _ _ _ _ _ _ _ _ _ HD HD1 HI HA) as HS1.
  pose proof (wf_eq_lift_telescope_as _ _ _ _ _ _ _ _ _ _ _ _ HD1 HG HF HA1 HA2 EA) as HS2.
  pose proof (wf_sub_rename_lift _ _ _ _ _ _ _ (proj1 HD1) (proj1 HD) HI HA) as HL1.
  pose proof (wf_sub_rename_lift_as _ _ _ _ _ _ _ _ (proj1 HD1) (proj1 HG) HF HA1 HA2 EA) as HL2.
  assert (EB : wf_exp_eq (eq_ctx G A2 z k l) (typ j)
    (explicit B (rename_eq_lift f x y q z k l))
    (explicit (explicit B (rename_eq_lift identity x y q z k l)) (rename_eq_lift f z k l z k l))).
  { apply we_sym. eapply we_trans; [apply we_sym; exact (wf_type_comp _ _ _ _ _ _ _ HS2 HS1 HB)|].
    exact (wf_type_eq_sub _ _ _ _ _ _ _ (ws_comp _ _ _ _ _ HS2 HS1) EQ (exp_eq_refl _ _ _ HB)). }
  assert (EBR : wf_exp_eq ((z,A2)::G) (eq_branch_type A2 (explicit B (rename_eq_lift f x y q z k l)) z k l)
    (explicit BR (rename_lift f x z))
    (explicit (explicit BR (rename_lift identity x z)) (rename_lift f z z))).
  { apply we_sym. eapply wf_exp_eq_conv.
    - exact (wf_exp_eq_compose_sub _ _ _ _ _ _ _ _ HL2 HL1 HBR HL EX).
    - exact (wf_type_sub _ _ _ _ _ (wf_eq_branch_substitution _ _ _ _ _ _ HG HA2) HB2).
    - exact (wf_eq_lift_branch _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB). }
  destruct (wf_eq_result_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB HU2 HV2 HP2) as (_ & ER).
  destruct (wf_eq_result_under_sub _ _ _ _ _ _ _ _ _ _ _ _ _ HD HF HA HU HV HP HB) as (_ & ER').
  pose proof (wf_type_sub _ _ _ _ _ HF (wf_eq_result _ _ _ _ _ _ _ _ _ _ _ HD HA HU HV HB HP)) as HRes.
  eapply we_trans.
  - exact (wf_exp_eq_eqrec_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1 HG HF HA HU HV HB HBR HP).
  - apply we_sym. eapply wf_exp_eq_conv; [|exact HRes|exact (we_trans _ _ _ _ _ ER (we_sym _ _ _ _ ER'))].
    unfold lifted_eqrec. eapply we_eqrec; [exact HG|exact HA2|exact HU2|exact HV2|exact EA|
      exact (exp_eq_refl _ _ _ HU2)|exact (exp_eq_refl _ _ _ HV2)|exact EB|exact EBR|exact (exp_eq_refl _ _ _ HP2)].
Qed.

(* Equality elimination in the glued model. *)

Lemma glued_identity_view G A T M a u v p i R C :
  wf_exp G (typ i) A -> wf_exp G T M ->
  type_at i a a R -> candidate_at i a C -> candidate_type C G A ->
  glued_term G T (d_eq a u v) M p ->
  (exists c n, p = d_neut c n /\ neutral_realizes G T M n) \/
  (exists N n, wf_exp G A N /\ glued_term G A a N n /\ p = d_refl n).
Proof.
  intros HA HM HT HC HCA HR.
  pose proof (sc_identity _ _ _ u v _ HC) as HI.
  pose proof (glued_term_at _ _ _ _ _ _ _ HI HR) as HV.
  destruct (stable_candidate_term_here _ _ _ _ _ _ HM HV) as (_ & _ & _ & _ & _ & Hview).
  destruct Hview as [Hn | (B & N & n & j & HB & HN & HCN & -> & EN)].
  - left. exact Hn.
  - right.
    assert (HNR : glued_term G B a N n) by (exists i,C; auto).
    pose proof (semantic_candidate_type_readable _ _ _ _ HC _ _ HCA) as HRA.
    pose proof (semantic_candidate_type_readable _ _ _ _ HC _ _
      (proj1 (semantic_candidate_term_readable _ _ _ _ HC _ _ _ _ HCN))) as HRB.
    destruct (readable_types_agree _ _ _ _ _ _ HT HRB HRA) as (k & HAK & E).
    pose proof (wf_exp_conv _ _ _ _ _ HN HAK E) as HN'.
    exists N,n. split; [exact HN'|]. split; [|reflexivity].
    exact (glued_term_respects_equations _ _ _ _ _ _ _ _ HAK E (exp_eq_refl _ _ _ HN') HNR).
Qed.

Lemma glued_reflected_lift_as G D f r A B x z i j a C R :
  new D x -> new G z -> wf_exp D (typ i) A ->
  realizing_substitution glued_term G D f r -> eval_exp A r a ->
  wf_exp G (typ i) B -> wf_exp_eq G (typ i) B (explicit A f) ->
  candidate_at i a C -> candidate_type C G (explicit A f) -> type_at j a a R ->
  realizing_substitution glued_term ((z,B)::G) ((x,A)::D) (rename_lift f x z)
    ((x,reflect_at a (root_scope G))::r).
Proof.
  intros Hx Hz HA HR Ea HB EB HC HCA HT.
  pose proof (proj1 HR) as HF.
  pose proof (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC HCA HB (we_sym _ _ _ _ EB)) as HCB.
  pose proof (wc_cons _ _ _ _ Hz (wf_exp_ctx _ _ _ HB) HB) as HGz.
  pose proof (wt_var _ _ _ HGz (lookup_here _ _ _)) as Hvar.
  pose proof (ws_weaken _ _ _ HGz) as Hwk.
  destruct (context_weakening_head_eq _ _ _ _ Hz HB) as (Hw & EQ).
  pose proof (wf_type_sub _ _ _ _ _ Hwk HB) as HU.
  pose proof (wf_type_eq_sub _ _ _ _ _ _ _ (context_weakening_sub _ _ _ Hw) EQ
    (exp_eq_refl _ _ _ HB)) as HE.
  assert (HCb : glued_type ((z,B)::G) (explicit B weaken) a).
  { exists i,C. split; [exact HC|].
    exact (semantic_candidate_type_convert _ _ _ _ _ _ _ _ HC
      (semantic_candidate_type_weaken _ _ _ _ _ _ _ _ HC HCB Hw) HU HE). }
  pose proof (neutral_var_related (length (root_scope G))) as Hn.
  pose proof (all_glued_types_reflect _ _ _ _ _ HCb (ex_intro _ j (ex_intro _ R HT)) Hvar
    (neutral_realizes_head _ _ _ _ Hz HB) Hn) as HRvar.
  destruct (wf_rename_lift_components _ _ _ _ _ _ _ Hz HF HA HB EB) as (HFW & HV).
  assert (EC : wf_exp_eq ((z,B)::G) (typ i) (explicit B weaken) (explicit A (compose f weaken))).
  { eapply we_trans; [exact (wf_type_eq_sub _ _ _ _ _ _ _ Hwk (sub_eq_refl _ _ _ Hwk) EB)|].
    apply we_sym. exact (wf_type_comp _ _ _ _ _ _ _ Hwk HF HA). }
  pose proof (glued_term_respects_equations _ _ _ _ _ _ _ _ (wf_type_sub _ _ _ _ _ HFW HA)
    EC (exp_eq_refl _ _ _ HV) HRvar) as HVr.
  pose proof (realizing_substitution_weaken_head _ _ _ _ _ _ _ _ glued_term_respects_equations
    glued_term_respects_weakening HR Hz HB) as HW.
  exact (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
    HW Hx HA HV Ea HT (proj2 (proj2 (type_at_readback _ _ _ _ HT)) _ _ Hn) HVr).
Qed.

Lemma glued_eq_prefix_types D A x y i :
  new D x -> new ((x,A)::D) y -> wf_exp D (typ i) A ->
  realizing_term glued_term D (typ i) A ->
  realizing_term glued_term ((x,A)::D) (typ i) (explicit A weaken) /\
  realizing_term glued_term ((y,explicit A weaken)::(x,A)::D) (typ i)
    (eq_ty (explicit A (compose weaken weaken)) (var x) (var y)).
Proof.
  intros Hx Hy HA HRA.
  pose proof (wc_cons _ _ _ _ Hx (wf_exp_ctx _ _ _ HA) HA) as HD1.
  pose proof (ws_weaken _ _ _ HD1) as HW1.
  pose proof (wf_type_sub _ _ _ _ _ HW1 HA) as HAw.
  pose proof (wc_cons _ _ _ _ Hy HD1 HAw) as HD2.
  pose proof (ws_weaken _ _ _ HD2) as HW2.
  pose proof (realizing_substitution_map_weaken _ D A x glued_term_respects_equations) as HM1.
  pose proof (realizing_substitution_map_weaken _ ((x,A)::D) (explicit A weaken) y glued_term_respects_equations) as HM2.
  pose proof (glued_realizing_type_substitution _ _ _ _ _ HW1 HA HM1 HRA) as HR1.
  split; [exact HR1|].
  pose proof (realizing_substitution_map_compose _ _ _ _ _ _ glued_term_respects_equations HW2 HW1 HM2 HM1) as HC.
  pose proof (glued_realizing_type_substitution _ _ _ _ _ (ws_comp _ _ _ _ _ HW2 HW1) HA HC HRA) as HR2.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HT & HVx & HVy).
  pose proof (wf_type_comp _ _ _ _ _ _ _ HW2 HW1 HA) as E.
  assert (Hne : x <> y).
  { intro K. subst y. apply Hy. unfold names. simpl. auto. }
  pose proof (realizing_term_variable glued_term _ _ _ (lookup_there _ _ _ (explicit A weaken) _ Hne (lookup_here x A D))) as Hrx.
  pose proof (realizing_term_variable glued_term _ _ _ (lookup_here y (explicit A weaken) ((x,A)::D))) as Hry.
  eapply glued_realizing_identity_type; [exact HT|exact HVx|exact HVy|exact HR2| |].
  - exact (glued_realizing_conversion _ _ _ _ _
      (wt_var _ _ _ HD2 (lookup_there _ _ _ _ _ Hne (lookup_here _ _ _))) HT (we_sym _ _ _ _ E) Hrx).
  - exact (glued_realizing_conversion _ _ _ _ _
      (wt_var _ _ _ HD2 (lookup_here _ _ _)) HT (we_sym _ _ _ _ E) Hry).
Qed.

Lemma eq_eliminator_root_readback G D f r A x y q B BR U V P i j a u v c n :
  new_triple D A x y q -> wf_exp D (typ i) A -> wf_exp D A U -> wf_exp D A V ->
  wf_exp (eq_ctx D A x y q) (typ j) B -> wf_exp ((x,A)::D) (eq_branch_type A B x y q) BR ->
  wf_exp D (eq_ty A U V) P ->
  realizing_term glued_term D (typ i) A ->
  realizing_term glued_term D A U -> realizing_term glued_term D A V ->
  realizing_term glued_term (eq_ctx D A x y q) (typ j) B ->
  realizing_term glued_term ((x,A)::D) (eq_branch_type A B x y q) BR ->
  realizing_term glued_term D (eq_ty A U V) P ->
  realizing_substitution glued_term G D f r ->
  eval_exp A r a -> eval_exp U r u -> eval_exp V r v -> eval_exp P r (d_neut c n) ->
  exists N, read_ne (root_scope G) (d_eqrec r a x y q B x BR u v n) N /\
    wf_exp_eq G (explicit (eq_result B identity x y q U V P) f)
      (explicit (eqrec A x y q B x BR U V P) f) (ne_to_exp N).
Proof.
  intros HD HA HU HV HB HBR HP HRA HRU HRV HRB HRBR HRP HR Ea Eu Ev Ep.
  pose proof (proj1 HR) as HF.
  pose proof (proj1 (proj2 HR)) as Henv.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HA2.
  pose proof (wt_sub _ _ _ _ _ HF HU) as HU2.
  pose proof (wt_sub _ _ _ _ _ HF HV) as HV2.
  pose proof (we_eq_sub _ _ _ _ _ _ _ HF HA HU HV) as EPT.
  pose proof (wt_eq _ _ _ _ _ HA2 HU2 HV2) as HPT.
  pose proof (wf_exp_conv _ _ _ _ _ (wt_sub _ _ _ _ _ HF HP) HPT EPT) as HP2.
  destruct (fresh_eq_labels G D) as (z & k & l & HG0 & HD0).
  assert (HG : new_triple G (explicit A f) z k l) by exact HG0.
  assert (HD1 : new_triple D (explicit A identity) z k l) by exact HD0.
  pose proof (proj1 HD) as Hx. pose proof (proj1 (proj2 HD)) as Hy.
  pose proof (proj1 HG) as Hz. pose proof (proj1 (proj2 HG)) as Hk.
  assert (Hxy : x <> y) by exact (new_context_head_distinct _ _ _ _ Hy).
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA HR) as (a0 & C & Ea0 & HC & HCT & HRa).
  assert (a0 = a) by eauto using eval_exp_unique. subst a0.
  destruct (semantic_type_of_eval _ _ _ _ _ HA Henv Ea) as (R & HT).
  destruct (HRU _ _ _ HR) as (au & u0 & Eau & Eu0 & HRu).
  assert (au = a) by eauto using eval_exp_unique. subst au.
  assert (u0 = u) by eauto using eval_exp_unique. subst u0.
  destruct (HRV _ _ _ HR) as (av & v0 & Eav & Ev0 & HRv).
  assert (av = a) by eauto using eval_exp_unique. subst av.
  assert (v0 = v) by eauto using eval_exp_unique. subst v0.
  destruct (HRP _ _ _ HR) as (b & p & Eb & Epp & HRp).
  assert (b = d_eq a u v) by (eapply eval_exp_unique; [exact Eb|now apply ee_eq]).
  subst b.
  assert (p = d_neut c n) by eauto using eval_exp_unique. subst p.
  destruct (glued_identity_view _ _ _ _ _ _ _ _ _ _ _ HA2 (wt_sub _ _ _ _ _ HF HP) HT HC HCT HRp)
    as [(c' & n' & E & HRn)|(S & w & HS & HSw & E)]; [|discriminate E].
  inversion E; subst c' n'.
  pose proof (neutral_realizes_subtyp _ _ _ _ _ _ HRn HPT (wst_eq _ _ _ _ HPT EPT)) as HRn'.
  pose proof (glued_reflected_lift _ _ _ _ _ _ _ _ _ _ _ _ Hx Hz HA HR Ea HC HCT HT) as HL.
  destruct (glued_eq_prefix_types _ _ _ _ _ Hx Hy HA HRA) as (HRAw & HRQ).
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj2 (wf_sub_ctx _ _ _ (proj1 HL)))) HA) as HAw.
  pose proof (wf_type_sub _ _ _ _ _ (ws_weaken _ _ _ (proj1 (wf_sub_ctx _ _ _ (proj1 HL)))) HA2) as HA2w.
  destruct (glued_type_evaluates _ _ _ _ _ _ HAw HRAw HL) as (aw & Cw & Eaw & HCw & HTw & _).
  assert (aw = a) by (eapply eval_exp_unique; [exact Eaw|eapply ee_sub; [apply es_wk|exact Ea]]). subst aw.
  pose proof (glued_reflected_lift_as _ _ _ _ _ _ _ _ _ _ _ _ _ Hy Hk HAw HL Eaw HA2w
    (wf_eq_lift_endpoint _ _ _ _ _ _ _ Hx Hz HF HA) HCw HTw HT) as HL2.
  destruct (eq_prefix_variables _ _ _ _ _ Hx Hy HA) as (HDww & HDx & HDy).
  destruct (eq_prefix_variables _ _ _ _ _ Hz Hk HA2) as (HGww & HGx & HGy).
  pose proof (wt_eq _ _ _ _ _ HDww HDx HDy) as HQ.
  pose proof (wt_eq _ _ _ _ _ HGww HGx HGy) as HK.
  destruct (glued_type_evaluates _ _ _ _ _ _ HQ HRQ HL2) as (aQ & CQ & EQ & HCQ & HCTQ & _).
  set (s := root_scope G) in *.
  set (d := reflect_at a s) in *.
  set (e := reflect_at a (under s)).
  assert (EQ' : eval_exp (eq_ty (explicit A (compose weaken weaken)) (var x) (var y))
    ((y,e)::(x,d)::r) (d_eq a d e)) by (apply eval_eq_ctx_type; assumption).
  assert (aQ = d_eq a d e) by (eapply eval_exp_unique; [exact EQ|exact EQ']). subst aQ.
  destruct (semantic_type_of_eval _ _ _ _ _ HQ (proj1 (proj2 HL2)) EQ) as (RQ & HsemQ).
  pose proof (glued_reflected_lift_as _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (proj2 HD)) (proj2 (proj2 HG)) HQ HL2 EQ HK
    (wf_eq_lift_proof _ _ _ _ _ _ _ _ _ Hx Hy Hz Hk HF HA) HCQ HCTQ HsemQ) as HL3.
  destruct (glued_type_evaluates _ _ _ _ _ _ HB HRB HL3) as (b & CB & EB & HCB & HBT & HreadB).
  destruct (HRBR _ _ _ HL) as (cb & w & Ecb & Ew & Hrw).
  assert (Hdd : R d d).
  { apply (proj2 (proj2 (type_at_readback _ _ _ _ HT))), neutral_var_related. }
  pose proof (valid_eq_context D A x y q i a a R r r d d d d (d_refl d) (d_refl d) Hxy Henv Ea Ea HT Hdd Hdd
    (ev_refl _ _ _ _ _ _ _ Hdd Hdd Hdd Hdd Hdd)) as Hdiag.
  destruct (valid_type_evaluations _ _ _ _ _ _ (well_typed_terms_are_valid _ _ _ HB) Hdiag)
    as (cb0 & cb' & T & ECB & ECB' & HTC).
  assert (cb0 = cb) by (eapply eval_exp_unique; [exact (eval_eq_branch A B x y q r d cb0 ECB)|exact Ecb]). subst cb0.
  pose proof (wf_type_sub _ _ _ _ _ (proj1 HL3) HB) as HBTy.
  pose proof (wf_eq_lift_branch_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB HBR) as HBRT.
  pose proof (wf_type_sub _ _ _ _ _ (wf_eq_branch_substitution _ _ _ _ _ _ HG HA2) HBTy) as HBRTy.
  pose proof (value_realizes_subtyp _ _ _ _ _ _ _ (glued_term_readable _ _ _ _ _ Hrw) HBRTy
    (wst_eq _ _ _ _ HBRTy (wf_eq_lift_branch _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB))) as HreadBR.
  destruct (neutral_eqrec_quote G (explicit A f) z k l (explicit B (rename_eq_lift f x y q z k l))
      (explicit BR (rename_lift f x z)) (explicit U f) (explicit V f) (explicit P f) i j r a u v n b cb w x y q B BR
      HG HA2 HU2 HV2 HBTy HBRT HP2 EB ECB Ew HRa
      (glued_term_readable _ _ _ _ _ HRu) (glued_term_readable _ _ _ _ _ HRv) HreadB HreadBR HRn')
    as (N & RN & EN).
  destruct (wf_eq_result_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB HU2 HV2 HP2) as (_ & ER).
  destruct (wf_eq_result_under_sub _ _ _ _ _ _ _ _ _ _ _ _ _ HD HF HA HU HV HP HB) as (_ & ER').
  pose proof (wf_type_sub _ _ _ _ _ HF (wf_eq_result _ _ _ _ _ _ _ _ _ _ _ HD HA HU HV HB HP)) as HRes.
  exists N. split; [exact RN|].
  eapply we_trans.
  - exact (wf_exp_eq_eqrec_lift_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1 HG HF HA HU HV HB HBR HP).
  - exact (wf_exp_eq_conv _ _ _ _ _ _ EN HRes (we_trans _ _ _ _ _ ER (we_sym _ _ _ _ ER'))).
Qed.

Lemma glued_eqrec : glued_eqrec_rule.
Proof.
  intros D A x y q B BR U V P i j HD HA HU HV HB HBR HP HRA HRU HRV HRB HRBR HRP G f r HR.
  pose proof (proj1 HR) as HF.
  pose proof (proj1 (proj2 HR)) as Hrr.
  pose proof (proj1 HD) as Hx. pose proof (proj1 (proj2 HD)) as Hy.
  pose proof (new_context_head_distinct _ _ _ _ Hy) as Hxy.
  pose proof (wf_type_sub _ _ _ _ _ HF HA) as HA2.
  pose proof (wt_sub _ _ _ _ _ HF HU) as HU2.
  pose proof (wt_sub _ _ _ _ _ HF HV) as HV2.
  pose proof (wt_sub _ _ _ _ _ HF HP) as HP0.
  pose proof (wt_eq _ _ _ _ _ HA2 HU2 HV2) as HPty.
  pose proof (we_eq_sub _ _ _ _ _ _ _ HF HA HU HV) as EPty.
  pose proof (wf_exp_conv _ _ _ _ _ HP0 HPty EPty) as HP2.
  pose proof (wf_eq_result _ _ _ _ _ _ _ _ _ _ _ HD HA HU HV HB HP) as HResult.
  pose proof (wf_type_sub _ _ _ _ _ HF HResult) as HTR.
  pose proof (wt_eqrec _ _ _ _ _ _ _ _ _ _ _ _ Hx Hy (proj2 (proj2 HD)) HA HU HV HB HBR HP) as HM.
  destruct (glued_type_evaluates _ _ _ _ _ _ HA HRA HR) as (a & C & Ea & HC & HCT & HRa).
  destruct (semantic_type_of_eval _ _ _ _ _ HA Hrr Ea) as (R & HT).
  destruct (HRU _ _ _ HR) as (au & u & Eau & Eu & HRu).
  assert (au = a) by eauto using eval_exp_unique. subst au.
  destruct (HRV _ _ _ HR) as (av & v & Eav & Ev & HRv).
  assert (av = a) by eauto using eval_exp_unique. subst av.
  destruct (HRP _ _ _ HR) as (ap & p & Eap & Ep & HRp).
  assert (ap = d_eq a u v) by (eapply eval_exp_unique; [exact Eap|now apply ee_eq]). subst ap.
  pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ HRu)) as Hu.
  pose proof (semantic_inhabitant_relation _ _ _ _ HT (glued_term_inhabits _ _ _ _ _ HRv)) as Hv.
  pose proof (st_eq (lower_universes i) i a a u v u v R HT Hu Hv) as HPT.
  pose proof (semantic_inhabitant_relation _ _ _ _ HPT (glued_term_inhabits _ _ _ _ _ HRp)) as Hp.
  pose proof (valid_eq_context D A x y q i a a R r r u u v v p p Hxy Hrr Ea Ea HT Hu Hv Hp) as HRM.
  destruct (valid_type_evaluations _ _ _ _ _ _ (well_typed_terms_are_valid _ _ _ HB) HRM)
    as (b & b' & T & EB & EB' & HBT).
  pose proof (eval_eq_result _ _ _ _ _ _ _ _ _ _ _ _ Eu Ev Ep EB) as ER.
  destruct (glued_type_evaluates _ _ _ _ _ _ HResult
    (glued_realizing_eq_result_type _ _ _ _ _ _ _ _ _ _ _ HD HA HU HV HB HP HRB HRU HRV HRP) HR)
    as (b0 & CB & ER0 & HCB & HCTB & HreadB).
  assert (b0 = b) by eauto using eval_exp_unique. subst b0.
  destruct (semantic_type_of_eval _ _ _ _ _ HResult Hrr ER) as (TB & HRT).
  destruct (glued_identity_view _ _ _ _ _ _ _ _ _ _ _ HA2 HP0 HT HC HCT HRp)
    as [(c & n & -> & Hn)|(N & d & HN & HRd & ->)].
  - assert (Hnn : neutral_relation n n).
    { inversion Hp as [|p1 p2 Hne]; subst.
      destruct Hne as (a1 & a2 & k1 & k2 & E1 & E2 & Hk).
      now inversion E1; inversion E2; subst. }
    exists b,(d_neut b (d_eqrec r a x y q B x BR u v n)). split; [exact ER|].
    split; [eapply ee_eqrec; try eassumption; now apply eqr_neut|].
    eapply all_glued_types_reflect.
    + exists j,CB. auto.
    + exists j,TB. exact HRT.
    + exact (wt_sub _ _ _ _ _ HF HM).
    + intros E g HW.
      pose proof (context_weakening_sub _ _ _ HW) as HG.
      pose proof (realizing_substitution_weaken _ _ _ _ _ _ _ glued_term_respects_equations
        glued_term_respects_weakening HR HW) as HFG.
      destruct (eq_eliminator_root_readback E D (compose f g) r A x y q B BR U V P i j a u v c n
        HD HA HU HV HB HBR HP HRA HRU HRV HRB HRBR HRP HFG Ea Eu Ev Ep) as (W & RW & EW).
      exists W. split; [exact RW|].
      eapply wf_exp_eq_conv.
      * eapply we_trans; [apply we_sym; exact (we_comp _ _ _ _ _ _ _ HG HF HM)|exact EW].
      * exact (wf_type_sub _ _ _ _ _ HG HTR).
      * exact (wf_type_comp _ _ _ _ _ _ _ HG HF HResult).
    + exact (valid_neutral_eq_readback D A x y q B B BR BR i j i r r a a a R R u u v v n n
        Hxy Hrr Ea Ea HT HT Hu Hv Hnn (well_typed_terms_are_valid _ _ _ HB) (well_typed_terms_are_valid _ _ _ HBR)).
  - assert (Hre : R d d /\ R u d /\ R v d /\ R d u /\ R d v).
    { inversion Hp as [m m' Hdd Hud Hvd Hdu Hdv|m m' Hne]; subst.
      - auto.
      - destruct Hne as (? & ? & ? & ? & E & _). discriminate E. }
    destruct Hre as (Hdd & Hud & Hvd & Hdu & Hdv).
    pose proof (realizing_substitution_extend _ _ _ _ _ _ _ _ _ _ _ _ _ glued_term_respects_equations
      HR Hx HA HN Ea HT Hdd HRd) as HE.
    destruct (HRBR _ _ _ HE) as (c & w & EBC & Ew & HRw).
    pose proof (ev_refl R d d u v d d Hdd Hdd Hdd Hdu Hdv) as Hrefl.
    pose proof (valid_eq_context D A x y q i a a R r r d u d v (d_refl d) (d_refl d)
      Hxy Hrr Ea Ea HT Hdu Hdv Hrefl) as Hrel.
    destruct (valid_type_evaluations _ _ _ _ _ _ (well_typed_terms_are_valid _ _ _ HB) Hrel)
      as (c0 & b0 & Rc & Ec & Eb & HTC).
    assert (c0 = c) by (eapply eval_exp_unique; [exact (eval_eq_branch A B x y q r d c0 Ec)|exact EBC]). subst c0.
    assert (b0 = b) by eauto using eval_exp_unique. subst b0.
    destruct (glued_term_inhabits _ _ _ _ _ HRw) as (k0 & S & HS & Hww).
    pose proof (proj1 (type_at_same_left _ _ _ _ _ _ _ HS HTC _ _) Hww) as Hww'.
    pose proof (glued_term_related _ _ _ _ _ _ _ _ _ HTC Hww' HRw) as HRw'.
    pose proof (semantic_candidate_type_readable _ _ _ _ HCB _ _ HCTB) as HreadRes.
    destruct (glued_term_has_type _ _ _ _ _ HRw') as (j0 & CW & HCW & HCTW).
    pose proof (semantic_candidate_type_readable _ _ _ _ HCW _ _ HCTW) as HreadBranch.
    destruct (readable_types_agree _ _ _ _ _ _ HRT HreadBranch HreadRes) as (jEq & HTres & EType).
    destruct (fresh_eq_labels G D) as (z & k & l & HG0 & HD0).
    assert (HG : new_triple G (explicit A f) z k l) by exact HG0.
    assert (HD1 : new_triple D (explicit A identity) z k l) by exact HD0.
    pose proof (wf_eq_lift_telescope _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA) as HL3.
    pose proof (wf_type_sub _ _ _ _ _ HL3 HB) as HB2.
    pose proof (wf_eq_lift_branch_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB HBR) as HBR2.
    pose proof (value_realizes_subtyp _ _ _ _ _ _ _ (glued_term_readable _ _ _ _ _ HRp) HPty
      (wst_eq _ _ _ _ HPty EPty)) as HRp'.
    pose proof (eqrec_realizer_beta G (explicit A f) z k l (explicit B (rename_eq_lift f x y q z k l))
      (explicit BR (rename_lift f x z)) (explicit U f) (explicit V f) (explicit P f) N i j i R a u v d
      HG HA2 HU2 HV2 HN HB2 HBR2 HP2 HT Hud Hvd HRa (glued_term_readable _ _ _ _ _ HRu)
      (glued_term_readable _ _ _ _ _ HRv) (glued_term_readable _ _ _ _ _ HRd) HRp') as Ebeta.
    destruct (wf_eq_result_lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HG HF HA HB HU2 HV2 HP2) as (_ & ER1).
    destruct (wf_eq_result_under_sub _ _ _ _ _ _ _ _ _ _ _ _ _ HD HF HA HU HV HP HB) as (_ & ER2).
    pose proof (wf_exp_eq_inst_lift _ _ _ _ _ _ _ _ _ _ (proj1 HG) Hx HF HA HBR HN) as EInst.
    exists b,w. split; [exact ER|]. split; [eapply ee_eqrec; try eassumption; now apply eqr_refl|].
    eapply glued_term_respects_equations; [exact HTres|exact EType| |exact HRw'].
    apply we_sym. eapply we_trans.
    + exact (wf_exp_eq_eqrec_lift_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1 HG HF HA HU HV HB HBR HP).
    + eapply we_trans.
      * exact (wf_exp_eq_conv _ _ _ _ _ _ Ebeta HTR (we_trans _ _ _ _ _ ER1 (we_sym _ _ _ _ ER2))).
      * exact (wf_exp_eq_conv _ _ _ _ _ _ EInst HTres EType).
Qed.

Theorem soundness : forall {Γ M A},
  wf_exp Γ A M ->
  exists W, nbe Γ M A W /\ wf_exp_eq Γ A M (nf_to_exp W).
Proof.
  intros Γ M A HM.
  exact (soundness_from_eliminators glued_natrec glued_eqrec Γ A M HM).
Qed.
