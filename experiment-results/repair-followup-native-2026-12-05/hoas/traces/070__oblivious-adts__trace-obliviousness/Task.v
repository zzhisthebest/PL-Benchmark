From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.syntax.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

Import syntax.notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Definition trace_indistinguishable Σ e1 e2 : Prop :=
  forall n e1',
    Σ ⊨ e1 -->{n} e1' ->
    (exists e2', Σ ⊨ e2 -->{n} e2') /\
    (forall e2', Σ ⊨ e2 -->{n} e2' -> e1' ≈ e2').

From Stdlib Require Import Strings.String Strings.Ascii Lists.List Wellfounded.Inverse_Image Lia.

Local Hint Rewrite
  view_EBVar view_EFVar view_EGVar view_EUnitT view_EBool view_EProd
  view_ESum view_EPi view_EUnitV view_ELit view_EAbs view_EApp view_ELet
  view_EIte view_EPair view_EProj view_EInj view_ECase view_EFold
  view_EUnfold view_ESec view_ETape view_EMux view_EBoxedLit view_EBoxedInj
  : trace_view.

Ltac trace_discriminate :=
  repeat match goal with
  | H : ?a = ?b |- _ =>
      lazymatch type of a with
      | expr =>
          first [ progress subst a | progress subst b |
            let E := fresh "Eview" in
            pose proof (f_equal view H) as E;
            progress autorewrite with trace_view in E;
            first [ discriminate E | injection E; clear E H; intros; subst ] ]
      end
  end.

Ltac trace_invert H := inversion H; clear H; subst; trace_discriminate.

Local Hint Constructors indistinguishable otval oval wval woval : trace_core.

Local Fixpoint fresh_name n :=
  match n with 0 => EmptyString | S k => String (ascii_of_nat 97) (fresh_name k) end.

Local Lemma fresh_length n : String.length (fresh_name n) = n.
Proof. induction n; simpl; congruence. Qed.

Local Lemma trace_fresh (L : aset) (n : nat) :
  exists x : atom, x ∉ L /\ n < String.length x.
Proof.
  set (m := fold_right (fun x k => Nat.max (String.length x) k) n (elements L)).
  assert (n <= m) as Hm.
  { unfold m. induction (elements L); cbn [fold_right].
    - apply Nat.le_refl.
    - eapply Nat.le_trans; [exact IHl | apply Nat.le_max_r]. }
  exists (fresh_name (S m)).
  rewrite fresh_length. split; [|lia].
  intros H.
  apply elem_of_elements in H.
  assert (forall xs : list atom, In (fresh_name (S m)) xs ->
    String.length (fresh_name (S m)) <=
    fold_right (fun x k => Nat.max (String.length x) k) n xs) as HB.
  { induction xs as [|x xs IH]; cbn [In fold_right].
    - contradiction.
    - intros [<-|Hin].
      + apply Nat.le_max_l.
      + eapply Nat.le_trans; [exact (IH Hin) | apply Nat.le_max_r]. }
  apply list_elem_of_In in H.
  specialize (HB _ H). rewrite fresh_length in HB. change (S m <= m) in HB. lia.
Qed.

Local Lemma trace_refl e : e ≈ e.
Proof.
  induction e as [e IH] using (well_founded_induction (wf_inverse_image _ _ lt height Nat.lt_wf_0)).
  rewrite <- (pack_view e) at 1 2.
  destruct (view e) eqn:E; cbn [pack]; try solve [constructor].
  all: try solve [
    constructor; apply IH; rewrite (height_view e), E; lia ].
  all: first [ eapply IPi with (L0 := ∅) | eapply IAbs with (L0 := ∅)
    | eapply ILet with (L0 := ∅) | eapply ICase with (L0 := ∅) (L1 := ∅) ];
    try intros x _;
    apply IH; rewrite ?run_height, (height_view e), E; lia.
Qed.

Local Lemma trace_sym e e' : e ≈ e' -> e' ≈ e.
Proof.
  intros H; induction H; eauto 8 with trace_core.
Qed.

Local Lemma trace_trans e e' e'' : e ≈ e' -> e' ≈ e'' -> e ≈ e''.
Proof.
  intros H. revert e''. induction H; intros z Hz; trace_invert Hz;
    try solve [eauto 6 with trace_core].
  all: match goal with
  | L : aset, M : aset |- indistinguishable (EPi _ _ _) _ =>
      eapply IPi with (L0 := L ∪ M)
  | L : aset, M : aset |- indistinguishable (EAbs _ _ _) _ =>
      eapply IAbs with (L0 := L ∪ M)
  | L : aset, M : aset |- indistinguishable (ELet _ _) _ =>
      eapply ILet with (L0 := L ∪ M)
  | L : aset, M : aset, N : aset, P : aset |- indistinguishable (ECase _ _ _ _) _ =>
      eapply ICase with (L0 := L ∪ M ∪ N ∪ P) (L1 := L ∪ M ∪ N ∪ P)
  end; eauto; intros;
    repeat match goal with H : _ ∉ _ ∪ _ |- _ => apply not_elem_of_union in H as [? ?] end;
    eauto 8.
Qed.

Local Lemma trace_otval e e' : otval e -> e ≈ e' -> e' = e.
Proof.
  intro Hv. revert e'. induction Hv; intros y Hy; trace_invert Hy;
    f_equal; eauto.
Qed.

Local Lemma trace_ovalty_type v τ : ovalty v τ -> oval v /\ otval τ.
Proof.
  induction 1; try solve [split; constructor; tauto].
  destruct b; simpl in *; split; repeat constructor; tauto.
Qed.

Local Lemma trace_ovalty_same v v' τ :
  ovalty v τ -> ovalty v' τ -> v ≈ v'.
Proof.
  intros Hv. revert v'. induction Hv; intros z Hz; trace_invert Hz;
    eauto with trace_core.
Qed.

Local Ltac trace_scope :=
  repeat match goal with
  | H : scoped ?k ?e |- _ =>
      let E := fresh "scope" in
      pose proof (proj1 (scoped_view k e) H) as E;
      progress autorewrite with trace_view in E;
      clear H
  | |- scoped ?k ?e =>
      let E := fresh "scope" in
      pose proof (proj2 (scoped_view k e)) as E;
      progress autorewrite with trace_view in E;
      apply E; clear E
  end.

Local Lemma trace_scoped_mono e k :
  scoped k e -> forall j, k <= j -> scoped j e.
Proof.
  revert k.
  induction e as [e IH] using (well_founded_induction (wf_inverse_image _ _ lt height Nat.lt_wf_0)).
  intros k H j Hkj.
  apply (proj1 (scoped_view k e)) in H.
  apply (proj2 (scoped_view j e)).
  destruct (view e) eqn:E; try tauto; try lia.
  all: repeat match goal with C : _ /\ _ |- _ => destruct C end.
  all: repeat split; first [
    eapply IH; [rewrite (height_view e), E; lia | eassumption | lia]
    | match goal with
      | C : scoped_binder ?k ?b |- scoped_binder ?j ?b =>
          apply (proj2 (scoped_read j b EmptyString));
          eapply IH; [rewrite run_height, (height_view e), E; lia
                    | exact (proj1 (scoped_read k b EmptyString) C) | lia]
      end ].
Qed.

Local Lemma trace_lc_scoped e : lc e -> scoped 0 e.
Proof.
  induction 1; trace_scope; repeat split; try assumption.
  all: match goal with
  | H : forall x : atom, x ∉ ?L -> scoped 0 (run ?b (EFVar x)) |- scoped_binder 0 ?b =>
      destruct (trace_fresh L 0) as (z & Hz & _);
      apply (proj2 (scoped_read 0 b z));
      eapply trace_scoped_mono; [exact (H z Hz) | lia]
  end.
Qed.

Local Hint Rewrite open_template_EBVar open_template_EFVar open_template_EGVar
  open_template_EUnitT open_template_EBool open_template_EProd open_template_ESum
  open_template_EPi open_template_EUnitV open_template_ELit open_template_EAbs
  open_template_EApp open_template_ELet open_template_EIte open_template_EPair
  open_template_EProj open_template_EInj open_template_ECase open_template_EFold
  open_template_EUnfold open_template_ESec open_template_ETape
  open_template_EMux open_template_EBoxedLit open_template_EBoxedInj
  : trace_open.

Local Lemma trace_reopen_name e : lc e ->
  forall z, run (abstract_atom z e) (EFVar z) = e.
Proof.
  induction 1; intros z; autorewrite with trace_open; try reflexivity;
    try solve [rewrite String.eqb_refl; reflexivity].
  { destruct (String.eqb z x) eqn:E; [apply String.eqb_eq in E; subst|];
      reflexivity. }
  all: f_equal; try solve [auto].
  all: match goal with
  | H : forall x, x ∉ ?L -> forall z, run (abstract_atom z (run ?b (EFVar x))) (EFVar z) = _,
    Hlc : forall x, x ∉ ?L -> lc (run ?b (EFVar x)) |-
      under_atom ?z ?b (EFVar ?z) = ?b =>
        destruct (abstract_after_read b) as (n & Hb);
        destruct (trace_fresh (L ∪ {[z]}) (n + local_name_bound (EFVar z))) as (y & Hfresh & Hy);
        apply not_elem_of_union in Hfresh as [Hnot Hneq];
        apply not_elem_of_singleton in Hneq;
        assert (Hlarge : n < String.length y) by lia;
        rewrite <- (Hb y Hlarge) at 1;
        rewrite under_abstract by (try (apply trace_lc_scoped, Hlc, Hnot); try lia; congruence);
        now rewrite (H y Hnot z), Hb by lia
  end.
Qed.

Local Fixpoint short_names n : list atom :=
  match n with
  | 0 => [EmptyString]
  | S k => EmptyString ::
      flat_map (fun i => map (String (ascii_of_nat i)) (short_names k)) (seq 0 256)
  end.

Local Lemma in_short_names x n : String.length x <= n -> In x (short_names n).
Proof.
  revert x. induction n; intros [|a x] H; simpl in H; try lia;
    try (left; reflexivity).
  change (In (String a x) (EmptyString ::
    flat_map (fun i => map (String (ascii_of_nat i)) (short_names n)) (seq 0 256))).
  right. apply in_flat_map. exists (nat_of_ascii a). split.
  - apply in_seq. pose proof (nat_ascii_bounded a). lia.
  - rewrite ascii_nat_embedding. apply in_map, IHn. lia.
Qed.

Local Definition beyond n : aset := list_to_set (short_names n).

Local Lemma beyond_length x n : x ∉ beyond n -> n < String.length x.
Proof.
  intros H. destruct (Nat.lt_ge_cases n (String.length x)); [assumption|].
  exfalso. apply H. unfold beyond.
  apply elem_of_list_to_set, list_elem_of_In, in_short_names. assumption.
Qed.

Local Lemma trace_subst_lc e : lc e ->
  forall z u, lc u -> lc (run (abstract_atom z e) u).
Proof.
  induction 1; intros z u Hu; autorewrite with trace_open;
    try solve [eauto using lc].
  { destruct (String.eqb z x); eauto using lc. }
  all: lazymatch goal with
  | |- lc (EPi _ _ (under_atom _ ?b _)) =>
      destruct (abstract_after_read b) as (n & E); eapply LCPi
  | |- lc (EAbs _ _ (under_atom _ ?b _)) =>
      destruct (abstract_after_read b) as (n & E); eapply LCAbs
  | |- lc (ELet _ (under_atom _ ?b _)) =>
      destruct (abstract_after_read b) as (n & E); eapply LCLet
  | |- lc (ECase _ _ (under_atom _ ?b _) (under_atom _ ?c _)) =>
      destruct (abstract_after_read b) as (n & E);
      destruct (abstract_after_read c) as (m & F); eapply LCCase
  end; eauto.
  all: lazymatch goal with
  | |- forall x, x ∉ ?M -> lc (run (under_atom ?z ?b ?u) (EFVar x)) =>
    lazymatch goal with
    | Hlc : forall x, x ∉ ?L -> lc (run b (EFVar x)),
      Hb : forall x : string, (?n < String.length x)%nat -> abstract_atom x (run b (EFVar x)) = b |- _ =>
        let B := constr:((n + local_name_bound u)%nat) in
        let M0 := constr:(L ∪ {[z]} ∪ beyond B) in
        unify M M0;
        let y := fresh "y" in
        let Hfresh := fresh "Hfresh" in
        intros y Hfresh;
        apply not_elem_of_union in Hfresh as [Hlocal Hlong];
        apply not_elem_of_union in Hlocal as [Hnot Hneq];
        apply not_elem_of_singleton in Hneq;
        apply beyond_length in Hlong;
        rewrite <- (Hb y ltac:(lia)) at 1;
        rewrite under_abstract by (try (apply trace_lc_scoped, Hlc, Hnot); try lia; congruence);
        rewrite trace_reopen_name; eauto
    end
  end.
Qed.

Local Lemma trace_open_lc L (b : binder) u :
  (forall x, x ∉ L -> lc (run b (EFVar x))) ->
  lc u -> lc (run b u).
Proof.
  intros H Hu.
  destruct (abstract_after_read b) as (n & Hb).
  destruct (trace_fresh L n) as (x & Hx & Hlong).
  rewrite <- (Hb x Hlong) at 1. apply trace_subst_lc; auto.
Qed.

Local Lemma trace_under_open (b : binder) z u x n :
  (forall x, n < String.length x -> abstract_atom x (run b (EFVar x)) = b) ->
  n < String.length x -> local_name_bound u < String.length x ->
  z <> x -> lc u -> lc (run b (EFVar x)) ->
  run (under_atom z b u) (EFVar x) =
  run (abstract_atom z (run b (EFVar x))) u.
Proof.
  intros Hb Hn Hu Hneq Hlu Hlc.
  rewrite <- (Hb x Hn) at 1.
  rewrite under_abstract by (auto using trace_lc_scoped).
  apply trace_reopen_name. now apply trace_subst_lc.
Qed.
Local Notation sub x u e := (run (abstract_atom x e) u).

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

Ltac2 choose_name_bound () :=
  let bound := List.fold_left
    (fun n h =>
      let (id, _, ty) := h in
      let v := Control.hyp id in
      if Constr.equal ty constr:(nat) then constr:(($n + $v)%nat)
      else if Bool.or (Constr.equal ty constr:(atom)) (Constr.equal ty constr:(string))
           then constr:(($n + String.length $v)%nat)
           else n)
    constr:(0%nat) (Control.hyps ()) in
  exists $bound.

Local Lemma trace_subst_fresh e :
  lc e -> forall u, exists n, forall z, n < String.length z -> sub z u e = e.
Proof.
  induction 1; intros u.
  all: try solve [
    exists 0; intros; autorewrite with trace_open; reflexivity ].
  { exists (String.length x).
    intros z Hz; rewrite open_template_EFVar.
    destruct (String.eqb z x) eqn:E; [apply String.eqb_eq in E; subst; lia|reflexivity]. }
  all: repeat match goal with
  | H : forall u, exists n, forall z, _ -> sub z u ?e = ?e |- _ =>
      let n := fresh "n" in let F := fresh "F" in
      destruct (H u) as (n & F); clear H
  | H : forall x, x ∉ ?L -> forall u, exists n, forall z, _ -> sub z u (run ?a (EFVar x)) = _ |- _ =>
      let m := fresh "m" in let Ha := fresh "Ha" in
      destruct (abstract_after_read a) as (m & Ha);
      let y := fresh "y" in let Hy := fresh "Hy" in let Hlen := fresh "Hlen" in
      destruct (trace_fresh L (m + local_name_bound u)) as (y & Hy & Hlen);
      let n := fresh "n" in let F := fresh "F" in
      destruct (H y Hy u) as (n & F); clear H
  end.
  all: ltac2:(Control.enter choose_name_bound); intros z Hz;
    autorewrite with trace_open; f_equal.
  all: try solve [
    match goal with F : forall z, _ -> sub z ?u ?a = ?a |- sub ?z ?u ?a = ?a =>
      apply F; lia
    end ].
  all: match goal with
  | H : forall z, (?n < String.length z)%nat -> sub z ?u (run ?a (EFVar ?y)) = _,
    Ha : forall x : string, (?m < String.length x)%nat ->
      abstract_atom x (run ?a (EFVar x)) = ?a |- under_atom ?z ?a ?u = ?a =>
      rewrite <- (Ha y ltac:(lia)) at 1;
      rewrite under_abstract by (try (eapply trace_lc_scoped; eauto); try lia; intros E; subst; lia);
      rewrite H, Ha by lia; reflexivity
  end.
Qed.

Local Lemma trace_under_comm (a : binder) L p q u v :
  (forall y, y ∉ L -> lc (run a (EFVar y))) ->
  (forall y, y ∉ L ->
    sub q u (sub p v (run a (EFVar y))) =
    sub p (sub q u v) (sub q u (run a (EFVar y)))) ->
  lc u -> lc v ->
  under_atom q (under_atom p a v) u =
  under_atom p (under_atom q a u) (sub q u v).
Proof.
  intros Ha IH Hu Hv.
  set (w := sub q u v). assert (Hw : lc w) by (unfold w; auto using trace_subst_lc).
  destruct (abstract_after_read a) as [n Hread].
  destruct (abstract_after_read (under_atom p a v)) as [nv Hreadv].
  destruct (abstract_after_read (under_atom q a u)) as [nu Hreadu].
  destruct (body_fresh_eq (under_atom q (under_atom p a v) u)
    (under_atom p (under_atom q a u) w)) as [m Hext].
  destruct (trace_fresh (L ∪ {[p]} ∪ {[q]})
    (n + nv + nu + m + local_name_bound u + local_name_bound v + local_name_bound w))
    as (y & Hy & Hlen).
  apply not_elem_of_union in Hy as [Hy Hqy].
  apply not_elem_of_union in Hy as [Hy Hpy].
  apply not_elem_of_singleton in Hpy, Hqy.
  apply (Hext y ltac:(lia)).
  assert (run (under_atom p a v) (EFVar y) = sub p v (run a (EFVar y))) as El.
  { apply (trace_under_open a p v y n); try lia; auto; congruence. }
  assert (run (under_atom q a u) (EFVar y) = sub q u (run a (EFVar y))) as Er.
  { apply (trace_under_open a q u y n); try lia; auto; congruence. }
  rewrite (trace_under_open (under_atom p a v) q u y nv),
    (trace_under_open (under_atom q a u) p w y nu);
    try lia; try congruence; try assumption.
  - rewrite El, Er. apply IH, Hy.
  - rewrite Er. auto using trace_subst_lc.
  - rewrite El. auto using trace_subst_lc.
Qed.

Local Lemma trace_subst_comm e :
  lc e -> forall p q u v, p <> q -> lc u -> lc v ->
  sub p (sub q u v) u = u ->
  sub q u (sub p v e) = sub p (sub q u v) (sub q u e).
Proof.
  induction 1; intros p q u arg Hpq Hu Hv Hfree; autorewrite with trace_open;
    try reflexivity.
  { destruct (String.eqb p x) eqn:Ep, (String.eqb q x) eqn:Eq;
      rewrite ?open_template_EFVar, ?Ep, ?Eq; auto.
    apply String.eqb_eq in Ep, Eq. congruence. }
  all: f_equal; try solve [eauto using trace_under_comm].
Qed.

Local Lemma trace_subst_open (a : binder) L z u v :
  (forall x, x ∉ L -> lc (run a (EFVar x))) ->
  lc u -> lc v ->
  sub z u (run a v) = run (under_atom z a u) (sub z u v).
Proof.
  intros Ha Hu Hv.
  destruct (trace_subst_fresh _ Hu (sub z u v)) as [n Hfresh].
  destruct (abstract_after_read a) as [m Hread].
  destruct (trace_fresh (L ∪ {[z]}) (n + m + local_name_bound u)) as (x & Hx & Hlen).
  apply not_elem_of_union in Hx as [Hx Hxz].
  apply not_elem_of_singleton in Hxz.
  rewrite <- (Hread x ltac:(lia)) at 1 2.
  rewrite under_abstract by (try lia; try congruence; auto using trace_lc_scoped).
  apply trace_subst_comm; auto; apply Hfresh; lia.
Qed.

Local Lemma trace_subst_bodies (a a' : binder) z u u' L L1 L2 :
  (forall x, x ∉ L -> lc (run a (EFVar x)) -> lc (run a' (EFVar x)) ->
   lc u -> lc u' -> u ≈ u' ->
   run (abstract_atom z (run a (EFVar x))) u ≈
   run (abstract_atom z (run a' (EFVar x))) u') ->
  (forall x, x ∉ L1 -> lc (run a (EFVar x))) ->
  (forall x, x ∉ L2 -> lc (run a' (EFVar x))) ->
  lc u -> lc u' -> u ≈ u' ->
  exists M : aset, forall x, x ∉ M ->
    run (under_atom z a u) (EFVar x) ≈ run (under_atom z a' u') (EFVar x).
Proof.
  intros IH Ha Ha' Hu Hu' Huu.
  destruct (abstract_after_read a) as (n & Hread).
  destruct (abstract_after_read a') as (n' & Hread').
  exists (L ∪ L1 ∪ L2 ∪ {[z]} ∪
    beyond ((n + n' + local_name_bound u + local_name_bound u')%nat)).
  intros x Hx.
  repeat match goal with H : _ ∉ _ ∪ _ |- _ => apply not_elem_of_union in H as [? ?] end.
  match goal with H : _ ∉ beyond _ |- _ => apply beyond_length in H end.
  match goal with H : _ ∉ {[_]} |- _ => apply not_elem_of_singleton in H end.
  rewrite (trace_under_open a z u x n), (trace_under_open a' z u' x n');
    eauto; try lia; congruence.
Qed.

Local Lemma trace_subst e e' z u u' :
  e ≈ e' -> lc e -> lc e' -> lc u -> lc u' -> u ≈ u' ->
  run (abstract_atom z e) u ≈ run (abstract_atom z e') u'.
Proof.
  intros H. induction H; intros He He' Hu Hu' Huu;
    autorewrite with trace_open;
    try solve [constructor].
  all: try solve [destruct (Nat.eqb 0 k); auto using IBVar].
  all: try solve [destruct (String.eqb z x); auto using IFVar].
  all: trace_invert He; trace_invert He'.
  all: try solve [constructor; eauto with trace_core].
  all: repeat match goal with
  | IH : forall x, x ∉ ?L -> lc (run ?a (EFVar x)) -> lc (run ?a' (EFVar x)) ->
      lc ?u -> lc ?u' -> ?u ≈ ?u' -> _,
    Hlc : forall x, x ∉ ?L1 -> lc (run ?a (EFVar x)),
    Hlc' : forall x, x ∉ ?L2 -> lc (run ?a' (EFVar x)),
    Hu : lc ?u, Hu' : lc ?u', Huu : ?u ≈ ?u' |- context [under_atom ?z ?a ?u] =>
      let M := fresh "M" in let HM := fresh "HM" in
      destruct (trace_subst_bodies _ _ z u u' L L1 L2 IH Hlc Hlc' Hu Hu' Huu)
        as (M & HM); clear IH
  end.
  all: econstructor; eauto.
Qed.

Local Lemma trace_open_rel (a a' : binder) u u' L L1 L2 :
  (forall x, x ∉ L -> run a (EFVar x) ≈ run a' (EFVar x)) ->
  (forall x, x ∉ L1 -> lc (run a (EFVar x))) ->
  (forall x, x ∉ L2 -> lc (run a' (EFVar x))) ->
  lc u -> lc u' -> u ≈ u' -> run a u ≈ run a' u'.
Proof.
  intros H Ha Ha' Hu Hu' Huu.
  destruct (abstract_after_read a) as (n & Hread).
  destruct (abstract_after_read a') as (n' & Hread').
  destruct (trace_fresh (L ∪ L1 ∪ L2) (n + n')) as (x & Hx & Hlen).
  repeat match goal with H : _ ∉ _ ∪ _ |- _ => apply not_elem_of_union in H as [? ?] end.
  rewrite <- (Hread x ltac:(lia)) at 1.
  rewrite <- (Hread' x ltac:(lia)) at 1.
  auto using trace_subst.
Qed.
Local Hint Constructors lc : trace_lc.
Local Hint Resolve trace_open_lc trace_open_rel : trace_lc.

Local Lemma trace_oval_lc e : oval e -> lc e.
Proof. induction 1; eauto with trace_lc. Qed.

Local Lemma trace_otval_lc e : otval e -> lc e.
Proof. induction 1; eauto with trace_lc. Qed.

Local Lemma trace_oval_other e e' : oval e -> e ≈ e' -> lc e' -> oval e'.
Proof.
  intro H. revert e'. induction H; intros z Hz Hl; trace_invert Hz;
    try solve [eauto with trace_core];
    trace_invert Hl; eauto with trace_core.
Qed.

Local Lemma trace_wval_other e e' : wval e -> e ≈ e' -> lc e' -> wval e'.
Proof.
  intro H. revert e'. induction H; intros z Hz Hl; trace_invert Hz;
    try solve [eauto with trace_core];
    trace_invert Hl;
    try match goal with H : EBoxedLit _ ≈ _ |- _ => trace_invert H end;
    eauto with trace_core.
Qed.

Local Lemma trace_woval_other e e' : woval e -> e ≈ e' -> lc e' -> woval e'.
Proof.
  intro H. revert e'. induction H; intros z Hz Hl; trace_invert Hz;
    try solve [eauto with trace_core];
    trace_invert Hl;
    try match goal with H : EBoxedLit _ ≈ _ |- _ => trace_invert H end;
    eauto with trace_core.
Qed.

Local Lemma trace_otval_other e e' : otval e -> e ≈ e' -> otval e'.
Proof.
  intros H Hrel. now rewrite (trace_otval _ _ H Hrel).
Qed.

Local Hint Resolve trace_oval_lc trace_otval_lc trace_oval_other trace_wval_other
  trace_woval_other trace_otval_other trace_refl trace_sym : trace_core.

Scheme trace_typing_ind := Induction for typing Sort Prop
with trace_kinding_ind := Induction for kinding Sort Prop.
Combined Scheme trace_typing_mutind from trace_typing_ind, trace_kinding_ind.

Local Lemma trace_typing_lc Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> lc e) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> lc τ).
Proof.
  apply trace_typing_mutind; intros;
    try match goal with H : ovalty _ _ |- _ => apply trace_ovalty_type in H as [? _] end;
    eauto with trace_lc trace_core.
Qed.

Local Lemma trace_under_ignore (a : binder) L z u :
  (forall y, y ∉ L -> lc (run a (EFVar y)) /\
    sub z u (run a (EFVar y)) = run a (EFVar y)) ->
  under_atom z a u = a.
Proof.
  intros H.
  destruct (abstract_after_read a) as (n & Hread).
  destruct (trace_fresh (L ∪ {[z]}) (n + local_name_bound u)) as (y & Hy & Hlen).
  apply not_elem_of_union in Hy as [Hy Hneq].
  apply not_elem_of_singleton in Hneq.
  destruct (H y Hy) as (Hlc & Hsubst).
  rewrite <- (Hread y ltac:(lia)) at 1.
  rewrite under_abstract by (auto using trace_lc_scoped; try lia; congruence).
  rewrite Hsubst. apply Hread. lia.
Qed.

Local Lemma trace_typing_subst_irrelevant Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> forall z u,
    Γ !! z = @None lexpr -> sub z u e = e) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> forall z u,
    Γ !! z = @None lexpr -> sub z u τ = τ).
Proof.
  apply trace_typing_mutind; intros; autorewrite with trace_open in *; try reflexivity.
  { destruct (String.eqb z x) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst z.
    pose proof (eq_trans (eq_sym e) H0) as E. discriminate E. }
  all: f_equal; try solve [eauto].
  all: try solve [
    match goal with |- ESum ?l (sub ?z ?u ?a) (sub ?z ?u ?d) = ESum ?l ?a ?d =>
      rewrite <- (open_template_ESum z l a d u); eauto
    end ].
  all: match goal with
  | IH : forall x, x ∉ ?L -> forall z u, _ ->
        sub z u (run ?a (EFVar x)) = _ |- under_atom ?z ?a ?u = ?a =>
      apply (trace_under_ignore a (L ∪ {[z]}) z u);
      let y := fresh "y" in let Hy := fresh "Hy" in let Hneq := fresh "Hneq" in
      intros y Hy;
      apply not_elem_of_union in Hy as [Hy Hneq]; apply not_elem_of_singleton in Hneq;
      split;
      [ solve [eapply (proj1 (trace_typing_lc Σ)); eauto | eapply (proj2 (trace_typing_lc Σ)); eauto]
      | apply IH; [assumption| now rewrite lookup_insert_ne by congruence] ]
  end.
Qed.

Local Lemma trace_global_body Σ X τ a :
  gctx_typing Σ -> Σ !! X = Some (DOADT τ a) ->
  exists L : aset, forall x, x ∉ L -> lc (run a (EFVar x)).
Proof.
  intros H G.
  pose proof (H _ _ G) as Hg. inversion Hg; subst.
  eexists; intros. eapply (proj2 (trace_typing_lc Σ)); eauto.
Qed.

Local Lemma trace_typing_boxed Σ Γ b ω v l τ :
  typing Σ Γ (EBoxedInj b ω v) l τ ->
  ovalty (EBoxedInj b ω v) ω.
Proof.
  intros H.
  remember (EBoxedInj b ω v) as e eqn:E in H.
  induction H; trace_discriminate; eauto.
Qed.

Local Lemma trace_typing_mux Σ Γ e v1 v2 l τ :
  typing Σ Γ (EMux e v1 v2) l τ ->
  exists σ, typing Σ Γ v1 false σ /\ typing Σ Γ v2 false σ /\
    kinding Σ Γ σ KObliv.
Proof.
  intros H.
  remember (EMux e v1 v2) as t eqn:E in H.
  induction H; trace_discriminate; eauto 8.
Qed.

Local Lemma trace_typing_ocase Σ Γ e a d l τ :
  typing Σ Γ (ECase true e a d) l τ -> exists σ, typing Σ Γ e false σ.
Proof.
  intros H.
  remember (ECase true e a d) as t eqn:E in H.
  induction H; trace_discriminate; eauto.
Qed.

Local Definition trace_checked Σ Γ e :=
  (exists l τ, typing Σ Γ e l τ) \/ (exists κ, kinding Σ Γ e κ) \/
  (exists X, e = EGVar X).

Local Lemma trace_frame_checked Σ Γ E e :
  ectx E -> trace_checked Σ Γ (E e) -> trace_checked Σ Γ e.
Proof.
  intros HE [(l & τ & Ht) | [(κ & Hk) | (X & HX)]].
  - remember (E e) as t eqn:Et in Ht.
    induction Ht; try solve [eauto].
    all: destruct HE; trace_discriminate; unfold trace_checked; eauto 8.
  - remember (E e) as t eqn:Et in Hk.
    induction Hk; try solve [eauto].
    all: destruct HE; trace_discriminate; unfold trace_checked; eauto 8.
  - destruct HE; trace_discriminate.
Qed.

Local Lemma trace_checked_no_kind_mux Σ Γ e a d κ :
  kinding Σ Γ (EMux e a d) κ -> False.
Proof.
  intros H. remember (EMux e a d) as t eqn:Et in H.
  induction H; trace_discriminate; auto.
Qed.

Local Lemma trace_checked_no_kind_ocase Σ Γ e a d κ :
  kinding Σ Γ (ECase true e a d) κ -> False.
Proof.
  intros H. remember (ECase true e a d) as t eqn:Et in H.
  induction H; trace_discriminate; auto.
Qed.

(* Conversion can select the branch of an oblivious conditional.
   The parallel rules here compare types and have a diamond property. *)
Section CoreReduction.

Context (Σ : gctx).

Reserved Notation "e '⇝' f" (at level 40, f constr at level 0).

Inductive core_reduce : expr -> expr -> Prop :=
| CApp l τ e1 e2 e1' e2' L :
    e1 ⇝ e1' ->
    (forall x, x ∉ L -> (run e2 (EFVar x)) ⇝ (run e2' (EFVar x))) ->
    lc τ ->
    <{ (\:{l}τ => e2) e1 }> ⇝ <{ e2'^e1' }>
| CFun x T e :
    Σ !! x = Some (DFun T e) ->
    <{ gvar x }> ⇝ <{ e }>
| COADT X τ' τ e e' :
    Σ !! X = Some (DOADT τ' τ) ->
    e ⇝ e' ->
    <{ (gvar X) e }> ⇝ <{ τ^e' }>
| CLet e1 e2 e1' e2' L :
    e1 ⇝ e1' ->
    (forall x, x ∉ L -> (run e2 (EFVar x)) ⇝ (run e2' (EFVar x))) ->
    <{ let e1 in e2 }> ⇝ <{ e2'^e1' }>
| CProj b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ π@b (e1, e2) }> ⇝ <{ ite b e1' e2' }>
| CFold X X' e e' :
    e ⇝ e' ->
    <{ unfold<X> (fold<X'> e) }> ⇝ e'
| CIf b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ if b then e1 else e2 }> ⇝ <{ ite b e1' e2' }>
| CCase b τ e0 e1 e2 e0' e1' e2' L1 L2 :
    e0 ⇝ e0' ->
    (forall x, x ∉ L1 -> (run e1 (EFVar x)) ⇝ (run e1' (EFVar x))) ->
    (forall x, x ∉ L2 -> (run e2 (EFVar x)) ⇝ (run e2' (EFVar x))) ->
    lc τ ->
    <{ case inj@b<τ> e0 of e1 | e2 }> ⇝ <{ ite b (e1'^e0') (e2'^e0') }>

| CCoreMux b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ mux [b] e1 e2 }> ⇝ <{ ite b e1' e2' }>
| CSec b :
    <{ s𝔹 b }> ⇝ <{ [b] }>
| COInj b ω v :
    otval ω -> oval v ->
    <{ ~inj@b<ω> v }> ⇝ <{ [inj@b<ω> v] }>

| COIf b e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ ~if [b] then e1 else e2 }> ⇝ <{ ite b e1' e2' }>
| COCaseCore b ω1 ω2 v e1 e2 e1' e2' L1 L2 :
    oval v ->
    otval ω1 -> otval ω2 ->
    (forall x, x ∉ L1 -> (run e1 (EFVar x)) ⇝ (run e1' (EFVar x))) ->
    (forall x, x ∉ L2 -> (run e2 (EFVar x)) ⇝ (run e2' (EFVar x))) ->
    <{ ~case [inj@b<ω1 ~+ ω2> v] of e1 | e2 }> ⇝
      <{ ite b (e1'^v) (e2'^v) }>
| CTapeCore e e' : e ⇝ e' -> <{ tape e }> ⇝ e'

| CCgrPi l τ1 τ2 τ1' τ2' L :
    τ1 ⇝ τ1' ->
    (forall x, x ∉ L -> (run τ2 (EFVar x)) ⇝ (run τ2' (EFVar x))) ->
    <{ Π:{l}τ1, τ2 }> ⇝ <{ Π:{l}τ1', τ2' }>
| CCgrAbs l τ e τ' e' L :
    τ ⇝ τ' ->
    (forall x, x ∉ L -> (run e (EFVar x)) ⇝ (run e' (EFVar x))) ->
    <{ \:{l}τ => e }> ⇝ <{ \:{l}τ' => e' }>
| CCgrApp e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ e1 e2 }> ⇝ <{ e1' e2' }>
| CCgrLet e1 e2 e1' e2' L :
    e1 ⇝ e1' ->
    (forall x, x ∉ L -> (run e2 (EFVar x)) ⇝ (run e2' (EFVar x))) ->
    <{ let e1 in e2 }> ⇝ <{ let e1' in e2' }>
| CCgrSec e e' :
    e ⇝ e' ->
    <{ s𝔹 e }> ⇝ <{ s𝔹 e' }>
| CCgrIf l e0 e1 e2 e0' e1' e2' :
    e0 ⇝ e0' ->
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ if{l} e0 then e1 else e2 }> ⇝ <{ if{l} e0' then e1' else e2' }>
| CCgrProd τ1 τ2 τ1' τ2' :
    τ1 ⇝ τ1' ->
    τ2 ⇝ τ2' ->
    <{ τ1 * τ2 }> ⇝ <{ τ1' * τ2' }>
| CCgrPair e1 e2 e1' e2' :
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ (e1, e2) }> ⇝ <{ (e1', e2') }>
| CCgrProj b e e' :
    e ⇝ e' ->
    <{ π@b e }> ⇝ <{ π@b e' }>
| CCgrSum l τ1 τ2 τ1' τ2' :
    τ1 ⇝ τ1' ->
    τ2 ⇝ τ2' ->
    <{ τ1 +{l} τ2 }> ⇝ <{ τ1' +{l} τ2' }>
| CCgrInj l b τ e τ' e' :
    e ⇝ e' ->
    τ ⇝ τ' ->
    <{ inj{l}@b<τ> e }> ⇝ <{ inj{l}@b<τ'> e' }>
| CCgrCase l e0 e1 e2 e0' e1' e2' L1 L2 :
    e0 ⇝ e0' ->
    (forall x, x ∉ L1 -> (run e1 (EFVar x)) ⇝ (run e1' (EFVar x))) ->
    (forall x, x ∉ L2 -> (run e2 (EFVar x)) ⇝ (run e2' (EFVar x))) ->
    <{ case{l} e0 of e1 | e2 }> ⇝ <{ case{l} e0' of e1' | e2' }>
| CCgrFold X e e' :
    e ⇝ e' ->
    <{ fold<X> e }> ⇝ <{ fold<X> e' }>
| CCgrUnfold X e e' :
    e ⇝ e' ->
    <{ unfold<X> e }> ⇝ <{ unfold<X> e' }>
| CCgrMux e0 e1 e2 e0' e1' e2' :
    e0 ⇝ e0' ->
    e1 ⇝ e1' ->
    e2 ⇝ e2' ->
    <{ mux e0 e1 e2 }> ⇝ <{ mux e0' e1' e2' }>
| CCgrTape e e' :
    e ⇝ e' ->
    <{ tape e }> ⇝ <{ tape e' }>

| CFVar x : <{ fvar x }> ⇝ <{ fvar x }>
| CGVar x : <{ gvar x }> ⇝ <{ gvar x }>
| CUnitT : <{ 𝟙 }> ⇝ <{ 𝟙 }>
| CBool l : <{ 𝔹{l} }> ⇝ <{ 𝔹{l} }>
| CUnitV : <{ () }> ⇝ <{ () }>
| CLit b : <{ lit b }> ⇝ <{ lit b }>
| CBoxedLit b : <{ [b] }> ⇝ <{ [b] }>
| CBoxedInj b ω v : otval ω -> oval v ->
    <{ [inj@b<ω> v] }> ⇝ <{ [inj@b<ω> v] }>

where "e1 '⇝' e2" := (core_reduce e1 e2)
.

End CoreReduction.

Local Hint Constructors core_reduce : core_red.

Local Lemma trace_core_refl Σ e : lc e -> core_reduce Σ e e.
Proof. induction 1; eauto with core_red. Qed.

Local Lemma trace_core_bodies_sub Σ (a a' : binder) z u u' L L1 L2 :
  (forall x, x ∉ L -> core_reduce Σ (sub z u (run a (EFVar x)))
    (sub z u' (run a' (EFVar x)))) ->
  (forall x, x ∉ L1 -> lc (run a (EFVar x))) ->
  (forall x, x ∉ L2 -> lc (run a' (EFVar x))) ->
  lc u -> lc u' ->
  exists M : aset, forall x, x ∉ M ->
    core_reduce Σ (run (under_atom z a u) (EFVar x))
      (run (under_atom z a' u') (EFVar x)).
Proof.
  intros H Ha Ha' Hu Hu'.
  destruct (abstract_after_read a) as (n & Hread).
  destruct (abstract_after_read a') as (n' & Hread').
  exists (L ∪ L1 ∪ L2 ∪ {[z]} ∪
    beyond ((n + n' + local_name_bound u + local_name_bound u')%nat)).
  intros x Hx.
  repeat match goal with H : _ ∉ _ ∪ _ |- _ => apply not_elem_of_union in H as [? ?] end.
  match goal with H : _ ∉ beyond _ |- _ => apply beyond_length in H end.
  match goal with H : _ ∉ {[_]} |- _ => apply not_elem_of_singleton in H end.
  rewrite (trace_under_open a z u x n), (trace_under_open a' z u' x n');
    eauto; try lia; congruence.
Qed.

Local Lemma trace_core_lc Σ e f :
  gctx_typing Σ -> core_reduce Σ e f -> lc e /\ lc f.
Proof.
  intros Hg H. induction H;
    repeat match goal with H : lc _ /\ lc _ |- _ => destruct H end.
  all: repeat match goal with
  | H : forall x, x ∉ ?L -> lc (run ?a (EFVar x)) /\ lc (run ?b (EFVar x)) |- _ =>
      let H1 := fresh "Hbody" in let H2 := fresh "Hbody" in
      assert (H1 : forall x, x ∉ L -> lc (run a (EFVar x))) by firstorder;
      assert (H2 : forall x, x ∉ L -> lc (run b (EFVar x))) by firstorder;
      clear H
  end.
  all: try match goal with
  | H : ?Σ !! _ = Some (DOADT _ _) |- _ =>
      destruct (trace_global_body _ _ _ _ Hg H) as [L HL]
  | H : ?Σ !! _ = Some (DFun _ _) |- _ =>
      pose proof (Hg _ _ H) as Hdef; inversion Hdef; subst;
      match goal with H : typing ?Σ _ ?e _ _ |- _ =>
        pose proof (proj1 (trace_typing_lc Σ) _ _ _ _ H)
      end
  end.
  all: split; try (destruct b; cbn); eauto with trace_core trace_lc.
Qed.

Local Lemma trace_core_sub_otval e z u : otval e -> sub z u e = e.
Proof. induction 1; autorewrite with trace_open; congruence. Qed.

Local Lemma trace_core_sub_oval e z u : oval e -> sub z u e = e.
Proof. induction 1; autorewrite with trace_open; congruence. Qed.

Local Lemma trace_core_sub_fun Σ X T e z u :
  gctx_typing Σ -> Σ !! X = Some (DFun T e) -> sub z u e = e.
Proof.
  intros Hg H. pose proof (Hg _ _ H) as Hdef. inversion Hdef; subst.
  eapply (proj1 (trace_typing_subst_irrelevant Σ)); eauto using lookup_empty.
Qed.

Local Lemma trace_core_sub_oadt Σ X τ a z u :
  gctx_typing Σ -> Σ !! X = Some (DOADT τ a) -> under_atom z a u = a.
Proof.
  intros Hg H. pose proof (Hg _ _ H) as Hdef. inversion Hdef; subst.
  match goal with
  | Hk : forall x, x ∉ ?L -> kinding _ _ (run ?a (EFVar x)) _ |- _ =>
      apply (trace_under_ignore a (L ∪ {[z]}) z u);
      intros y Hy; apply not_elem_of_union in Hy as [Hy Hneq];
      apply not_elem_of_singleton in Hneq;
      pose proof (Hk y Hy) as Hτ; split;
      [ eapply (proj2 (trace_typing_lc Σ)); eassumption
      | eapply (proj2 (trace_typing_subst_irrelevant Σ)); [eassumption|];
        rewrite lookup_singleton_ne; congruence ]
  end.
Qed.

Local Ltac trace_core_sub_bodies z u u' Harg Hu Hu' Hg :=
  repeat match goal with
  | H : forall x, x ∉ ?L -> core_reduce ?Σ (run ?a (EFVar x)) (run ?a' (EFVar x)),
    IH : forall x, x ∉ ?L -> forall p v v', core_reduce ?Σ v v' ->
        core_reduce ?Σ (sub p v (run ?a (EFVar x))) (sub p v' (run ?a' (EFVar x))) |- _ =>
      let Hl := fresh "Hl" in let Hr := fresh "Hr" in
      assert (Hl : forall x, x ∉ L -> lc (run a (EFVar x))) by
        (intros x Hx; exact (proj1 (trace_core_lc _ _ _ Hg (H x Hx))));
      assert (Hr : forall x, x ∉ L -> lc (run a' (EFVar x))) by
        (intros x Hx; exact (proj2 (trace_core_lc _ _ _ Hg (H x Hx))));
      let M := fresh "M" in let HM := fresh "HM" in
      destruct (trace_core_bodies_sub Σ a a' z u u' L L L
        (fun x Hx => IH x Hx z u u' Harg) Hl Hr Hu Hu') as (M & HM);
      clear IH
  end.

Local Ltac trace_core_sub_open :=
  repeat match goal with
  | H : forall x, x ∉ ?L -> lc (run ?a (EFVar x)) |- context [sub ?z ?u (run ?a ?v)] =>
      rewrite (trace_subst_open a L z u v H) by eauto with trace_core
  end.

Local Lemma trace_core_sub Σ e f :
  gctx_typing Σ -> core_reduce Σ e f ->
  forall z u u', core_reduce Σ u u' -> core_reduce Σ (sub z u e) (sub z u' f).
Proof.
  intros Hg H. induction H; intros z u u' Harg;
    destruct (trace_core_lc _ _ _ Hg Harg) as [Hu Hu'];
    autorewrite with trace_open; try solve [eauto with core_red].
  all: try solve [
    match goal with |- context [if String.eqb ?z ?x then _ else _] =>
      destruct (String.eqb z x); eauto with core_red
    end ].
  all: trace_core_sub_bodies z u u' Harg Hu Hu' Hg.
  all: try solve [eauto with core_red].
  all: repeat match goal with
  | H : core_reduce _ ?e ?f |- _ =>
      lazymatch goal with _ : lc f |- _ => fail
      | _ => let Hf := fresh "Hf" in pose proof (proj2 (trace_core_lc _ _ _ Hg H)) as Hf
      end
  end.
  all: try match goal with
  | H : ?Σ !! _ = Some (DFun _ _) |- _ =>
      rewrite (trace_core_sub_fun _ _ _ _ z u' Hg H)
  | H : ?Σ !! _ = Some (DOADT _ _) |- _ =>
      destruct (trace_global_body _ _ _ _ Hg H) as [L HL];
      trace_core_sub_open;
      rewrite (trace_core_sub_oadt _ _ _ _ z u' Hg H)
  end.
  all: try destruct b; cbn in *; trace_core_sub_open.
  all: repeat match goal with
  | H : otval ?w |- context [sub ?z ?u ?w] => rewrite (trace_core_sub_otval w z u H)
  | H : oval ?v |- context [sub ?z ?u ?v] =>
      rewrite (trace_core_sub_oval v z u H)
  end.
  all: try solve [eauto using trace_subst_lc with core_red].
  all: lazymatch goal with
  | |- core_reduce _ (EProj ?tag _) _ => eapply CProj with (b := tag)
  | |- core_reduce _ (EIte false (ELit ?tag) _ _) _ => eapply CIf with (b := tag)
  | |- core_reduce _ (ECase false (EInj false ?tag _ _) _ _) _ => eapply CCase with (b := tag)
  | |- core_reduce _ (EMux (EBoxedLit ?tag) _ _) _ => eapply CCoreMux with (b := tag)
  | |- core_reduce _ (EIte true (EBoxedLit ?tag) _ _) _ => eapply COIf with (b := tag)
  | |- core_reduce _ (ECase true (EBoxedInj ?tag _ _) _ _) _ => eapply COCaseCore with (b := tag)
  end; eauto using trace_subst_lc with core_red.
Qed.

Local Lemma trace_core_open Σ (a a' : binder) u u' L :
  gctx_typing Σ ->
  (forall x, x ∉ L -> core_reduce Σ (run a (EFVar x)) (run a' (EFVar x))) ->
  core_reduce Σ u u' -> core_reduce Σ (run a u) (run a' u').
Proof.
  intros Hg H Harg.
  destruct (abstract_after_read a) as [n Ha].
  destruct (abstract_after_read a') as [m Ha'].
  destruct (trace_fresh L (n + m)) as (x & Hx & Hlen).
  rewrite <- (Ha x ltac:(lia)), <- (Ha' x ltac:(lia)) at 1.
  eauto using trace_core_sub.
Qed.

Local Lemma trace_core_join_bodies Σ (a a' : binder) L :
  gctx_typing Σ ->
  (forall x, x ∉ L -> exists e, core_reduce Σ (run a (EFVar x)) e /\
                               core_reduce Σ (run a' (EFVar x)) e) ->
  exists j : binder, forall x,
    core_reduce Σ (run a (EFVar x)) (run j (EFVar x)) /\
    core_reduce Σ (run a' (EFVar x)) (run j (EFVar x)).
Proof.
  intros Hg H.
  destruct (abstract_after_read a) as [n Ha].
  destruct (abstract_after_read a') as [m Ha'].
  destruct (trace_fresh L (n + m)) as (x & Hx & Hlen).
  destruct (H x Hx) as (j & Hl & Hr).
  exists (abstract_atom x j). intros y. split.
  - rewrite <- (Ha x ltac:(lia)) at 1.
    apply (trace_core_sub _ _ _ Hg Hl), CFVar.
  - rewrite <- (Ha' x ltac:(lia)) at 1.
    apply (trace_core_sub _ _ _ Hg Hr), CFVar.
Qed.

Local Ltac trace_core_height :=
  rewrite ?run_height;
  repeat match goal with
  | |- context [height ?e] =>
      tryif is_var e then fail else
      let H := fresh "height" in pose proof (height_view e) as H;
      progress autorewrite with trace_view in H; rewrite H; clear H
  end;
  lia.

Local Lemma trace_core_otval_unchanged Σ τ τ' :
  otval τ -> core_reduce Σ τ τ' -> τ' = τ.
Proof.
  intros H. revert τ'. induction H; intros q Hq; trace_invert Hq;
    f_equal; eauto.
Qed.

Local Lemma trace_core_oval_unchanged Σ v v' :
  oval v -> core_reduce Σ v v' -> v' = v.
Proof.
  intros H. revert v'. induction H; intros q Hq; trace_invert Hq;
    f_equal; eauto.
Qed.

Local Ltac trace_core_match_inners :=
  repeat match goal with
  | H : core_reduce _ (ELit _) _ |- _ => trace_invert H
  | H : core_reduce _ (EBoxedLit _) _ |- _ => trace_invert H
  | H : core_reduce _ (EBoxedInj _ _ _) _ |- _ => trace_invert H
  | H : core_reduce _ (EAbs _ _ _) _ |- _ => trace_invert H
  | H : core_reduce _ (EInj false _ _ _) _ |- _ => trace_invert H
  | H : core_reduce _ (EPair _ _) _ |- _ => trace_invert H
  | H : core_reduce _ (EFold _ _) _ |- _ => trace_invert H
  end.

Local Hint Extern 3 (core_reduce _ (EProj ?tag (EPair _ _)) _) =>
  eapply CProj with (b := tag) : core_red.
Local Hint Extern 3 (core_reduce _ (EIte false (ELit ?tag) _ _) _) =>
  eapply CIf with (b := tag) : core_red.
Local Hint Extern 3 (core_reduce _ (EIte true (EBoxedLit ?tag) _ _) _) =>
  eapply COIf with (b := tag) : core_red.
Local Hint Extern 3 (core_reduce _ (EMux (EBoxedLit ?tag) _ _) _) =>
  eapply CCoreMux with (b := tag) : core_red.
Local Hint Extern 3 (core_reduce _ (ECase false (EInj false ?tag _ _) _ _) _) =>
  eapply CCase with (b := tag) : core_red.
Local Hint Extern 3 (core_reduce _ (ECase true (EBoxedInj ?tag _ _) _ _) _) =>
  eapply COCaseCore with (b := tag) : core_red.
Local Hint Extern 3 (core_reduce _ (run _ _) (run _ _)) =>
  eapply trace_core_open with (L := ∅) : core_red.

Local Ltac trace_lc_children :=
  repeat match goal with
  | H : lc (EBoxedInj _ _ _) |- _ => trace_invert H
  | H : lc (EApp _ _) |- _ => trace_invert H
  | H : lc (EAbs _ _ _) |- _ => trace_invert H
  | H : lc (ELet _ _) |- _ => trace_invert H
  | H : lc (ECase _ _ _ _) |- _ => trace_invert H
  | H : lc (EIte _ _ _ _) |- _ => trace_invert H
  | H : lc (EProj _ _) |- _ => trace_invert H
  | H : lc (EPair _ _) |- _ => trace_invert H
  | H : lc (EProd _ _) |- _ => trace_invert H
  | H : lc (ESum _ _ _) |- _ => trace_invert H
  | H : lc (ESec _) |- _ => trace_invert H
  | H : lc (EFold _ _) |- _ => trace_invert H
  | H : lc (EUnfold _ _) |- _ => trace_invert H
  | H : lc (EInj _ _ _ _) |- _ => trace_invert H
  | H : lc (ETape _) |- _ => trace_invert H
  | H : lc (EMux _ _ _) |- _ => trace_invert H
  end.

Local Ltac trace_join_of S a d :=
  lazymatch constr:((a, d)) with
  | (?p, ?p) => p
  | _ => match goal with
         | H1 : core_reduce S a ?j, H2 : core_reduce S d ?j |- _ => j
         end
  end.
Local Ltac trace_body_join_of S a d :=
  lazymatch constr:((a, d)) with
  | (?p, ?p) => p
  | _ => match goal with
         | H1 : forall x, core_reduce S (run a (EFVar x)) (run ?j (EFVar x)),
           H2 : forall x, core_reduce S (run d (EFVar x)) (run ?j (EFVar x)) |- _ => j
         end
  end.
Local Ltac trace_core_congr_join S f g :=
  lazymatch constr:((f, g)) with
  | (EApp ?a ?d, EApp ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_join_of S d d' in constr:(EApp u v)
  | (EPair ?a ?d, EPair ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_join_of S d d' in constr:(EPair u v)
  | (EProd ?a ?d, EProd ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_join_of S d d' in constr:(EProd u v)
  | (ESum ?k ?a ?d, ESum ?k ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_join_of S d d' in constr:(ESum k u v)
  | (EInj ?k ?b ?a ?d, EInj ?k ?b ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_join_of S d d' in constr:(EInj k b u v)
  | (EProj ?b ?a, EProj ?b ?a') =>
      let u := trace_join_of S a a' in constr:(EProj b u)
  | (EFold ?b ?a, EFold ?b ?a') =>
      let u := trace_join_of S a a' in constr:(EFold b u)
  | (EUnfold ?b ?a, EUnfold ?b ?a') =>
      let u := trace_join_of S a a' in constr:(EUnfold b u)
  | (ESec ?a, ESec ?a') =>
      let u := trace_join_of S a a' in constr:(ESec u)
  | (ETape ?a, ETape ?a') =>
      let u := trace_join_of S a a' in constr:(ETape u)
  | (EIte ?l ?a ?d ?c, EIte ?l ?a' ?d' ?c') =>
      let u := trace_join_of S a a' in let v := trace_join_of S d d' in
      let w := trace_join_of S c c' in constr:(EIte l u v w)
  | (EMux ?a ?d ?c, EMux ?a' ?d' ?c') =>
      let u := trace_join_of S a a' in let v := trace_join_of S d d' in
      let w := trace_join_of S c c' in constr:(EMux u v w)
  | (EPi ?l ?a ?d, EPi ?l ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_body_join_of S d d' in constr:(EPi l u v)
  | (EAbs ?l ?a ?d, EAbs ?l ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_body_join_of S d d' in constr:(EAbs l u v)
  | (ELet ?a ?d, ELet ?a' ?d') =>
      let u := trace_join_of S a a' in let v := trace_body_join_of S d d' in constr:(ELet u v)
  | (ECase ?l ?a ?d ?c, ECase ?l ?a' ?d' ?c') =>
      let u := trace_join_of S a a' in let v := trace_body_join_of S d d' in
      let w := trace_body_join_of S c c' in constr:(ECase l u v w)
  end.

Local Ltac trace_finish_core :=
  solve [eauto 4 using trace_core_refl, trace_core_lc with core_red trace_core trace_lc
  | eapply CCgrAbs with (L := ∅); eauto using trace_core_refl with core_red
  | eapply CCgrPi with (L := ∅); eauto using trace_core_refl with core_red
  | eapply CCgrLet with (L := ∅); eauto using trace_core_refl with core_red
  | eapply CCgrCase with (L1 := ∅) (L2 := ∅); eauto using trace_core_refl with core_red
  | eapply CApp with (L := ∅); eauto using trace_core_refl with core_red
  | eapply CLet with (L := ∅); eauto using trace_core_refl with core_red
  | eapply trace_core_open with (L := ∅); eauto using trace_core_refl with core_red trace_core
  | eapply CCase with (L1 := ∅) (L2 := ∅); eauto using trace_core_refl with core_red
  | eapply COCaseCore with (L1 := ∅) (L2 := ∅); eauto using trace_core_refl with core_red trace_core ].

Local Lemma trace_core_diamond Σ :
  gctx_typing Σ -> forall e f g,
  core_reduce Σ e f -> core_reduce Σ e g ->
  exists r, core_reduce Σ f r /\ core_reduce Σ g r.
Proof.
  intros Hg e.
  induction e as [e IH] using (well_founded_induction
    (wf_inverse_image _ _ lt height Nat.lt_wf_0)).
  intros f g Hf Hg'.
  pose proof (proj2 (trace_core_lc _ _ _ Hg Hf)) as Hfl.
  pose proof (proj2 (trace_core_lc _ _ _ Hg Hg')) as Hgl.
  trace_invert Hf; trace_invert Hg'.
  all: trace_core_match_inners.
  all: try solve [exists f; split; apply trace_core_refl; assumption].
  all: try solve [
    lazymatch goal with |- exists r, core_reduce _ ?f r /\ core_reduce _ ?f r =>
      exists f; split; apply trace_core_refl; assumption
    end ].
  all: try solve [
    match goal with
    | H1 : ?m !! ?x = Some _, H2 : ?m !! ?x = Some _ |- _ =>
        rewrite H1 in H2; inversion H2; subst;
        eexists; split; eauto using trace_core_refl, trace_core_lc with core_red
    end ].
  all: try match goal with
  | R : core_reduce _ (EGVar _) _ |- _ => trace_invert R
  end.
  all: try solve [
    match goal with
    | H1 : ?m !! ?x = Some _, H2 : ?m !! ?x = Some _ |- _ =>
        rewrite H1 in H2; inversion H2; subst;
        eexists; split; eauto using trace_core_refl, trace_core_lc with core_red
    end ].
  all: repeat match goal with
  | H1 : ?m !! ?x = Some _, H2 : ?m !! ?x = Some _ |- _ =>
      let Q := fresh "Hlook" in
      pose proof (eq_trans (eq_sym H1) H2) as Q; clear H2;
      inversion Q; clear Q; subst
  end.
  all: repeat match goal with
  | V : otval ?a, R : core_reduce _ ?a ?a' |- _ =>
      apply (trace_core_otval_unchanged _ _ _ V) in R; subst a'
  | V : oval ?a, R : core_reduce _ ?a ?a' |- _ =>
      apply (trace_core_oval_unchanged _ _ _ V) in R; subst a'
  end.
  all: try solve [eexists; split; eauto using trace_core_refl, trace_core_lc with core_red].
  all: repeat match goal with
  | R : core_reduce ?Σ ?a ?f, S : core_reduce ?Σ ?a ?g |- _ =>
      lazymatch goal with
      | _ : exists j, core_reduce Σ f j /\ core_reduce Σ g j |- _ => fail
      | _ : exists j, core_reduce Σ g j /\ core_reduce Σ f j |- _ => fail
      | _ =>
        let J := fresh "J" in
        pose proof (IH a ltac:(trace_core_height) f g R S) as J
      end
  end.
  all: repeat match goal with
  | H1 : forall x, x ∉ ?L1 -> core_reduce ?Σ (run ?a (EFVar x)) (run ?f (EFVar x)),
    H2 : forall x, x ∉ ?L2 -> core_reduce ?Σ (run ?a (EFVar x)) (run ?g (EFVar x)) |- _ =>
      lazymatch goal with
      | _ : exists j, forall x, core_reduce Σ (run f (EFVar x)) (run j (EFVar x)) /\ _ |- _ => fail
      | _ : exists j, forall x, core_reduce Σ (run g (EFVar x)) (run j (EFVar x)) /\ _ |- _ => fail
      | _ =>
        let J := fresh "J" in
        assert (J : exists j, forall x,
          core_reduce Σ (run f (EFVar x)) (run j (EFVar x)) /\
          core_reduce Σ (run g (EFVar x)) (run j (EFVar x))) by
          (apply (trace_core_join_bodies Σ f g (L1 ∪ L2) Hg);
           intros x Hx; apply not_elem_of_union in Hx as [Hx1 Hx2];
           exact (IH (run a (EFVar x)) ltac:(trace_core_height) _ _ (H1 x Hx1) (H2 x Hx2)))
      end
  end.
  all: repeat match goal with H : exists _, _ |- _ => destruct H as [? H] end.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat match goal with
  | H : forall x, core_reduce _ (run _ (EFVar x)) _ /\ core_reduce _ _ _ |- _ =>
      let H1 := fresh "Hl" in let H2 := fresh "Hr" in
      pose proof (fun x => proj1 (H x)) as H1; pose proof (fun x => proj2 (H x)) as H2; clear H
  end.
  all: try destruct b; cbn in *.
  all: try solve [
    match goal with |- exists r, core_reduce ?S ?f r /\ core_reduce ?S ?g r =>
      let j := trace_core_congr_join S f g in exists j; split; trace_finish_core
    end ].
  all: trace_lc_children.
  all: try solve [
    match goal with
    | H : core_reduce ?S ?f ?j |- exists r, core_reduce ?S ?f r /\ _ =>
        exists j; split; trace_finish_core
    | H : core_reduce ?S ?g ?j |- exists r, _ /\ core_reduce ?S ?g r =>
        exists j; split; trace_finish_core
    end ].
  all: try solve [
    match goal with
    | |- exists r, core_reduce ?Σ (run ?a ?v) r /\ _ =>
        match goal with
        | H : forall x, core_reduce Σ (run a (EFVar x)) (run ?j (EFVar x)),
          Hv : core_reduce Σ v ?w |- _ =>
            exists (run j w); split; trace_finish_core
        | H : forall x, core_reduce Σ (run a (EFVar x)) (run ?j (EFVar x)),
          V : oval v |- _ =>
            exists (run j v); split; trace_finish_core
        end
    | |- exists r, _ /\ core_reduce ?Σ (run ?a ?v) r =>
        match goal with
        | H : forall x, core_reduce Σ (run a (EFVar x)) (run ?j (EFVar x)),
          Hv : core_reduce Σ v ?w |- _ =>
            exists (run j w); split; trace_finish_core
        | H : forall x, core_reduce Σ (run a (EFVar x)) (run ?j (EFVar x)),
          V : oval v |- _ =>
            exists (run j v); split; trace_finish_core
        end
    end ].
  all: try solve [
    match goal with
    | H : ?S !! ?X = Some (DOADT ?T ?a),
      K : core_reduce ?S ?v ?w |- exists r, core_reduce ?S (run ?a ?v) r /\ _
      => destruct (trace_global_body S X T a Hg H) as [L Hl];
         exists (run a w); split;
         try solve [eapply (trace_core_open S a a _ _ L); eauto using trace_core_refl];
         trace_finish_core
    | H : ?S !! ?X = Some (DOADT ?T ?a),
      K : core_reduce ?S ?v ?w |- exists r, _ /\ core_reduce ?S (run ?a ?v) r
      => destruct (trace_global_body S X T a Hg H) as [L Hl];
         exists (run a w); split;
         try solve [eapply (trace_core_open S a a _ _ L); eauto using trace_core_refl];
         trace_finish_core
    end ].
  all: try solve [
    match goal with |- exists r, core_reduce _ ?f r /\ core_reduce _ ?g r =>
      first [ exists f; split; trace_finish_core | exists g; split; trace_finish_core ]
    end ].
  Unshelve.
  all: try exact (∅ : aset).
Qed.

Local Definition core_eq Σ :=
  rtc (fun e f => core_reduce Σ e f \/ core_reduce Σ f e).

Local Lemma trace_core_eq_refl Σ : Reflexive (core_eq Σ).
Proof. intro e; constructor. Qed.

Local Lemma trace_core_eq_sym Σ : Symmetric (core_eq Σ).
Proof.
  intros e f H. induction H as [e|e f g Hef Hfg IH].
  - constructor.
  - eapply rtc_r; [eassumption|tauto].
Qed.

Local Lemma trace_core_eq_trans Σ : Transitive (core_eq Σ).
Proof. intros e f g. apply rtc_trans. Qed.

Local Lemma trace_core_eq_step Σ e f : core_reduce Σ e f -> core_eq Σ e f.
Proof. intros H. apply (rtc_once e f). left; exact H. Qed.

Local Hint Resolve trace_core_eq_step trace_core_eq_refl trace_core_eq_sym : core_eqs.

Local Lemma trace_core_eq_from_join Σ e f g :
  rtc (core_reduce Σ) e g -> rtc (core_reduce Σ) f g -> core_eq Σ e f.
Proof.
  assert (forall a d, rtc (core_reduce Σ) a d -> core_eq Σ a d) as Hembed.
  { intros a d H. induction H; [constructor|]. eapply rtc_l; eauto. }
  intros H1 H2. apply (trace_core_eq_trans Σ e g f (Hembed e g H1)).
  exact (trace_core_eq_sym Σ f g (Hembed f g H2)).
Qed.

Local Lemma trace_core_eq_join Σ e f :
  gctx_typing Σ -> core_eq Σ e f ->
  exists g, rtc (core_reduce Σ) e g /\ rtc (core_reduce Σ) f g.
Proof.
  intros Hg H. induction H as [e|e f g Hstep Hrtc IH].
  - exists e; split; constructor.
  - destruct IH as (r & Hfr & Hgr).
    destruct Hstep as [Hef|Hfe].
    + exists r; split; eauto using rtc_l.
    + pose proof (diamond_confluent (trace_core_diamond Σ Hg)) as Hconf.
      destruct (Hconf f e r (rtc_once _ _ Hfe) Hfr) as (s & Hes & Hrs).
      exists s; split; eauto using rtc_trans.
Qed.

Inductive trace_type_symbol :=
| SymbolUnit
| SymbolBool (secret : bool)
| SymbolProd
| SymbolSum (secret : bool)
| SymbolPi (leaks : bool)
| SymbolAdt (X : atom).

Local Definition trace_type_symbol_of (Σ : gctx) τ :=
  match view τ with
  | v_EUnitT => Some SymbolUnit
  | v_EBool l => Some (SymbolBool l)
  | v_EProd _ _ => Some SymbolProd
  | v_ESum l _ _ => Some (SymbolSum l)
  | v_EPi l _ _ => Some (SymbolPi l)
  | v_EGVar X =>
      match Σ !! X with
      | Some (DADT _) => Some (SymbolAdt X)
      | _ => None
      end
  | _ => None
  end.

Local Lemma trace_core_type_symbol Σ τ τ' tag :
  core_reduce Σ τ τ' ->
  trace_type_symbol_of Σ τ = Some tag -> trace_type_symbol_of Σ τ' = Some tag.
Proof.
  destruct 1; unfold trace_type_symbol_of; autorewrite with trace_view; intros Htag;
    try assumption; try discriminate.
  match goal with G : _ = Some (DFun _ _) |- _ => rewrite G in Htag; discriminate end.
Qed.

Local Lemma trace_type_symbol_path Σ τ τ' tag :
  rtc (core_reduce Σ) τ τ' ->
  trace_type_symbol_of Σ τ = Some tag -> trace_type_symbol_of Σ τ' = Some tag.
Proof. induction 1; eauto using trace_core_type_symbol. Qed.

Local Lemma trace_type_symbol_eq Σ τ τ' tag tag' :
  gctx_typing Σ -> core_eq Σ τ τ' ->
  trace_type_symbol_of Σ τ = Some tag ->
  trace_type_symbol_of Σ τ' = Some tag' -> tag = tag'.
Proof.
  intros Hg H Htag Htag'.
  destruct (trace_core_eq_join _ _ _ Hg H) as (σ & H1 & H2).
  pose proof (trace_type_symbol_path _ _ _ _ H1 Htag).
  pose proof (trace_type_symbol_path _ _ _ _ H2 Htag').
  congruence.
Qed.

Local Lemma trace_core_prod_path Σ a d e :
  rtc (core_reduce Σ) (EProd a d) e ->
  exists a' d', e = EProd a' d' /\ rtc (core_reduce Σ) a a' /\ rtc (core_reduce Σ) d d'.
Proof.
  intros H. remember (EProd a d) as t eqn:E in H.
  revert a d E. induction H; intros a d E; subst.
  - exists a,d. repeat split; constructor.
  - trace_invert H. edestruct IHrtc as (p & q & -> & Hp & Hq); [reflexivity|].
    exists p,q. repeat split; eauto using rtc_l.
Qed.

Local Lemma trace_core_sum_path Σ l a d e :
  rtc (core_reduce Σ) (ESum l a d) e ->
  exists a' d', e = ESum l a' d' /\ rtc (core_reduce Σ) a a' /\ rtc (core_reduce Σ) d d'.
Proof.
  intros H. remember (ESum l a d) as t eqn:E in H.
  revert a d E. induction H; intros a d E; subst.
  - exists a,d. repeat split; constructor.
  - trace_invert H. edestruct IHrtc as (p & q & -> & Hp & Hq); [reflexivity|].
    exists p,q. repeat split; eauto using rtc_l.
Qed.

Local Lemma trace_core_pi_path Σ l a (d : binder) e :
  rtc (core_reduce Σ) (EPi l a d) e ->
  exists (a' : expr) (d' : binder) (L : aset),
    e = EPi l a' d' /\ rtc (core_reduce Σ) a a' /\
    (forall x, x ∉ L -> rtc (core_reduce Σ) (run d (EFVar x)) (run d' (EFVar x))).
Proof.
  intros H. remember (EPi l a d) as t eqn:E in H.
  revert a d E. induction H; intros a d E; subst.
  - exists a,d,∅. repeat split; constructor.
  - trace_invert H. edestruct IHrtc as (p & q & M & -> & Hp & Hq); [reflexivity|].
    match goal with
    | Hbody : forall x, x ∉ ?L -> core_reduce Σ (run ?body (EFVar x)) _ |- _ =>
      exists p; exists q; exists (L ∪ M); repeat split; eauto using rtc_l
    end.
    intros x Hx. apply not_elem_of_union in Hx as [Hx1 Hx2]. eauto using rtc_l.
Qed.

Local Lemma trace_prod_eq_inv Σ a d a' d' :
  gctx_typing Σ -> core_eq Σ (EProd a d) (EProd a' d') ->
  core_eq Σ a a' /\ core_eq Σ d d'.
Proof.
  intros Hg H. destruct (trace_core_eq_join _ _ _ Hg H) as (p & H1 & H2).
  destruct (trace_core_prod_path _ _ _ _ H1) as (u & v & -> & Ha & Hd).
  destruct (trace_core_prod_path _ _ _ _ H2) as (w & z & E & Ha' & Hd').
  trace_discriminate. split; eauto using trace_core_eq_from_join.
Qed.

Local Lemma trace_sum_eq_inv Σ l l' a d a' d' :
  gctx_typing Σ -> core_eq Σ (ESum l a d) (ESum l' a' d') ->
  l = l' /\ core_eq Σ a a' /\ core_eq Σ d d'.
Proof.
  intros Hg H. destruct (trace_core_eq_join _ _ _ Hg H) as (p & H1 & H2).
  destruct (trace_core_sum_path _ _ _ _ _ H1) as (u & v & -> & Ha & Hd).
  destruct (trace_core_sum_path _ _ _ _ _ H2) as (w & z & E & Ha' & Hd').
  trace_discriminate. repeat split; eauto using trace_core_eq_from_join.
Qed.

Local Lemma trace_pi_eq_inv Σ l l' a d a' d' :
  gctx_typing Σ -> core_eq Σ (EPi l a d) (EPi l' a' d') ->
  l = l' /\ core_eq Σ a a' /\
  exists L : aset, forall x, x ∉ L -> core_eq Σ (run d (EFVar x)) (run d' (EFVar x)).
Proof.
  intros Hg H. destruct (trace_core_eq_join _ _ _ Hg H) as (p & H1 & H2).
  destruct (trace_core_pi_path _ _ _ _ _ H1) as (u & v & L & -> & Ha & Hd).
  destruct (trace_core_pi_path _ _ _ _ _ H2) as (w & z & M & E & Ha' & Hd').
  trace_discriminate. repeat split; eauto using trace_core_eq_from_join.
  exists (L ∪ M). intros x Hx. apply not_elem_of_union in Hx as [Hx1 Hx2].
  eauto using trace_core_eq_from_join.
Qed.

Local Lemma trace_core_eq_map Σ F e f :
  (forall a d, core_reduce Σ a d -> core_reduce Σ (F a) (F d)) ->
  core_eq Σ e f -> core_eq Σ (F e) (F f).
Proof.
  intros HF H. induction H as [e|e f g [H|H] Hfg IH]; [constructor| |];
    eapply rtc_l; eauto.
Qed.

Local Lemma trace_core_eq_map2 Σ F a a' d d' :
  lc a -> lc d' ->
  (forall p p' q q', core_reduce Σ p p' -> core_reduce Σ q q' ->
     core_reduce Σ (F p q) (F p' q')) ->
  core_eq Σ a a' -> core_eq Σ d d' -> core_eq Σ (F a d) (F a' d').
Proof.
  intros Ha Hd Hred H1 H2.
  eapply (trace_core_eq_trans Σ) with (y := F a d').
  - eapply (trace_core_eq_map Σ (F a)); eauto using trace_core_refl.
  - eapply (trace_core_eq_map Σ (fun z => F z d')); eauto using trace_core_refl.
Qed.

Local Lemma trace_core_eq_map3 Σ F a a' d d' c c' :
  lc a -> lc d -> lc d' -> lc c' ->
  (forall p p' q q' r r', core_reduce Σ p p' -> core_reduce Σ q q' ->
     core_reduce Σ r r' -> core_reduce Σ (F p q r) (F p' q' r')) ->
  core_eq Σ a a' -> core_eq Σ d d' -> core_eq Σ c c' ->
  core_eq Σ (F a d c) (F a' d' c').
Proof.
  intros Ha Hd Hd' Hc Hred H1 H2 H3.
  eapply (trace_core_eq_trans Σ) with (y := F a d c').
  - eapply (trace_core_eq_map Σ (F a d)); eauto using trace_core_refl.
  - eapply (trace_core_eq_map2 Σ (fun p q => F p q c')); eauto using trace_core_refl.
Qed.

Local Lemma trace_core_eq_binder Σ F (a a' : binder) L :
  gctx_typing Σ ->
  (forall b d : binder,
     (forall x, core_reduce Σ (run b (EFVar x)) (run d (EFVar x))) ->
     core_reduce Σ (F b) (F d)) ->
  (forall x, x ∉ L -> core_eq Σ (run a (EFVar x)) (run a' (EFVar x))) ->
  core_eq Σ (F a) (F a').
Proof.
  intros Hg HF H.
  destruct (abstract_after_read a) as [n Ha].
  destruct (abstract_after_read a') as [m Ha'].
  destruct (trace_fresh L (n + m)) as (x & Hx & Hlen).
  rewrite <- (Ha x ltac:(lia)), <- (Ha' x ltac:(lia)) at 1.
  apply (trace_core_eq_map Σ (fun e => F (abstract_atom x e))).
  - intros e f Hred. apply HF. intros y.
    eapply trace_core_sub; eauto using CFVar.
  - auto.
Qed.

Local Lemma trace_core_eq_open Σ (a a' : binder) u u' L L' :
  gctx_typing Σ -> lc u ->
  (forall x, x ∉ L' -> lc (run a' (EFVar x))) ->
  (forall x, x ∉ L -> core_eq Σ (run a (EFVar x)) (run a' (EFVar x))) ->
  core_eq Σ u u' -> core_eq Σ (run a u) (run a' u').
Proof.
  intros Hg Hu Hb Hbd Harg.
  eapply (trace_core_eq_trans Σ) with (y := run a' u).
  - eapply (trace_core_eq_binder Σ (fun (b : binder) => run b u) a a' L); eauto.
    intros b d Hr. eapply (trace_core_open Σ b d u u ∅); eauto using trace_core_refl.
  - eapply (trace_core_eq_map Σ (run a')); [|assumption].
    intros v v' Hv. eapply (trace_core_open Σ a' a' v v' L'); eauto using trace_core_refl.
Qed.

Local Lemma trace_pared_lc Σ e f :
  gctx_typing Σ -> pared Σ e f -> lc e /\ lc f.
Proof.
  intros Hg H. induction H;
    repeat match goal with H : lc _ /\ lc _ |- _ => destruct H end.
  all: repeat match goal with
  | H : forall x, x ∉ ?L -> lc (run ?a (EFVar x)) /\ lc (run ?b (EFVar x)) |- _ =>
      let H1 := fresh "Hbody" in let H2 := fresh "Hbody" in
      assert (H1 : forall x, x ∉ L -> lc (run a (EFVar x))) by firstorder;
      assert (H2 : forall x, x ∉ L -> lc (run b (EFVar x))) by firstorder;
      clear H
  end.
  all: try match goal with
  | H : ?Σ !! _ = Some (DOADT _ _) |- _ =>
      destruct (trace_global_body _ _ _ _ Hg H) as [L HL]
  | H : ?Σ !! _ = Some (DFun _ _) |- _ =>
      pose proof (Hg _ _ H) as Hdef; inversion Hdef; subst;
      match goal with H : typing ?Σ _ ?e _ _ |- _ =>
        pose proof (proj1 (trace_typing_lc Σ) _ _ _ _ H)
      end
  end.
  all: repeat match goal with H : ovalty _ _ |- _ =>
    apply trace_ovalty_type in H as [? ?]
  end.
  all: split; try (destruct b; cbn); eauto with trace_core trace_lc.
  all: try solve [
    constructor; try constructor;
    match goal with
    | H : forall x, x ∉ ?L -> lc (run ?a (EFVar x)) |- lc (run ?a ?u) =>
      apply (trace_open_lc L a u H); eauto with trace_core trace_lc
    end ].
Qed.

Local Lemma trace_core_eq_lc Σ e f :
  gctx_typing Σ -> core_eq Σ e f -> lc e -> lc f.
Proof.
  intros Hg H. induction H as [e|e f g [H|H] Hs IH]; eauto using trace_core_lc.
  - intro. apply IH. exact (proj2 (trace_core_lc _ _ _ Hg H)).
  - intro. apply IH. exact (proj1 (trace_core_lc _ _ _ Hg H)).
Qed.

Local Lemma trace_ceq_app Σ a a' d d' :
  lc a -> lc d' -> core_eq Σ a a' -> core_eq Σ d d' ->
  core_eq Σ (EApp a d) (EApp a' d').
Proof.
  intros Ha Hd H1 H2. eapply (trace_core_eq_map2 Σ (EApp)); eauto using CCgrApp.
Qed.

Local Lemma trace_ceq_pair Σ a a' d d' :
  lc a -> lc d' -> core_eq Σ a a' -> core_eq Σ d d' ->
  core_eq Σ (EPair a d) (EPair a' d').
Proof.
  intros Ha Hd H1 H2. eapply (trace_core_eq_map2 Σ (EPair)); eauto using CCgrPair.
Qed.

Local Lemma trace_ceq_prod Σ a a' d d' :
  lc a -> lc d' -> core_eq Σ a a' -> core_eq Σ d d' ->
  core_eq Σ (EProd a d) (EProd a' d').
Proof.
  intros Ha Hd H1 H2. eapply (trace_core_eq_map2 Σ (EProd)); eauto using CCgrProd.
Qed.

Local Lemma trace_ceq_sum Σ l a a' d d' :
  lc a -> lc d' -> core_eq Σ a a' -> core_eq Σ d d' ->
  core_eq Σ (ESum l a d) (ESum l a' d').
Proof.
  intros Ha Hd H1 H2. eapply (trace_core_eq_map2 Σ (ESum l)); eauto using CCgrSum.
Qed.

Local Lemma trace_ceq_inj Σ l b a a' d d' :
  lc a -> lc d' -> core_eq Σ a a' -> core_eq Σ d d' ->
  core_eq Σ (EInj l b a d) (EInj l b a' d').
Proof.
  intros Ha Hd H1 H2. eapply (trace_core_eq_map2 Σ (EInj l b)); eauto using CCgrInj.
Qed.

Local Lemma trace_ceq_sec Σ a a' :
  core_eq Σ a a' -> core_eq Σ (ESec a) (ESec a').
Proof. apply (trace_core_eq_map Σ (ESec)); eauto using CCgrSec. Qed.

Local Lemma trace_ceq_proj Σ b a a' :
  core_eq Σ a a' -> core_eq Σ (EProj b a) (EProj b a').
Proof. apply (trace_core_eq_map Σ (EProj b)); eauto using CCgrProj. Qed.

Local Lemma trace_ceq_fold Σ X a a' :
  core_eq Σ a a' -> core_eq Σ (EFold X a) (EFold X a').
Proof. apply (trace_core_eq_map Σ (EFold X)); eauto using CCgrFold. Qed.

Local Lemma trace_ceq_unfold Σ X a a' :
  core_eq Σ a a' -> core_eq Σ (EUnfold X a) (EUnfold X a').
Proof. apply (trace_core_eq_map Σ (EUnfold X)); eauto using CCgrUnfold. Qed.

Local Lemma trace_ceq_tape Σ a a' :
  core_eq Σ a a' -> core_eq Σ (ETape a) (ETape a').
Proof. apply (trace_core_eq_map Σ (ETape)); eauto using CCgrTape. Qed.

Local Lemma trace_ceq_if Σ l a a' d d' c c' :
  lc a -> lc d -> lc d' -> lc c' ->
  core_eq Σ a a' -> core_eq Σ d d' -> core_eq Σ c c' ->
  core_eq Σ (EIte l a d c) (EIte l a' d' c').
Proof.
  intros Ha Hd Hd' Hc H1 H2 H3. eapply (trace_core_eq_map3 Σ (EIte l)); eauto using CCgrIf.
Qed.

Local Lemma trace_ceq_mux Σ a a' d d' c c' :
  lc a -> lc d -> lc d' -> lc c' ->
  core_eq Σ a a' -> core_eq Σ d d' -> core_eq Σ c c' ->
  core_eq Σ (EMux a d c) (EMux a' d' c').
Proof.
  intros Ha Hd Hd' Hc H1 H2 H3. eapply (trace_core_eq_map3 Σ (EMux)); eauto using CCgrMux.
Qed.

Local Lemma trace_core_eq_map_body Σ F a a' (d d' : binder) (L M : aset) :
  gctx_typing Σ -> lc a ->
  (forall y, y ∉ M -> lc (run d' (EFVar y))) ->
  (forall t t' (b b' : binder) L', core_reduce Σ t t' ->
    (forall x, x ∉ L' -> core_reduce Σ (run b (EFVar x)) (run b' (EFVar x))) ->
    core_reduce Σ (F t b) (F t' b')) ->
  core_eq Σ a a' ->
  (forall x, x ∉ L -> core_eq Σ (run d (EFVar x)) (run d' (EFVar x))) ->
  core_eq Σ (F a d) (F a' d').
Proof.
  intros Hg Ha Hd HF H1 H2.
  eapply (trace_core_eq_trans Σ) with (y := F a d').
  - eapply (trace_core_eq_binder Σ (F a) d d' L); eauto.
    intros b b' H. eapply (HF a a b b' ∅); eauto using trace_core_refl.
  - eapply (trace_core_eq_map Σ (fun t => F t d')); [|assumption].
    intros e f H. eapply (HF e f d' d' M); eauto using trace_core_refl.
Qed.

Local Lemma trace_core_eq_map_bodies Σ F a a' (d d' c c' : binder) (L1 L2 M1 M2 N : aset) :
  gctx_typing Σ -> lc a ->
  (forall y, y ∉ N -> lc (run d (EFVar y))) ->
  (forall y, y ∉ M1 -> lc (run d' (EFVar y))) ->
  (forall y, y ∉ M2 -> lc (run c' (EFVar y))) ->
  (forall t t' (b b' r r' : binder) L L', core_reduce Σ t t' ->
    (forall x, x ∉ L -> core_reduce Σ (run b (EFVar x)) (run b' (EFVar x))) ->
    (forall x, x ∉ L' -> core_reduce Σ (run r (EFVar x)) (run r' (EFVar x))) ->
    core_reduce Σ (F t b r) (F t' b' r')) ->
  core_eq Σ a a' ->
  (forall x, x ∉ L1 -> core_eq Σ (run d (EFVar x)) (run d' (EFVar x))) ->
  (forall x, x ∉ L2 -> core_eq Σ (run c (EFVar x)) (run c' (EFVar x))) ->
  core_eq Σ (F a d c) (F a' d' c').
Proof.
  intros Hg Ha Hd Hd' Hc' HF H1 H2 H3.
  eapply (trace_core_eq_trans Σ) with (y := F a d c').
  - eapply (trace_core_eq_binder Σ (F a d) c c' L2); eauto.
    intros b b' H. eapply (HF a a d d b b' N ∅); eauto using trace_core_refl.
  - eapply (trace_core_eq_map_body Σ (fun t (b : binder) => F t b c') a a' d d' L1 M1); eauto.
    intros t t' b b' L Ht Hb. eapply (HF t t' b b' c' c' L M2); eauto using trace_core_refl.
Qed.

Local Hint Resolve trace_ceq_app trace_ceq_pair trace_ceq_prod trace_ceq_sum
  trace_ceq_inj trace_ceq_sec trace_ceq_proj trace_ceq_fold trace_ceq_unfold
  trace_ceq_tape trace_ceq_if trace_ceq_mux : core_eqs.

Local Lemma trace_ceq_reducts Σ (e f x y : expr) :
  core_reduce Σ e x -> core_reduce Σ f y -> core_eq Σ x y -> core_eq Σ e f.
Proof.
  intros He Hf H.
  apply (trace_core_eq_trans Σ e x f (trace_core_eq_step _ _ _ He)).
  apply (trace_core_eq_trans Σ x y f H).
  apply trace_core_eq_sym, trace_core_eq_step, Hf.
Qed.

Local Lemma trace_core_if_lift Σ F b a d a' d' :
  lc a -> lc d -> lc a' -> lc d' ->
  (forall p q, core_reduce Σ p q -> core_reduce Σ (F p) (F q)) ->
  core_eq Σ (F (if b then a else d)) (if b then a' else d') ->
  core_eq Σ (F (EIte true (EBoxedLit b) a d)) (EIte true (EBoxedLit b) a' d').
Proof.
  intros Ha Hd Ha' Hd' HF H.
  eapply (trace_core_eq_trans Σ) with (y := F (if b then a else d)).
  - apply trace_core_eq_step, HF. eapply COIf; eauto using trace_core_refl.
  - eapply (trace_core_eq_trans Σ) with (y := if b then a' else d'); [exact H|].
    apply trace_core_eq_sym, trace_core_eq_step. eapply COIf; eauto using trace_core_refl.
Qed.

Local Ltac trace_apply_ceq_body :=
  lazymatch goal with
  | |- core_eq ?S (EPi ?l ?a ?d) (EPi ?l ?a' ?d') =>
    eapply (trace_core_eq_map_body S (EPi l));
    eauto using CCgrPi with core_eqs
  | |- core_eq ?S (EAbs ?l ?a ?d) (EAbs ?l ?a' ?d') =>
    eapply (trace_core_eq_map_body S (EAbs l));
    eauto using CCgrAbs with core_eqs
  | |- core_eq ?S (ELet ?a ?d) (ELet ?a' ?d') =>
    eapply (trace_core_eq_map_body S ELet);
    eauto using CCgrLet with core_eqs
  | |- core_eq ?S (ECase ?l ?a ?d ?c) (ECase ?l ?a' ?d' ?c') =>
    eapply (trace_core_eq_map_bodies S (ECase l));
    eauto using CCgrCase with core_eqs
  | |- core_eq ?S (run ?a ?v) (run ?a' ?v') =>
    eapply (trace_core_eq_open S);
    eauto with core_eqs
  end.

Local Ltac trace_ceq_root :=
  apply trace_core_eq_step; trace_finish_core.

Local Ltac trace_ceq_via S mid :=
  eapply (trace_core_eq_trans S) with (y := mid);
  [ trace_ceq_root |
    solve [eauto with core_eqs trace_core trace_lc | trace_apply_ceq_body] ].

Local Lemma trace_pared_core_eq Σ e f :
  gctx_typing Σ -> pared Σ e f -> core_eq Σ e f.
Proof.
  intros Hg H. induction H.
  all: repeat match goal with
  | R : pared _ ?a ?d |- _ =>
      destruct (trace_pared_lc _ _ _ Hg R) as [? ?]; clear R
  | R : forall x, x ∉ ?L -> pared _ (run ?a (EFVar x)) (run ?d (EFVar x)) |- _ =>
      let Hl := fresh "Hbod" in let Hr := fresh "Hbod" in
      assert (Hl : forall x, x ∉ L -> lc (run a (EFVar x))) by
        (intros x Hx; exact (proj1 (trace_pared_lc _ _ _ Hg (R x Hx))));
      assert (Hr : forall x, x ∉ L -> lc (run d (EFVar x))) by
        (intros x Hx; exact (proj2 (trace_pared_lc _ _ _ Hg (R x Hx))));
      clear R
  end.
  all: repeat match goal with H : ovalty _ _ |- _ =>
    apply trace_ovalty_type in H as [? ?]
  end.
  all: try solve [eauto with core_eqs trace_core trace_lc].
  all: try solve [trace_apply_ceq_body].
  all: try solve [trace_ceq_root].
  all: try destruct b; cbn in *; try solve [trace_ceq_root].
  all: try solve [
    match goal with
    | |- core_eq ?S (EApp (EAbs _ _ ?a) ?v) _ =>
        trace_ceq_via S (run a v)
    | |- core_eq ?S (ELet ?v ?a) _ =>
        trace_ceq_via S (run a v)
    | H : ?S !! ?X = Some (DOADT ?A ?a) |- core_eq ?S (EApp (EGVar ?X) ?v) _ =>
        destruct (trace_global_body S X A a Hg H) as [L HL];
        trace_ceq_via S (run a v)
    | |- core_eq ?S (EProj true (EPair ?a _)) _ => trace_ceq_via S a
    | |- core_eq ?S (EProj false (EPair _ ?a)) _ => trace_ceq_via S a
    | |- core_eq ?S (EUnfold _ (EFold _ ?a)) _ => trace_ceq_via S a
    | |- core_eq ?S (EIte false (ELit true) ?a _) _ => trace_ceq_via S a
    | |- core_eq ?S (EIte false (ELit false) _ ?a) _ => trace_ceq_via S a
    | |- core_eq ?S (EIte true (EBoxedLit true) ?a _) _ => trace_ceq_via S a
    | |- core_eq ?S (EIte true (EBoxedLit false) _ ?a) _ => trace_ceq_via S a
    | |- core_eq ?S (EMux (EBoxedLit true) ?a _) _ => trace_ceq_via S a
    | |- core_eq ?S (EMux (EBoxedLit false) _ ?a) _ => trace_ceq_via S a
    | |- core_eq ?S (ECase false (EInj false true _ ?v) ?a _) _ =>
        trace_ceq_via S (run a v)
    | |- core_eq ?S (ECase false (EInj false false _ ?v) _ ?a) _ =>
        trace_ceq_via S (run a v)
    end ].
  all: try solve [
    match goal with
    | |- core_eq ?S (EApp (EIte true (EBoxedLit ?b) ?a ?d) ?u) (EIte true _ ?c ?f) =>
        eapply (trace_core_if_lift S (fun t => EApp t u) b a d c f)
    | |- core_eq ?S (ESec (EIte true (EBoxedLit ?b) ?a ?d)) (EIte true _ ?c ?f) =>
        eapply (trace_core_if_lift S ESec b a d c f)
    | |- core_eq ?S (EIte false (EIte true (EBoxedLit ?b) ?a ?d) ?u ?v) (EIte true _ ?c ?f) =>
        eapply (trace_core_if_lift S (fun t => EIte false t u v) b a d c f)
    | |- core_eq ?S (EProj ?tag (EIte true (EBoxedLit ?b) ?a ?d)) (EIte true _ ?c ?f) =>
        eapply (trace_core_if_lift S (EProj tag) b a d c f)
    | |- core_eq ?S (ECase false (EIte true (EBoxedLit ?b) ?a ?d) ?u ?v) (EIte true _ ?c ?f) =>
        eapply (trace_core_if_lift S (fun t => ECase false t u v) b a d c f)
    | |- core_eq ?S (EUnfold ?X (EIte true (EBoxedLit ?b) ?a ?d)) (EIte true _ ?c ?f) =>
        eapply (trace_core_if_lift S (EUnfold X) b a d c f)
    end;
    cbn;
    solve [eauto using trace_core_refl with core_eqs core_red trace_lc | trace_apply_ceq_body]
  ].
  all: try solve [
    match goal with
    | |- core_eq ?S (ECase true (EBoxedInj true _ ?v) ?a _) (EIte true _ ?v' _) =>
        eapply (trace_ceq_reducts S _ _ (run a v) v')
    | |- core_eq ?S (ECase true (EBoxedInj false _ ?v) _ ?a) (EIte true _ _ ?v') =>
        eapply (trace_ceq_reducts S _ _ (run a v) v')
    end; solve [trace_finish_core | trace_apply_ceq_body]
  ].
  all: try solve [
    match goal with
    | |- core_eq ?S (ETape (EIte true (EBoxedLit true) ?a _)) (EMux _ ?v _) =>
        eapply (trace_ceq_reducts S _ _ a v)
    | |- core_eq ?S (ETape (EIte true (EBoxedLit false) _ ?a)) (EMux _ _ ?v) =>
        eapply (trace_ceq_reducts S _ _ a v)
    end; try solve [trace_finish_core];
    match goal with |- core_eq ?S ?a (ETape ?d) =>
      eapply (trace_core_eq_trans S) with (y := d);
        eauto using trace_core_refl, CTapeCore with core_eqs
    end
  ].
  all: try solve [
    match goal with
    | |- core_eq ?S (ETape (EPair ?a ?d)) (EPair (ETape ?a') (ETape ?d')) =>
        eapply (trace_core_eq_trans S) with (y := EPair a d);
        [trace_ceq_root|apply trace_ceq_pair]
    end;
    try solve [eauto with trace_lc];
    match goal with |- core_eq ?S ?a (ETape ?d) =>
      eapply (trace_core_eq_trans S) with (y := d);
        eauto using trace_core_refl, CTapeCore with core_eqs
    end
  ].
  - eapply (trace_core_eq_trans Σ) with (y := run e2 e1).
    + apply trace_core_eq_step. eapply CApp with (L := L); eauto using trace_core_refl.
    + eapply (trace_core_eq_open Σ e2 e2' e1 e1' L L); eauto.
  - match goal with H : Σ !! X = Some (DOADT _ _) |- _ =>
      destruct (trace_global_body _ _ _ _ Hg H) as [L Hl]
    end.
    eapply (trace_core_eq_trans Σ) with (y := run τ e).
    + apply trace_core_eq_step. eapply COADT; eauto using trace_core_refl.
    + eapply (trace_core_eq_open Σ τ τ e e' L L); eauto using trace_core_eq_refl.
      intros; apply trace_core_eq_refl.
  - eapply (trace_core_eq_trans Σ) with (y := run e2 e1).
    + apply trace_core_eq_step. eapply CLet with (L := L); eauto using trace_core_refl.
    + eapply (trace_core_eq_open Σ e2 e2' e1 e1' L L); eauto.
  - eapply (trace_core_eq_trans Σ) with (y := run e1 e0).
    + apply trace_core_eq_step. eapply CCase with (b := true) (L1 := L1) (L2 := L2); eauto using trace_core_refl.
    + eapply (trace_core_eq_open Σ e1 e1' e0 e0' L1 L1); eauto.
  - eapply (trace_core_eq_trans Σ) with (y := run e2 e0).
    + apply trace_core_eq_step. eapply CCase with (b := false) (L1 := L1) (L2 := L2); eauto using trace_core_refl.
    + eapply (trace_core_eq_open Σ e2 e2' e0 e0' L2 L2); eauto.
  - eapply (trace_ceq_reducts Σ _ _ (run e1 v) (run e1' v)).
    + apply (COCaseCore Σ true ω1 ω2 v e1 e2 e1 e2 L1 L2);
        eauto using trace_core_refl.
    + apply (COIf Σ true (run e1' v) (run e2' v2) (run e1' v) (run e2' v2));
        apply trace_core_refl; eauto with trace_core trace_lc.
    + eapply (trace_core_eq_open Σ e1 e1' v v L1 L1); eauto with trace_core; apply trace_core_eq_refl.
  - eapply (trace_ceq_reducts Σ _ _ (run e2 v) (run e2' v)).
    + apply (COCaseCore Σ false ω1 ω2 v e1 e2 e1 e2 L1 L2);
        eauto using trace_core_refl.
    + apply (COIf Σ false (run e1' v1) (run e2' v) (run e1' v1) (run e2' v));
        apply trace_core_refl; eauto with trace_core trace_lc.
    + eapply (trace_core_eq_open Σ e2 e2' v v L2 L2); eauto with trace_core; apply trace_core_eq_refl.
  - eapply (trace_core_if_lift Σ (fun t => ECase false t e3 e4) true);
      cbn; eauto with trace_lc.
    + intros a d Hred. eapply CCgrCase with (L1 := L1) (L2 := L2); eauto using trace_core_refl.
    + eapply (trace_core_eq_map_bodies Σ (ECase false) e1 e1' e3 e3' e4 e4' L1 L2 L1 L2 L1);
        eauto using CCgrCase.
  - eapply (trace_core_if_lift Σ (fun t => ECase false t e3 e4) false);
      cbn; eauto with trace_lc.
    + intros a d Hred. eapply CCgrCase with (L1 := L1) (L2 := L2); eauto using trace_core_refl.
    + eapply (trace_core_eq_map_bodies Σ (ECase false) e2 e2' e3 e3' e4 e4' L1 L2 L1 L2 L1);
        eauto using CCgrCase.
  - eapply (trace_ceq_reducts Σ _ _ e1 (ETape e1')).
    + apply CTapeCore. eapply COIf with (b := true); eauto using trace_core_refl.
    + eapply CCoreMux with (b := true); eauto using trace_core_refl with trace_lc.
    + eapply (trace_core_eq_trans Σ) with (y := e1'); [assumption|].
      apply trace_core_eq_sym, trace_core_eq_step, CTapeCore, trace_core_refl. assumption.
  - eapply (trace_ceq_reducts Σ _ _ e2 (ETape e2')).
    + apply CTapeCore. eapply COIf with (b := false); eauto using trace_core_refl.
    + eapply CCoreMux with (b := false); eauto using trace_core_refl with trace_lc.
    + eapply (trace_core_eq_trans Σ) with (y := e2'); [assumption|].
      apply trace_core_eq_sym, trace_core_eq_step, CTapeCore, trace_core_refl. assumption.
  - eapply (trace_core_eq_trans Σ) with (y := EPair e1 e2).
    + apply trace_core_eq_step, CTapeCore, trace_core_refl. eauto with trace_lc.
    + apply trace_ceq_pair; eauto with trace_lc.
      * eapply (trace_core_eq_trans Σ) with (y := e1'); [assumption|].
        apply trace_core_eq_sym, trace_core_eq_step, CTapeCore, trace_core_refl. assumption.
      * eapply (trace_core_eq_trans Σ) with (y := e2'); [assumption|].
        apply trace_core_eq_sym, trace_core_eq_step, CTapeCore, trace_core_refl. assumption.
Qed.

Local Lemma trace_pared_equiv_sound Σ a d :
  gctx_typing Σ -> pared_equiv Σ a d -> core_eq Σ a d.
Proof.
  intros Hg H. induction H.
  - apply trace_core_eq_refl.
  - eapply (trace_core_eq_trans Σ); eauto using trace_pared_core_eq.
  - eapply (trace_core_eq_trans Σ); [eassumption|].
    apply trace_core_eq_sym. eauto using trace_pared_core_eq.
Qed.

Inductive obliv_type (Σ : gctx) : expr -> Prop :=
| OblUnit : obliv_type Σ EUnitT
| OblBool : obliv_type Σ (EBool true)
| OblProd a d : obliv_type Σ a -> obliv_type Σ d -> obliv_type Σ (EProd a d)
| OblSum a d : obliv_type Σ a -> obliv_type Σ d -> obliv_type Σ (ESum true a d)
| OblOadt X a τ body : Σ !! X = Some (DOADT τ body) -> lc a ->
    obliv_type Σ (EApp (EGVar X) a)
| OblIf e a d : lc e -> obliv_type Σ a -> obliv_type Σ d ->
    obliv_type Σ (EIte false e a d)
| OblCase e a d L1 L2 : lc e ->
    (forall x, x ∉ L1 -> obliv_type Σ (run a (EFVar x))) ->
    (forall x, x ∉ L2 -> obliv_type Σ (run d (EFVar x))) ->
    obliv_type Σ (ECase false e a d)
| OblLet e a L : lc e ->
    (forall x, x ∉ L -> obliv_type Σ (run a (EFVar x))) ->
    obliv_type Σ (ELet e a).

Local Hint Constructors obliv_type : obliv_shape.

Local Lemma trace_kinding_shape Σ Γ τ κ :
  kinding Σ Γ τ κ -> κ = KAny \/ κ = KObliv -> obliv_type Σ τ.
Proof.
  intros H. induction H; intros Hκ; try solve [destruct Hκ; discriminate].
  all: try solve [eauto with obliv_shape].
  - destruct l; [constructor | cbn in Hκ; destruct Hκ; discriminate].
  - destruct κ; cbn in Hκ; destruct Hκ; discriminate.
  - eapply OblOadt; eauto. eapply (proj1 (trace_typing_lc Σ)); eassumption.
  - eapply OblIf; eauto. eapply (proj1 (trace_typing_lc Σ)); eassumption.
  - eapply (OblCase Σ _ _ _ L1 L2); eauto. eapply (proj1 (trace_typing_lc Σ)); eassumption.
  - eapply (OblLet Σ _ _ L); eauto. eapply (proj1 (trace_typing_lc Σ)); eassumption.
  - apply IHkinding.
    destruct κ, κ'; cbv [sqsubseteq kind_le join kind_join] in *; intuition discriminate.
Qed.

Local Lemma trace_obliv_type_lc Σ τ : obliv_type Σ τ -> lc τ.
Proof. induction 1; eauto with trace_lc. Qed.

Local Lemma trace_obliv_type_otval Σ τ : otval τ -> obliv_type Σ τ.
Proof. induction 1; eauto with obliv_shape. Qed.

Local Lemma trace_obl_sub_body Σ (a : binder) L z u :
  (forall x, x ∉ L -> lc (run a (EFVar x))) ->
  (forall x, x ∉ L -> obliv_type Σ (sub z u (run a (EFVar x)))) ->
  lc u ->
  exists M : aset, forall x, x ∉ M ->
    obliv_type Σ (run (under_atom z a u) (EFVar x)).
Proof.
  intros Hlc H Hu.
  destruct (abstract_after_read a) as [n Hread].
  exists (L ∪ {[z]} ∪ beyond (n + local_name_bound u)).
  intros x Hx.
  apply not_elem_of_union in Hx as [Hx Hlen].
  apply not_elem_of_union in Hx as [Hx Hneq].
  apply beyond_length in Hlen. apply not_elem_of_singleton in Hneq.
  rewrite (trace_under_open a z u x n); eauto; try lia; congruence.
Qed.

Local Lemma trace_obl_sub Σ τ :
  obliv_type Σ τ -> forall z u, lc u -> obliv_type Σ (sub z u τ).
Proof.
  induction 1; intros z u Hu; autorewrite with trace_open;
    try solve [eauto using trace_subst_lc with obliv_shape].
  all: repeat match goal with
  | H : forall x, x ∉ ?L -> obliv_type ?Σ (run ?a (EFVar x)),
    IH : forall x, x ∉ ?L -> forall z u, lc u -> obliv_type ?Σ (sub z u (run ?a (EFVar x))) |- _ =>
      let M := fresh "M" in let HM := fresh "HM" in
      destruct (trace_obl_sub_body Σ a L z u
        (fun x Hx => trace_obliv_type_lc _ _ (H x Hx))
        (fun x Hx => IH x Hx z u Hu) Hu) as (M & HM);
      clear IH
  end.
  all: eauto using trace_subst_lc with obliv_shape.
Qed.

Local Lemma trace_obl_open Σ (a : binder) L u :
  (forall x, x ∉ L -> obliv_type Σ (run a (EFVar x))) ->
  lc u -> obliv_type Σ (run a u).
Proof.
  intros H Hu.
  destruct (abstract_after_read a) as [n Hread].
  destruct (trace_fresh L n) as (x & Hx & Hlong).
  rewrite <- (Hread x Hlong) at 1.
  apply trace_obl_sub; auto.
Qed.

Local Lemma trace_obl_step Σ τ τ' :
  gctx_typing Σ -> core_reduce Σ τ τ' -> obliv_type Σ τ -> obliv_type Σ τ'.
Proof.
  intros Hg H. induction H; intros O; trace_invert O;
    try solve [eauto using trace_core_lc with obliv_shape].
  all: try solve [
    match goal with
    | H : ?S !! ?X = Some (DOADT ?A ?body), Hr : core_reduce ?S _ ?v |-
        obliv_type ?S (run ?body ?v) =>
      let D := fresh "Hdef" in pose proof (Hg X _ H) as D;
      inversion D; subst;
      match goal with
      | Hk : forall x, x ∉ ?L -> kinding S _ (run body (EFVar x)) KObliv |- _ =>
        apply (trace_obl_open S body L v);
        [ intros y Hy; eapply trace_kinding_shape; [exact (Hk y Hy)|now right]
        | exact (proj2 (trace_core_lc _ _ _ Hg Hr)) ]
      end
    end ].
  all: try match goal with
  | R : core_reduce _ (EGVar _) _ |- _ => trace_invert R
  end.
  all: try solve [
    match goal with
    | H1 : ?S !! ?X = Some (DFun _ _), H2 : ?S !! ?X = Some (DOADT _ _) |- _ =>
      pose proof (eq_trans (eq_sym H1) H2) as E; discriminate E
    end ].
  all: repeat match goal with
  | H1 : forall x, x ∉ ?L1 -> obliv_type ?S (run ?a (EFVar x)),
    IH : forall x, x ∉ ?L2 -> obliv_type ?S (run ?a (EFVar x)) ->
      obliv_type ?S (run ?a' (EFVar x)) |- _ =>
      let HH := fresh "Hbody" in
      assert (HH : forall x, x ∉ (L1 ∪ L2) -> obliv_type S (run a' (EFVar x))) by
        (intros x Hx; apply not_elem_of_union in Hx as [Hx1 Hx2]; eauto);
      clear IH
  end.
  all: repeat match goal with H : core_reduce _ _ _ |- _ =>
    let Hl := fresh "Hlc" in pose proof (proj2 (trace_core_lc _ _ _ Hg H)) as Hl; clear H
  end.
  all: try destruct b; cbn in *; eauto using trace_obl_open with obliv_shape.
Qed.

Local Definition core_obliv Σ τ :=
  exists σ, obliv_type Σ σ /\ core_eq Σ τ σ.

Local Lemma trace_core_obliv_transport Σ τ τ' :
  core_eq Σ τ τ' -> core_obliv Σ τ' -> core_obliv Σ τ.
Proof.
  intros H (σ & Hok & Hσ). exists σ. split.
  - exact Hok.
  - exact (trace_core_eq_trans Σ τ τ' σ H Hσ).
Qed.

Local Lemma trace_obl_path Σ τ τ' :
  gctx_typing Σ -> rtc (core_reduce Σ) τ τ' -> obliv_type Σ τ -> obliv_type Σ τ'.
Proof. intros Hg H; induction H; eauto using trace_obl_step. Qed.

Local Lemma trace_core_obliv_lc Σ τ :
  gctx_typing Σ -> core_obliv Σ τ -> lc τ.
Proof.
  intros Hg (σ & Hok & H).
  exact (trace_core_eq_lc Σ σ τ Hg (trace_core_eq_sym Σ τ σ H)
    (trace_obliv_type_lc Σ σ Hok)).
Qed.

Local Lemma trace_core_obliv_symbol Σ τ tag :
  gctx_typing Σ -> core_obliv Σ τ -> trace_type_symbol_of Σ τ = Some tag ->
  tag = SymbolUnit \/ tag = SymbolBool true \/ tag = SymbolProd \/ tag = SymbolSum true.
Proof.
  intros Hg (σ & Hσ & H) Htag.
  destruct (trace_core_eq_join _ _ _ Hg H) as (p & H1 & H2).
  pose proof (trace_type_symbol_path _ _ _ _ H1 Htag) as Hsymbol.
  pose proof (trace_obl_path _ _ _ Hg H2 Hσ) as Hp.
  destruct Hp; unfold trace_type_symbol_of in Hsymbol; autorewrite with trace_view in Hsymbol;
    try discriminate; inversion Hsymbol; subst; tauto.
Qed.

Local Lemma trace_core_obliv_prod Σ a d :
  gctx_typing Σ -> core_obliv Σ (EProd a d) ->
  core_obliv Σ a /\ core_obliv Σ d.
Proof.
  intros Hg (σ & Hσ & He).
  destruct (trace_core_eq_join _ _ _ Hg He) as (p & H1 & H2).
  destruct (trace_core_prod_path _ _ _ _ H1) as (o1 & o2 & -> & H1a & H1d).
  pose proof (trace_obl_path _ _ _ Hg H2 Hσ) as Hp.
  trace_invert Hp.
  split.
  - exists o1. split; [assumption|].
    apply (trace_core_eq_from_join Σ a o1 o1 H1a); constructor.
  - exists o2. split; [assumption|].
    apply (trace_core_eq_from_join Σ d o2 o2 H1d); constructor.
Qed.

Inductive value_origin (Σ : gctx) (Γ : tctx) : expr -> expr -> Prop :=
| OriginUnit : value_origin Σ Γ EUnitV EUnitT
| OriginLit b : value_origin Σ Γ (ELit b) (EBool false)
| OriginAbs l a t d : value_origin Σ Γ (EAbs l a t) (EPi l a d)
| OriginPair a d τ1 τ2 :
    typing Σ Γ a false τ1 -> typing Σ Γ d false τ2 ->
    value_origin Σ Γ (EPair a d) (EProd τ1 τ2)
| OriginInj b a τ1 τ2 :
    value_origin Σ Γ (EInj false b (ESum false τ1 τ2) a) (ESum false τ1 τ2)
| OriginFold X a τ : Σ !! X = Some (DADT τ) ->
    value_origin Σ Γ (EFold X a) (EGVar X)
| OriginBoxedLit b : value_origin Σ Γ (EBoxedLit b) (EBool true)
| OriginBoxedInj b a τ : ovalty (EBoxedInj b τ a) τ ->
    value_origin Σ Γ (EBoxedInj b τ a) τ.

Local Hint Constructors value_origin : trace_orig.

Local Lemma trace_value_origin Σ Γ v l τ :
  (forall a d, pared_equiv Σ a d -> core_eq Σ a d) ->
  typing Σ Γ v l τ -> l = false -> wval v ->
  exists σ, value_origin Σ Γ v σ /\ core_eq Σ σ τ.
Proof.
  intros Hcast H. induction H; intros Hl Hv; subst;
    try solve [eexists; split; [eauto with trace_orig|apply trace_core_eq_refl]].
  all: try solve [trace_invert Hv].
  - destruct l1, l2; cbn in *; try discriminate;
      eexists; split; [eauto with trace_orig|apply trace_core_eq_refl].
  - discriminate Hl.
  - destruct l'; cbn in *; try contradiction.
    destruct (IHtyping eq_refl Hv) as (σ & Hσ & Heq).
    exists σ. split; [exact Hσ | exact (trace_core_eq_trans Σ σ τ' τ Heq (Hcast τ' τ H0))].
Qed.

Local Lemma trace_core_otval_path Σ τ τ' :
  otval τ -> rtc (core_reduce Σ) τ τ' -> τ' = τ.
Proof.
  intros Hval H. induction H; [reflexivity|].
  pose proof (trace_core_otval_unchanged _ _ _ Hval H) as ->. auto.
Qed.

Local Lemma trace_core_otval_eq Σ τ τ' :
  gctx_typing Σ -> otval τ -> otval τ' -> core_eq Σ τ τ' -> τ = τ'.
Proof.
  intros Hg Hv Hv' H.
  destruct (trace_core_eq_join _ _ _ Hg H) as (p & H1 & H2).
  pose proof (trace_core_otval_path _ _ _ Hv H1).
  pose proof (trace_core_otval_path _ _ _ Hv' H2).
  congruence.
Qed.

Local Lemma trace_canonical_obliv Σ Γ v τ :
  gctx_typing Σ ->
  (forall a d, pared_equiv Σ a d -> core_eq Σ a d) ->
  wval v -> typing Σ Γ v false τ -> core_obliv Σ τ ->
  exists ω, ovalty v ω /\ core_eq Σ τ ω.
Proof.
  intros Hg Hcast Hv. revert τ.
  induction Hv; intros T Ht Ho;
    destruct (trace_value_origin _ _ _ _ _ Hcast Ht eq_refl
      ltac:(eauto with trace_core)) as (σ & Hσ & Horigin_eq);
    trace_invert Hσ.
  all: try solve [
    eexists; split; [apply OTUnit | apply trace_core_eq_sym; exact Horigin_eq]
  | eexists; split; [apply OTOBool | apply trace_core_eq_sym; exact Horigin_eq]
  | eexists; split; [eassumption | apply trace_core_eq_sym; exact Horigin_eq]
  ].
  all: try solve [
    exfalso;
    let Hbad := fresh "Hbad" in
    pose proof (trace_core_obliv_symbol _ _ _ Hg
      (trace_core_obliv_transport _ _ _ Horigin_eq Ho) ltac:(unfold trace_type_symbol_of;
        autorewrite with trace_view; try match goal with
        | H : _ = Some (DADT _) |- _ => rewrite H
        end; reflexivity)) as Hbad;
    intuition discriminate ].
  all: try solve [
    destruct (trace_core_obliv_prod _ _ _ Hg (trace_core_obliv_transport _ _ _ Horigin_eq Ho)) as [Ho1 Ho2];
    edestruct IHHv1 as (ω1 & Hw1 & He1); [eassumption|eassumption|];
    edestruct IHHv2 as (ω2 & Hw2 & He2); [eassumption|eassumption|];
    exists (EProd ω1 ω2); split; [now constructor|];
    apply trace_core_eq_sym in Horigin_eq;
    eapply trace_core_eq_trans; [exact Horigin_eq|];
    eapply trace_ceq_prod;
    [eapply trace_core_obliv_lc; eassumption
    | exact (trace_otval_lc _ (proj2 (trace_ovalty_type _ _ Hw2)))
    | exact He1 | exact He2]
  ].
  all: eauto using trace_core_eq_sym.
Qed.

Local Lemma trace_mux_compatible Σ Γ τ v v' :
  gctx_typing Σ -> kinding Σ Γ τ KObliv ->
  typing Σ Γ v false τ -> typing Σ Γ v' false τ ->
  wval v -> wval v' -> v ≈ v'.
Proof.
  intros Hg Hk H1 H2 Hv Hv'.
  assert (Hcast : forall a d, pared_equiv Σ a d -> core_eq Σ a d)
    by eauto using trace_pared_equiv_sound.
  assert (Ho : core_obliv Σ τ).
  { exists τ. split; [eauto using trace_kinding_shape | apply trace_core_eq_refl]. }
  destruct (trace_canonical_obliv _ _ _ _ Hg Hcast Hv H1 Ho) as (ω & Hw & Heq).
  destruct (trace_canonical_obliv _ _ _ _ Hg Hcast Hv' H2 Ho) as (ω' & Hw' & Heq').
  assert (Hω : otval ω) by exact (proj2 (trace_ovalty_type _ _ Hw)).
  assert (Hω' : otval ω') by exact (proj2 (trace_ovalty_type _ _ Hw')).
  assert (ω = ω') as <-.
  { eapply trace_core_otval_eq; eauto.
    eapply trace_core_eq_trans; [apply trace_core_eq_sym, Heq|exact Heq']. }
  eauto using trace_ovalty_same.
Qed.

Inductive trace_focus : expr -> expr -> Prop :=
| TraceFocusHere e : trace_focus e e
| TraceFocusFrame E e f : ectx E -> trace_focus e f -> trace_focus (E e) f.

(* The two conditions needed when matching steps at secret branches. *)
Local Definition trace_ready e :=
  (forall b v1 v2, trace_focus e (EMux (EBoxedLit b) v1 v2) ->
    wval v1 -> wval v2 -> v1 ≈ v2) /\
  (forall b ω1 ω2 v a a', trace_focus e
    (ECase true (EBoxedInj b (ESum true ω1 ω2) v) a a') ->
    ovalty v (if b then ω1 else ω2)).

Local Lemma trace_focus_checked Σ Γ e f :
  trace_focus e f -> trace_checked Σ Γ e -> trace_checked Σ Γ f.
Proof. induction 1; eauto using trace_frame_checked. Qed.

Local Lemma trace_ready_checked Σ Γ e :
  (forall τ v1 v2, kinding Σ Γ τ KObliv ->
    typing Σ Γ v1 false τ -> typing Σ Γ v2 false τ ->
    wval v1 -> wval v2 -> v1 ≈ v2) ->
  trace_checked Σ Γ e -> trace_ready e.
Proof.
  intros Hcompat Hchk. split.
  - intros b v1 v2 Hf Hv1 Hv2.
    destruct (trace_focus_checked _ _ _ _ Hf Hchk) as [(l & τ & Ht)|[(κ & Hk)|(X & HX)]].
    + destruct (trace_typing_mux _ _ _ _ _ _ _ Ht) as (? & ? & ? & ?).
      eauto.
    + exfalso. eauto using trace_checked_no_kind_mux.
    + trace_discriminate.
  - intros b ω1 ω2 v a a' Hf.
    destruct (trace_focus_checked _ _ _ _ Hf Hchk) as [(l & τ & Ht)|[(κ & Hk)|(X & HX)]].
    + destruct (trace_typing_ocase _ _ _ _ _ _ _ Ht) as [σ Hσ].
      apply trace_typing_boxed in Hσ.
      trace_invert Hσ. assumption.
    + exfalso. eauto using trace_checked_no_kind_ocase.
    + trace_discriminate.
Qed.

Local Lemma trace_typed_ready Σ Γ e l τ :
  gctx_typing Σ -> typing Σ Γ e l τ -> trace_ready e.
Proof.
  intros Hg Ht. apply (trace_ready_checked Σ Γ e).
  - intros. eapply trace_mux_compatible; eassumption.
  - left. eauto.
Qed.

Local Lemma trace_ready_frame E e : ectx E -> trace_ready (E e) -> trace_ready e.
Proof.
  intros H [Hmux Hcase]. split; intros; eauto using TraceFocusFrame.
Qed.

Local Lemma trace_ready_mux b v1 v2 :
  trace_ready (EMux (EBoxedLit b) v1 v2) ->
  wval v1 -> wval v2 -> v1 ≈ v2.
Proof. intros [H _]. eauto using TraceFocusHere. Qed.

Local Lemma trace_ready_case b ω1 ω2 v a a' :
  trace_ready (ECase true (EBoxedInj b (ESum true ω1 ω2) v) a a') ->
  ovalty v (if b then ω1 else ω2).
Proof. intros [_ H]. eauto using TraceFocusHere. Qed.

Local Hint Constructors ectx lectx step : trace_step.
Local Hint Resolve trace_ready_frame : trace_step.

Local Lemma trace_ctx E e f :
  ectx E -> E e ≈ f -> lc f ->
  exists E' f', ectx E' /\ f = E' f' /\ e ≈ f' /\ lc f' /\
    (forall u v, u ≈ v -> E u ≈ E' v).
Proof.
  intros HE; revert f.
  destruct HE; intros f Hr Hlc; trace_invert Hr; trace_lc_children;
    lazymatch goal with
    | |- exists E' (q : expr), ectx E' /\ ?f = E' q /\ ?e ≈ q /\ _ =>
      match goal with
      | H : e ≈ ?q |- _ =>
        let F := eval pattern q in f in
        lazymatch F with
        | ?E' q =>
          exists E', q; split; [solve [eauto with trace_step trace_core] |];
          split; [reflexivity |]; split; [exact H |];
          split; [assumption | cbn; eauto with trace_core]
        end
      end
    end.
Qed.
Local Lemma trace_le_ctx E e f :
  lectx E -> E e ≈ f -> lc f ->
  exists E' f', lectx E' /\ f = E' f' /\ e ≈ f' /\ lc f' /\
    (forall u v, u ≈ v -> E u ≈ E' v).
Proof.
  intros HE; revert f.
  destruct HE; intros f Hr Hlc; trace_invert Hr; trace_lc_children;
    lazymatch goal with
    | |- exists E' (q : expr), lectx E' /\ ?f = E' q /\ ?e ≈ q /\ _ =>
      match goal with
      | H : e ≈ ?q |- _ =>
        let F := eval pattern q in f in
        lazymatch F with
        | ?E' q =>
          exists E', q; split; [solve [eauto with trace_step trace_core] |];
          split; [reflexivity |]; split; [exact H |];
          split; [assumption | cbn; eauto with trace_core]
        end
      end
    end.
Qed.
Local Ltac trace_rel_children :=
  repeat match goal with
  | H : EAbs _ _ _ ≈ _ |- _ => trace_invert H
  | H : EBoxedLit _ ≈ _ |- _ => trace_invert H
  | H : ELit _ ≈ _ |- _ => trace_invert H
  | H : EBoxedInj _ _ _ ≈ _ |- _ => trace_invert H
  | H : EPair _ _ ≈ _ |- _ => trace_invert H
  | H : EIte _ _ _ _ ≈ _ |- _ => trace_invert H
  | H : EInj _ _ _ _ ≈ _ |- _ => trace_invert H
  | H : EFold _ _ ≈ _ |- _ => trace_invert H
  | H : EUnitV ≈ _ |- _ => trace_invert H
  | H : EGVar _ ≈ _ |- _ => trace_invert H
  end.

Local Lemma trace_context_lc E e e' :
  ectx E -> lc (E e) -> lc e /\ (lc e' -> lc (E e')).
Proof.
  intros H; destruct H; intros Hl; trace_lc_children; split; eauto with trace_lc.
Qed.

Local Lemma trace_le_context_lc E e e' :
  lectx E -> lc (E e) -> lc e /\ (lc e' -> lc (E e')).
Proof.
  intros H; destruct H; intros Hl; trace_lc_children; split; eauto with trace_lc.
Qed.

Local Lemma trace_step_lc Σ e e' :
  gctx_typing Σ -> Σ ⊨ e -->! e' -> lc e -> lc e'.
Proof.
  intros Hg Hs. induction Hs; intros Hl.
  all: try solve [
    match goal with
    | H : ectx _ |- _ =>
      destruct (trace_context_lc _ _ e' H Hl); auto
    | H : lectx _ |- _ =>
      destruct (trace_le_context_lc _ _ v1 H Hl) as [Harg Hplug1];
      destruct (trace_le_context_lc _ _ v2 H Hl) as [_ Hplug2];
      trace_lc_children; constructor; eauto with trace_lc
    end ].
  all: trace_lc_children.
  all: try match goal with
  | H : ?S !! _ = Some (DFun _ _) |- _ =>
      pose proof (Hg _ _ H) as Hdef; inversion Hdef; subst;
      eapply (proj1 (trace_typing_lc S)); eauto
  | H : ?S !! _ = Some (DOADT _ _) |- _ =>
      destruct (trace_global_body _ _ _ _ Hg H) as [L HL]; eauto with trace_lc
  end.
  all: repeat match goal with H : ovalty _ _ |- _ =>
    apply trace_ovalty_type in H as [? ?]
  end.
  all: try destruct b; eauto with trace_lc trace_core.
  all: constructor; try constructor;
    match goal with
    | H : forall x, x ∉ ?L -> lc (run ?a (EFVar x)) |- lc (run ?a ?u) =>
        exact (trace_open_lc L a u H ltac:(eauto with trace_core))
    end.
Qed.

Local Lemma trace_ready_step Σ e e' :
  gctx_typing Σ ->
  Σ ⊨ e -->! e' ->
  forall f, e ≈ f -> lc e -> lc f -> trace_ready e -> trace_ready f ->
  exists f', Σ ⊨ f -->! f' /\ e' ≈ f'.
Proof.
  intros Hg Hs. induction Hs; intros f Hr Hle Hlf Hre Hrf.
  all: try solve [
    match goal with
    | H : lectx _ |- _ =>
      destruct (trace_le_ctx _ _ _ H Hr Hlf) as
        (F & q & HF & -> & Hq & Hlq & Hcongr);
      trace_rel_children; trace_lc_children;
      eexists; split; [eapply SOIf | constructor];
      eauto 8 with trace_step trace_core
    | H : ectx _ |- _ =>
      destruct (trace_ctx _ _ _ H Hr Hlf) as
        (F & q & HF & -> & Hq & Hlq & Hcongr);
      assert (lc e) by (destruct H; trace_lc_children; assumption);
      assert (trace_ready e) by eauto with trace_step;
      assert (trace_ready q) by eauto with trace_step;
      edestruct IHHs as (q' & Hsq & Hqq); eauto;
      exists (F q'); split; eauto with trace_step trace_core
    end ].
  all: trace_invert Hr; trace_rel_children.
  all: try solve [
    eexists; split; [eapply SFun | apply trace_refl]; eassumption ].
  all: try solve [
    eexists; split; [apply SSec | constructor] ].
  all: try solve [
    eexists; split; [apply STapeUnitV | constructor] ].
  all: try solve [
    eexists; split; [apply STapeBoxedLit | constructor] ].
  all: trace_lc_children.
  all: try solve [
    eexists; split; [eapply SApp | eapply trace_open_rel]; eauto with trace_core trace_lc
    | eexists; split; [eapply SLet | eapply trace_open_rel]; eauto with trace_core trace_lc
    | eexists; split; [eapply SIf | destruct b; assumption]
    | eexists; split; [eapply SCase | destruct b; eapply trace_open_rel];
        eauto with trace_core trace_lc
    | eexists; split; [eapply SProj | destruct b; assumption]; eauto with trace_core
    | eexists; split; [eapply SUnfold | eassumption]; eauto with trace_core
    | eexists; split; [eapply SOADT | eapply trace_open_rel];
        eauto with trace_core trace_lc
    | eexists; split; [eapply STapePair | constructor]; eauto with trace_core
    | eexists; split; [eapply STapeOIf | constructor]; eauto with trace_core
    | eexists; split; [eapply STapeBoxedInj | constructor]; eauto with trace_core
    | eexists; split; [eapply SOInj |]; eauto with trace_core;
        match goal with
        | H : otval ?ω, H' : ?ω ≈ ?w |- _ =>
            rewrite (trace_otval ω w H H'); constructor
        end
    ].
  - destruct (trace_global_body _ _ _ _ Hg H0) as [L HL].
    eexists; split.
    + eapply SOADT; eauto with trace_core.
    + eapply (trace_open_rel τ τ _ _ ∅ L L); eauto with trace_core.
  - assert (Hv1 : wval e1') by eauto with trace_core.
    assert (Hv2 : wval e2') by eauto with trace_core.
    pose proof (trace_ready_mux _ _ _ Hre H H0) as Hbranches.
    exists (if b' then e1' else e2'). split; [now apply SMux|].
    destruct b, b'; eauto using trace_trans with trace_core.
  - pose proof (trace_ready_case _ _ _ _ _ _ Hre) as Hv.
    pose proof (trace_ready_case _ _ _ _ _ _ Hrf) as Hv'.
    eexists; split.
    + exact (SOCase Σ b' ω1 ω2 e' e1' e2' v1 v2 ltac:(assumption) H0 H1).
    + pose proof (proj1 (trace_ovalty_type _ _ H0)).
      pose proof (proj1 (trace_ovalty_type _ _ H1)).
      constructor; [constructor | |]; destruct b, b'; cbn in *;
        match goal with
        | |- run ?a ?u ≈ run ?a' ?u' =>
          match goal with
          | Hrel : forall x, x ∉ ?L -> run a (EFVar x) ≈ run a' (EFVar x),
            Hl : forall x, x ∉ ?L1 -> lc (run a (EFVar x)),
            Hl' : forall x, x ∉ ?L2 -> lc (run a' (EFVar x)) |- _ =>
              apply (trace_open_rel a a' u u' L L1 L2 Hrel Hl Hl');
              eauto using trace_ovalty_same with trace_core
          end
        end.
Qed.

Local Lemma trace_typed_step_match Σ Γ e f e' l l' τ τ' :
  gctx_typing Σ ->
  typing Σ Γ e l τ -> typing Σ Γ f l' τ' ->
  e ≈ f -> Σ ⊨ e -->! e' ->
  exists f', Σ ⊨ f -->! f' /\ e' ≈ f'.
Proof.
  intros Hg He Hf Hr Hs.
  apply (trace_ready_step _ _ _ Hg Hs f Hr).
  - eapply (proj1 (trace_typing_lc Σ)); eassumption.
  - eapply (proj1 (trace_typing_lc Σ)); eassumption.
  - eapply trace_typed_ready; eassumption.
  - eapply trace_typed_ready; eassumption.
Qed.

Local Definition trace_always_ready Σ e :=
  forall n f, Σ ⊨ e -->{n} f -> trace_ready f.

Local Lemma trace_always_ready_step Σ e f :
  trace_always_ready Σ e -> Σ ⊨ e -->! f -> trace_always_ready Σ f.
Proof.
  unfold trace_always_ready. intros H Hs n q Hn.
  eapply H. eapply nsteps_l; eassumption.
Qed.

Local Lemma trace_match_if_ready Σ e f :
  gctx_typing Σ ->
  lc e -> lc f -> e ≈ f ->
  trace_always_ready Σ e -> trace_always_ready Σ f ->
  forall n e', Σ ⊨ e -->{n} e' ->
  exists f', Σ ⊨ f -->{n} f' /\ e' ≈ f'.
Proof.
  intros Hg He Hf Hrel Ha Hb n e' Hn.
  revert f He Hf Hrel Ha Hb.
  induction Hn; intros u Hx Hu Hxu Hax Hau.
  - exists u. split; [constructor | assumption].
  - assert (trace_ready x) as Hr by (apply (Hax 0); constructor).
    assert (trace_ready u) as Hru by (apply (Hau 0); constructor).
    destruct (trace_ready_step Σ x y Hg H u Hxu Hx Hu Hr Hru)
      as (v & Huv & Hyv).
    assert (lc y) by eauto using trace_step_lc.
    assert (lc v) by eauto using trace_step_lc.
    destruct (IHHn v) as (w & Hvw & Hzw);
      eauto using trace_always_ready_step.
    exists w. split; [eapply nsteps_l; eassumption|assumption].
Qed.

Local Lemma trace_value_stuck Σ e e' :
  Σ ⊨ e -->! e' -> (wval e -> False) /\ (otval e -> False).
Proof.
  intros Hs. induction Hs; split; intros Hv;
    repeat match goal with
    | H : ectx _ |- _ => destruct H
    | H : lectx _ |- _ => destruct H
    end;
    trace_invert Hv; intuition (eauto with trace_core).
Qed.

Local Lemma trace_oval_wval e : oval e -> wval e.
Proof. induction 1; eauto with trace_core. Qed.

Local Lemma trace_woval_wval e : woval e -> wval e.
Proof. induction 1; eauto with trace_core. Qed.

Local Hint Resolve trace_oval_wval trace_woval_wval : trace_core.

Local Lemma trace_gvar_steps Σ X e :
  Σ ⊨ (gvar X) -->! e -> exists T, Σ !! X = Some (DFun T e).
Proof.
  intros H.
  inversion H; clear H;
  repeat match goal with
  | H : ectx _ |- _ => destruct H
  | H : lectx _ |- _ => destruct H
  end;
  subst; trace_discriminate; eauto.
Qed.

Local Hint Constructors wval otval oval woval : trace_values.
Local Hint Resolve trace_oval_wval trace_woval_wval : trace_values.

Local Ltac trace_no_wval H :=
  exfalso; apply (proj1 (trace_value_stuck _ _ _ H)); eauto 4 with trace_values.
Local Ltac trace_no_otval H :=
  exfalso; apply (proj2 (trace_value_stuck _ _ _ H)); eauto 4 with trace_values.

Local Ltac trace_reject_step :=
  match goal with
  | H : step ?Σ ?e ?e' |- _ =>
    solve [
      trace_no_wval H
    | trace_no_otval H
    | match goal with
      | H1 : ovalty ?v1 ?ω1, H2 : ovalty ?v2 ?ω2 |- _ =>
        let HT1 := fresh "HT1" in let HT2 := fresh "HT2" in
        pose proof (proj2 (trace_ovalty_type v1 ω1 H1)) as HT1;
        pose proof (proj2 (trace_ovalty_type v2 ω2 H2)) as HT2;
        trace_no_wval H
      end
    | match goal with
      | H0 : ?Σ !! ?X = Some (DOADT _ _) |- _ =>
        destruct (trace_gvar_steps Σ X e' H) as [T G]; congruence
      end ]
  end.

Local Ltac trace_same_constructor :=
  first [ eapply ILet with (L0 := ∅)
        | eapply ICase with (L0 := ∅) (L1 := ∅)
        | constructor ].

Local Lemma trace_ectx_deterministic Σ E F e f e' f' :
  ectx E -> ectx F -> E e = F f ->
  step Σ e e' -> step Σ f f' -> E = F /\ e = f.
Proof.
  intros HE HF.
  destruct HE; destruct HF; cbn; intros He Hs Ht;
    trace_discriminate; try solve [split; reflexivity | trace_reject_step].
Qed.

Local Lemma trace_ectx_congr E e f : ectx E -> e ≈ f -> E e ≈ E f.
Proof.
  intros Hctx Hr. destruct Hctx; cbn; trace_same_constructor;
    eauto with trace_core.
Qed.

Local Lemma trace_step_unique Σ e e1 e2 :
  lc e -> Σ ⊨ e -->! e1 -> Σ ⊨ e -->! e2 -> e1 ≈ e2.
Proof.
  intros Hlc Hleft. revert Hlc e2.
  induction Hleft; intros Hlc q Hright.
  all: inversion Hright; clear Hright; subst; trace_discriminate.
  all: try solve [
    match goal with
    | Ectx : ectx ?E, Fctx : ectx ?F, Eq : ?E ?e = ?F ?f,
      H1 : step ?S ?e ?e', H2 : step ?S ?f ?f',
      IH : lc ?e -> forall _, step ?S ?e _ -> _, Hlc : lc (?E ?e) |- _ =>
        destruct (trace_ectx_deterministic S E F e f e' f' Ectx Fctx Eq H1 H2) as [<- <-];
        apply trace_ectx_congr; [assumption |];
        apply IH; [exact (proj1 (trace_context_lc _ _ _ Ectx Hlc)) | assumption]
    | Ectx : ectx ?E, Fctx : ectx ?F, Eq : ?F ?f = ?E ?e,
      H1 : step ?S ?e ?e', H2 : step ?S ?f ?f',
      IH : lc ?e -> forall _, step ?S ?e _ -> _, Hlc : lc (?E ?e) |- _ =>
        destruct (trace_ectx_deterministic S E F e f e' f' Ectx Fctx (eq_sym Eq) H1 H2) as [<- <-];
        apply trace_ectx_congr; [assumption |];
        apply IH; [exact (proj1 (trace_context_lc _ _ _ Ectx Hlc)) | assumption]
    end ].
  all: repeat match goal with
  | H : ectx _ |- _ => destruct H; subst; trace_discriminate
  | H : lectx _ |- _ => destruct H; subst; trace_discriminate
  end.
  all: try solve [apply trace_refl | trace_reject_step].
  all: try solve [
    match goal with H : ?m !! ?x = Some _, H' : ?m !! ?x = Some _ |- _ =>
      rewrite H in H'; inversion H'; subst; apply trace_refl
    end ].
  all: try solve [
    match goal with
    | |- EIte true (EBoxedLit ?b) _ _ ≈ EIte true (EBoxedLit ?b) _ _ =>
      trace_lc_children;
      constructor; [apply trace_refl | |]; destruct b; cbn;
      try solve [apply trace_refl];
      match goal with
      | Hl : forall x, x ∉ ?L -> lc (run ?a (EFVar x)),
        V : ovalty ?u ?ω, W : ovalty ?v ?ω |- run ?a ?u ≈ run ?a ?v =>
        apply (trace_open_rel a a u v ∅ L L ltac:(intros; apply trace_refl) Hl Hl);
        [ apply trace_oval_lc, (proj1 (trace_ovalty_type _ _ V))
        | apply trace_oval_lc, (proj1 (trace_ovalty_type _ _ W))
        | exact (trace_ovalty_same _ _ _ V W) ]
      end
    end ].
  all: trace_lc_children; trace_same_constructor; eauto 3 using trace_refl.
Qed.

Local Lemma trace_all_if_ready Σ e f :
  gctx_typing Σ -> lc e -> lc f -> e ≈ f ->
  trace_always_ready Σ e -> trace_always_ready Σ f ->
  trace_indistinguishable Σ e f.
Proof.
  intros Hg He Hf Hrel Ha Hb n e' Hn. split.
  { destruct (trace_match_if_ready Σ e f Hg He Hf Hrel Ha Hb n e' Hn)
      as (f' & Hf' & _). eauto. }
  revert f He Hf Hrel Ha Hb.
  induction Hn as [x|n x y z Hxy Hyz IH];
    intros u Hx Hu Hxu Hax Hau w Huw.
  - inversion Huw. subst. assumption.
  - inversion Huw as [|m u0 v w0 Huv Hvw]; subst.
    assert (trace_ready x) as Hr by (apply (Hax 0); constructor).
    assert (trace_ready u) as Hru by (apply (Hau 0); constructor).
    destruct (trace_ready_step Σ x y Hg Hxy u Hxu Hx Hu Hr Hru)
      as (v' & Huv' & Hyv').
    assert (Hyv : y ≈ v) by (eapply trace_trans; [exact Hyv'|eauto using trace_step_unique]).
    exact (IH v (trace_step_lc _ _ _ Hg Hxy Hx) (trace_step_lc _ _ _ Hg Huv Hu)
      Hyv (trace_always_ready_step _ _ _ Hax Hxy) (trace_always_ready_step _ _ _ Hau Huv) w Hvw).
Qed.

Local Lemma trace_preservation_suffices Σ e f τ σ :
  (forall u u' l A, typing Σ ∅ u l A -> Σ ⊨ u -->! u' ->
    exists l' A', typing Σ ∅ u' l' A') ->
  Σ; e ▷ τ -> Σ; f ▷ σ -> e ≈ f -> trace_indistinguishable Σ e f.
Proof.
  intros Hpres [Hg He] [_ Hf] Hrel.
  assert (Hready : forall u l A, typing Σ ∅ u l A -> trace_always_ready Σ u).
  { intros u l A Ht n v Hn. revert l A Ht.
    induction Hn as [x|n x y z Hxy Hyz IH]; intros l A Ht.
    - eapply trace_typed_ready; eassumption.
    - destruct (Hpres x y l A Ht Hxy) as (l' & A' & Ht').
      exact (IH l' A' Ht'). }
  apply trace_all_if_ready; eauto.
  - eapply (proj1 (trace_typing_lc Σ)); eassumption.
  - eapply (proj1 (trace_typing_lc Σ)); eassumption.
Qed.

Local Definition locally_closed_body (body : binder) :=
  exists L : aset, forall x, x ∉ L -> lc (run body (EFVar x)).

Section RuntimeTyping.

Context (Σ : gctx).
#[local] Coercion EFVar : atom >-> expr.

Reserved Notation "Γ '⊢ₜ' e ':{' l '}' τ"
  (at level 40, e custom oadt at level 99, l constr at level 99,
    τ custom oadt at level 99).
Reserved Notation "Γ '⊢ₜ' e '::' κ"
  (at level 40, e custom oadt at level 99, κ custom oadt at level 99).

Inductive runtime_typing : tctx -> expr -> bool -> expr -> Prop :=
| RTFVar Γ x l τ κ :
    Γ !! x = Some (l, τ) ->
    Γ ⊢ₜ τ :: κ ->
    Γ ⊢ₜ fvar x :{l} τ
| RTUnit Γ : Γ ⊢ₜ () :{⊥} 𝟙
| RTLit Γ b : Γ ⊢ₜ lit b :{⊥} 𝔹
| RTFun Γ x l τ e :
    Σ !! x = Some (DFun (l, τ) e) ->
    Γ ⊢ₜ gvar x :{l} τ
| RTAbs Γ l1 l2 e τ1 τ2 κ L :
    (forall x, x ∉ L -> <[x:=(l2, τ2)]>Γ ⊢ₜ e^x :{l1} τ1^x) ->
    Γ ⊢ₜ τ2 :: κ ->
    Γ ⊢ₜ \:{l2}τ2 => e :{l1} (Π:{l2}τ2, τ1)
| RTLet Γ l1 l2 l e1 e2 τ1 τ2 L :
    Γ ⊢ₜ e1 :{l1} τ1 ->
    (forall x, x ∉ L -> <[x:=(l1, τ1)]>Γ ⊢ₜ e2^x :{l2} τ2^x) ->
    l = l1 ⊔ l2 ->
    Γ ⊢ₜ let e1 in e2 :{l} τ2^e1
| RTApp Γ l1 l2 e1 e2 τ1 τ2 :
    Γ ⊢ₜ e1 :{l1} (Π:{l2}τ2, τ1) ->
    Γ ⊢ₜ e2 :{l2} τ2 ->
    Γ ⊢ₜ e1 e2 :{l1} τ1^e2
| RTPair Γ l1 l2 l e1 e2 τ1 τ2 :
    Γ ⊢ₜ e1 :{l1} τ1 ->
    Γ ⊢ₜ e2 :{l2} τ2 ->
    l = l1 ⊔ l2 ->
    Γ ⊢ₜ (e1, e2) :{l} τ1 * τ2
| RTProj Γ l b e τ1 τ2 :
    Γ ⊢ₜ e :{l} τ1 * τ2 ->
    Γ ⊢ₜ π@b e :{l} ite b τ1 τ2
| RTInj Γ l b e τ1 τ2 κ :
    Γ ⊢ₜ e :{l} ite b τ1 τ2 ->
    Γ ⊢ₜ τ1 + τ2 :: κ ->
    Γ ⊢ₜ inj@b<τ1 + τ2> e :{l} τ1 + τ2
| RTIf Γ l1 l2 l e0 e1 e2 τ :
    Γ ⊢ₜ e0 :{⊥} 𝔹 ->
    Γ ⊢ₜ e1 :{l1} τ^(lit true) ->
    Γ ⊢ₜ e2 :{l2} τ^(lit false) ->
    locally_closed_body τ ->
    l = l1 ⊔ l2 ->
    Γ ⊢ₜ if e0 then e1 else e2 :{l} τ^e0
| RTIfNoDep Γ l0 l1 l2 l e0 e1 e2 τ :
    Γ ⊢ₜ e0 :{l0} 𝔹 ->
    Γ ⊢ₜ e1 :{l1} τ ->
    Γ ⊢ₜ e2 :{l2} τ ->
    l = l0 ⊔ l1 ⊔ l2 ->
    Γ ⊢ₜ if e0 then e1 else e2 :{l} τ
| RTCase Γ l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 :
    Γ ⊢ₜ e0 :{⊥} τ1 + τ2 ->
    (forall x, x ∉ L1 -> <[x:=(⊥, τ1)]>Γ ⊢ₜ e1^x :{l1} τ^(inl<τ1 + τ2> x)) ->
    (forall x, x ∉ L2 -> <[x:=(⊥, τ2)]>Γ ⊢ₜ e2^x :{l2} τ^(inr<τ1 + τ2> x)) ->
    locally_closed_body τ ->
    l = l1 ⊔ l2 ->
    Γ ⊢ₜ case e0 of e1 | e2 :{l} τ^e0
| RTCaseNoDep Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 :
    Γ ⊢ₜ e0 :{l0} τ1 + τ2 ->
    (forall x, x ∉ L1 -> <[x:=(l0, τ1)]>Γ ⊢ₜ e1^x :{l1} τ) ->
    (forall x, x ∉ L2 -> <[x:=(l0, τ2)]>Γ ⊢ₜ e2^x :{l2} τ) ->
    lc τ ->
    l = l0 ⊔ l1 ⊔ l2 ->
    Γ ⊢ₜ case e0 of e1 | e2 :{l} τ
| RTFold Γ l X e τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊢ₜ e :{l} τ ->
    Γ ⊢ₜ fold<X> e :{l} gvar X
| RTUnfold Γ l X e τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊢ₜ e :{l} gvar X ->
    Γ ⊢ₜ unfold<X> e :{l} τ
| RTSec Γ l e :
    Γ ⊢ₜ e :{l} 𝔹 ->
    Γ ⊢ₜ s𝔹 e :{l} ~𝔹
| RTMux Γ e0 e1 e2 τ :
    Γ ⊢ₜ e0 :{⊥} ~𝔹 ->
    Γ ⊢ₜ e1 :{⊥} τ ->
    Γ ⊢ₜ e2 :{⊥} τ ->
    core_obliv Σ τ ->
    Γ ⊢ₜ mux e0 e1 e2 :{⊥} τ
| RTOInj Γ b e τ1 τ2 :
    Γ ⊢ₜ e :{⊥} ite b τ1 τ2 ->
    Γ ⊢ₜ τ1 ~+ τ2 :: *@O ->
    Γ ⊢ₜ ~inj@b<τ1 ~+ τ2> e :{⊥} τ1 ~+ τ2
| RTOIf Γ l1 l2 e0 e1 e2 τ :
    Γ ⊢ₜ e0 :{⊥} ~𝔹 ->
    Γ ⊢ₜ e1 :{l1} τ ->
    Γ ⊢ₜ e2 :{l2} τ ->
    lc τ ->
    Γ ⊢ₜ ~if e0 then e1 else e2 :{⊤} τ
| RTOCase Γ l1 l2 e0 e1 e2 τ1 τ2 τ L1 L2 :
    Γ ⊢ₜ e0 :{⊥} τ1 ~+ τ2 ->
    (forall x, x ∉ L1 -> <[x:=(⊥, τ1)]>Γ ⊢ₜ e1^x :{l1} τ) ->
    (forall x, x ∉ L2 -> <[x:=(⊥, τ2)]>Γ ⊢ₜ e2^x :{l2} τ) ->
    lc τ ->
    Γ ⊢ₜ ~case e0 of e1 | e2 :{⊤} τ
| RTTape Γ l e τ :
    Γ ⊢ₜ e :{l} τ ->
    core_obliv Σ τ ->
    Γ ⊢ₜ tape e :{⊥} τ

| RTBoxedLit Γ b : Γ ⊢ₜ [b] :{⊥} ~𝔹
| RTBoxedInj Γ b v ω :
    ovalty <{ [inj@b<ω> v] }> ω ->
    Γ ⊢ₜ [inj@b<ω> v] :{⊥} ω

| RTConv Γ l l' e τ τ' :
    Γ ⊢ₜ e :{l'} τ' ->
    core_eq Σ τ' τ ->
    lc τ ->
    l' ⊑ l ->
    Γ ⊢ₜ e :{l} τ

with runtime_kinding : tctx -> expr -> kind -> Prop :=
| RKADT Γ X τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊢ₜ gvar X :: *@P
| RKUnit Γ : Γ ⊢ₜ 𝟙 :: *@A
| RKBool Γ l : Γ ⊢ₜ 𝔹{l} :: ite l *@O *@P
| RKPi Γ l τ1 τ2 κ1 κ2 L :
    (forall x, x ∉ L -> <[x:=(l, τ1)]>Γ ⊢ₜ τ2^x :: κ2) ->
    Γ ⊢ₜ τ1 :: κ1 ->
    Γ ⊢ₜ (Π:{l}τ1, τ2) :: *@M
| RKProd Γ τ1 τ2 κ :
    Γ ⊢ₜ τ1 :: κ ->
    Γ ⊢ₜ τ2 :: κ ->
    Γ ⊢ₜ τ1 * τ2 :: κ
| RKSum Γ τ1 τ2 κ :
    Γ ⊢ₜ τ1 :: κ ->
    Γ ⊢ₜ τ2 :: κ ->
    Γ ⊢ₜ τ1 + τ2 :: (κ ⊔ *@P)
| RKOSum Γ τ1 τ2 :
    Γ ⊢ₜ τ1 :: *@O ->
    Γ ⊢ₜ τ2 :: *@O ->
    Γ ⊢ₜ τ1 ~+ τ2 :: *@O
| RKOADT Γ e' e τ X :
    Σ !! X = Some (DOADT τ e') ->
    Γ ⊢ₜ e :{⊥} τ ->
    Γ ⊢ₜ (gvar X) e :: *@O
| RKIf Γ e0 τ1 τ2 :
    Γ ⊢ₜ e0 :{⊥} 𝔹 ->
    Γ ⊢ₜ τ1 :: *@O ->
    Γ ⊢ₜ τ2 :: *@O ->
    Γ ⊢ₜ if e0 then τ1 else τ2 :: *@O
| RKCase Γ e0 τ1 τ2 τ1' τ2' L1 L2 :
    Γ ⊢ₜ e0 :{⊥} τ1' + τ2' ->
    (forall x, x ∉ L1 -> <[x:=(⊥, τ1')]>Γ ⊢ₜ τ1^x :: *@O) ->
    (forall x, x ∉ L2 -> <[x:=(⊥, τ2')]>Γ ⊢ₜ τ2^x :: *@O) ->
    Γ ⊢ₜ case e0 of τ1 | τ2 :: *@O
| RKLet Γ e τ τ' L :
    Γ ⊢ₜ e :{⊥} τ' ->
    (forall x, x ∉ L -> <[x:=(⊥, τ')]>Γ ⊢ₜ τ^x :: *@O) ->
    Γ ⊢ₜ let e in τ :: *@O
| RKSub Γ τ κ κ' :
    Γ ⊢ₜ τ :: κ' ->
    κ' ⊑ κ ->
    Γ ⊢ₜ τ :: κ

where "Γ '⊢ₜ' e ':{' l '}' τ" := (runtime_typing Γ e l τ)
  and "Γ '⊢ₜ' e '::' κ" := (runtime_kinding Γ e κ).

End RuntimeTyping.

Scheme runtime_typing_induction := Induction for runtime_typing Sort Prop
with runtime_kinding_induction := Induction for runtime_kinding Sort Prop.
Combined Scheme runtime_typing_mutual from runtime_typing_induction, runtime_kinding_induction.

Local Hint Constructors runtime_typing runtime_kinding : runtime_rules.

Local Lemma trace_runtime_typing Σ :
  gctx_typing Σ ->
  (forall a u, lc u -> lc (run a u) -> locally_closed_body a) ->
  (forall Γ e l τ, typing Σ Γ e l τ -> runtime_typing Σ Γ e l τ) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> runtime_kinding Σ Γ τ κ).
Proof.
  intros Hg Hbody.
  destruct (trace_typing_lc Σ) as [Hlc Hkind_lc].
  apply trace_typing_mutind; intros;
    try solve [eauto 5 with runtime_rules].
  all: try solve [
    eauto 6 using trace_pared_equiv_sound with runtime_rules ].
  all: try match goal with Hk : kinding ?S _ ?τ KObliv |- _ =>
    assert (core_obliv S τ) by
      (exists τ; split;
        [eapply trace_kinding_shape; [exact Hk | now right]
        | apply trace_core_eq_refl])
  end; eauto 5 with runtime_rules.
Qed.

Local Lemma runtime_validity Σ :
  gctx_typing Σ ->
  (forall Γ e l τ, runtime_typing Σ Γ e l τ -> lc e /\ lc τ) /\
  (forall Γ τ κ, runtime_kinding Σ Γ τ κ -> lc τ).
Proof.
  intros Hg. apply runtime_typing_mutual; intros;
    repeat match goal with H : lc _ /\ lc _ |- _ => destruct H end.
  all: repeat match goal with
  | H : forall x, x ∉ ?L -> lc ?a /\ lc ?d |- _ =>
      let Hl := fresh "Hbody" in let Hr := fresh "Htype" in
      assert (Hl : forall x, x ∉ L -> lc a) by firstorder;
      assert (Hr : forall x, x ∉ L -> lc d) by firstorder;
      clear H
  | H : locally_closed_body _ |- _ => destruct H as [? ?]
  | H : ovalty _ _ |- _ => apply trace_ovalty_type in H as [? ?]
  end.
  all: try match goal with
  | H : ?S !! _ = Some (DFun _ _) |- _ =>
      let D := fresh "D" in pose proof (Hg _ _ H) as D;
      inversion D; subst;
      match goal with Hk : kinding S _ _ _ |- _ =>
        pose proof (proj2 (trace_typing_lc S) _ _ _ Hk)
      end
  | H : ?S !! _ = Some (DADT _) |- lc _ /\ lc _ =>
      let D := fresh "D" in pose proof (Hg _ _ H) as D;
      inversion D; subst;
      match goal with Hk : kinding S _ _ _ |- _ =>
        pose proof (proj2 (trace_typing_lc S) _ _ _ Hk)
      end
  end.
  all: try solve [split; eauto with trace_lc trace_core].
  all: try solve [eauto with trace_lc trace_core].
  all: try solve [destruct b; split; eauto with trace_lc trace_core].
  all: try solve [
    match goal with H : lc (EPi _ _ _) |- _ => trace_invert H end;
    split; eauto with trace_lc trace_core
  ].
  all: trace_lc_children; destruct b; split; eauto with trace_lc trace_core.
Qed.

Local Definition trace_ctx_incl (Γ Γ' : tctx) :=
  forall x T, Γ !! x = Some T -> Γ' !! x = Some T.

Local Lemma trace_ctx_incl_insert Γ Γ' x T :
  trace_ctx_incl Γ Γ' ->
  trace_ctx_incl (<[x := T]> Γ) (<[x := T]> Γ').
Proof.
  intros H y A. destruct (decide (x = y)) as [-> | Hne].
  - now rewrite !lookup_insert_eq.
  - rewrite !lookup_insert_ne by assumption. apply H.
Qed.

Local Lemma runtime_weaken Σ :
  (forall Γ e l τ, runtime_typing Σ Γ e l τ ->
     forall Γ', trace_ctx_incl Γ Γ' -> runtime_typing Σ Γ' e l τ) /\
  (forall Γ τ κ, runtime_kinding Σ Γ τ κ ->
     forall Γ', trace_ctx_incl Γ Γ' -> runtime_kinding Σ Γ' τ κ).
Proof.
  apply runtime_typing_mutual; intros;
    eauto 7 using trace_ctx_incl_insert with runtime_rules.
Qed.

Local Lemma trace_ctx_incl_fresh Γ x T :
  Γ !! x = @None lexpr -> trace_ctx_incl Γ (<[x := T]> Γ).
Proof.
  intros H x' A HA. destruct (decide (x = x')) as [->|Hne].
  - rewrite H in HA. discriminate.
  - now rewrite lookup_insert_ne by assumption.
Qed.

Local Definition runtime_substitution_context Σ (Γ Γ' : tctx) (z : atom) u :=
  (forall l τ, Γ !! z = Some (l, τ) -> runtime_typing Σ Γ' u l (sub z u τ)) /\
  (forall x l τ, x <> z -> Γ !! x = Some (l, τ) ->
    Γ' !! x = Some (l, sub z u τ)).

Local Lemma runtime_substitution_extend Σ Γ Γ' (z x : atom) u l τ :
  runtime_substitution_context Σ Γ Γ' z u ->
  x <> z -> Γ' !! x = @None lexpr ->
  runtime_substitution_context Σ
    (<[x := (l, τ)]> Γ) (<[x := (l, sub z u τ)]> Γ') z u.
Proof.
  intros [Harg Hvar] Hneq Hfresh. split.
  - intros k A H.
    rewrite lookup_insert_ne in H by assumption.
    apply (proj1 (runtime_weaken Σ) Γ' u k (sub z u A)).
    + apply Harg, H.
    + now apply trace_ctx_incl_fresh.
  - intros y k A Hy H.
    destruct (decide (x = y)) as [->|Hxy].
    + rewrite lookup_insert_eq in H. inversion H; subst. apply lookup_insert_eq.
    + rewrite lookup_insert_ne in H |- * by assumption. now apply Hvar.
Qed.

Local Lemma trace_body_substitution (a : binder) z u :
  locally_closed_body a -> lc u ->
  locally_closed_body (under_atom z a u).
Proof.
  intros (L & Hl) Hu. destruct (abstract_after_read a) as (n & Hread).
  exists (L ∪ {[z]} ∪ beyond (n + local_name_bound u)).
  intros x Hx.
  apply not_elem_of_union in Hx as [Hx Hlen].
  apply not_elem_of_union in Hx as [Hx Hne].
  apply beyond_length in Hlen. apply not_elem_of_singleton in Hne.
  rewrite (trace_under_open a z u x n); try lia; auto using trace_subst_lc; congruence.
Qed.

Local Lemma trace_cofinite_sub_open (a : binder) L z u :
  (forall x, x ∉ L -> lc (run a (EFVar x))) -> lc u ->
  exists M : aset, forall x, x ∉ M ->
  run (under_atom z a u) (EFVar x) = sub z u (run a (EFVar x)).
Proof.
  intros Hlc Hu. destruct (abstract_after_read a) as (n & Hread).
  exists (L ∪ {[z]} ∪ beyond (n + local_name_bound u)).
  intros x Hx.
  apply not_elem_of_union in Hx as [Hx Hlen].
  apply not_elem_of_union in Hx as [Hx Hne].
  apply beyond_length in Hlen. apply not_elem_of_singleton in Hne.
  apply (trace_under_open a z u x n); try lia; auto; congruence.
Qed.

Local Lemma trace_core_eq_sub Σ z u a d :
  gctx_typing Σ -> lc u -> core_eq Σ a d -> core_eq Σ (sub z u a) (sub z u d).
Proof.
  intros Hg Hu Heq. apply (trace_core_eq_map Σ (fun e => sub z u e)); [|assumption].
  intros e e' H. eapply trace_core_sub; eauto using trace_core_refl.
Qed.

Local Lemma trace_core_obliv_sub Σ z u τ :
  gctx_typing Σ -> lc u -> core_obliv Σ τ -> core_obliv Σ (sub z u τ).
Proof.
  intros Hg Hu (σ & Hσ & H).
  exists (sub z u σ). split; eauto using trace_obl_sub, trace_core_eq_sub.
Qed.

Local Lemma runtime_global_dom Σ (X : atom) τ a z u :
  gctx_typing Σ -> Σ !! X = Some (DOADT τ a) -> sub z u τ = τ.
Proof.
  intros Hg H. pose proof (Hg _ _ H) as HD. inversion HD; subst.
  eapply (proj2 (trace_typing_subst_irrelevant Σ)); eauto using lookup_empty.
Qed.

Local Lemma runtime_global_adt Σ (X : atom) τ z u :
  gctx_typing Σ -> Σ !! X = Some (DADT τ) -> sub z u τ = τ.
Proof.
  intros Hg H. pose proof (Hg _ _ H) as HD. inversion HD; subst.
  eapply (proj2 (trace_typing_subst_irrelevant Σ)); eauto using lookup_empty.
Qed.

Local Lemma runtime_global_fun Σ (X : atom) l τ e z u :
  gctx_typing Σ -> Σ !! X = Some (DFun (l, τ) e) -> sub z u τ = τ.
Proof.
  intros Hg H. pose proof (Hg _ _ H) as HD. inversion HD; subst.
  eapply (proj2 (trace_typing_subst_irrelevant Σ)); eauto using lookup_empty.
Qed.

Local Lemma runtime_substitute_body Σ Γ Γ' z u l τ (a : binder) (L M : aset)
    (P : atom -> expr -> Prop) :
  runtime_substitution_context Σ Γ Γ' z u -> lc u ->
  (forall x, x ∉ L -> lc (run a (EFVar x))) ->
  (forall x, x ∉ L -> x ∉ M -> x <> z ->
    runtime_substitution_context Σ
      (<[x := (l, τ)]> Γ) (<[x := (l, sub z u τ)]> Γ') z u ->
    P x (sub z u (run a (EFVar x)))) ->
  exists R : aset, forall x, x ∉ R -> P x (run (under_atom z a u) (EFVar x)).
Proof.
  intros Hctx Hu Hl H.
  destruct (trace_cofinite_sub_open a L z u Hl Hu) as (N & Hopen).
  exists (L ∪ M ∪ {[z]} ∪ N ∪ dom Γ').
  intros x Hx.
  apply not_elem_of_union in Hx as [Hx Hdom].
  apply not_elem_of_union in Hx as [Hx Hn].
  apply not_elem_of_union in Hx as [Hx Hneq].
  apply not_elem_of_union in Hx as [Hx Hm].
  apply not_elem_of_singleton in Hneq.
  rewrite Hopen by assumption. apply H; try assumption.
  apply runtime_substitution_extend; try assumption.
  now apply fin_map_dom.not_elem_of_dom.
Qed.

Local Ltac runtime_open_sub :=
  repeat match goal with
  | H : forall x, x ∉ ?L -> lc (run ?b (EFVar x)) |- context [sub ?z ?u (run ?b ?v)] =>
    rewrite (trace_subst_open b L z u v H) by (eauto with trace_lc trace_core)
  | H : locally_closed_body ?b |- context [sub ?z ?u (run ?b ?v)] =>
    let L := fresh "Lclosed" in let Hl := fresh "Hclosed" in
    destruct H as (L & Hl);
    rewrite (trace_subst_open b L z u v Hl) by (eauto with trace_lc trace_core);
    assert (locally_closed_body b) by (exists L; exact Hl)
  end.

Local Lemma runtime_substitute_tbody Σ Γ Γ' z u l A (a : binder) k
    (S T : atom -> expr) (L M : aset) :
  runtime_substitution_context Σ Γ Γ' z u -> lc u ->
  (forall x, x ∉ L -> lc (run a (EFVar x))) ->
  (forall x, x ∉ L -> x ∉ M -> x <> z -> sub z u (S x) = T x) ->
  (forall x, x ∉ L -> forall D,
    runtime_substitution_context Σ (<[x := (l,A)]> Γ) D z u ->
    runtime_typing Σ D (sub z u (run a (EFVar x))) k (sub z u (S x))) ->
  exists N : aset, forall x, x ∉ N ->
    runtime_typing Σ (<[x := (l,sub z u A)]> Γ')
      (run (under_atom z a u) (EFVar x)) k (T x).
Proof.
  intros Hctx Hu Hl Hty Hsub.
  eapply (runtime_substitute_body Σ Γ Γ' z u l A a L M
    (fun x e => runtime_typing Σ (<[x := (l,sub z u A)]> Γ') e k (T x)));
    try eassumption.
  intros x Hx HM Hneq HC. rewrite <- (Hty x Hx HM Hneq). eauto.
Qed.

Local Lemma runtime_substitute_kbody Σ Γ Γ' z u l A (a : binder) κ L :
  runtime_substitution_context Σ Γ Γ' z u -> lc u ->
  (forall x, x ∉ L -> lc (run a (EFVar x))) ->
  (forall x, x ∉ L -> forall D,
    runtime_substitution_context Σ (<[x := (l,A)]> Γ) D z u ->
    runtime_kinding Σ D (sub z u (run a (EFVar x))) κ) ->
  exists N : aset, forall x, x ∉ N ->
    runtime_kinding Σ (<[x := (l,sub z u A)]> Γ')
      (run (under_atom z a u) (EFVar x)) κ.
Proof.
  intros Hctx Hu Hl Hsub.
  eapply (runtime_substitute_body Σ Γ Γ' z u l A a L ∅
    (fun x e => runtime_kinding Σ (<[x := (l,sub z u A)]> Γ') e κ));
    eauto.
Qed.

Local Lemma runtime_substitution Σ :
  gctx_typing Σ ->
  (forall Γ e l τ, runtime_typing Σ Γ e l τ -> forall Γ' z u,
    lc u -> runtime_substitution_context Σ Γ Γ' z u ->
    runtime_typing Σ Γ' (sub z u e) l (sub z u τ)) /\
  (forall Γ τ κ, runtime_kinding Σ Γ τ κ -> forall Γ' z u,
    lc u -> runtime_substitution_context Σ Γ Γ' z u ->
    runtime_kinding Σ Γ' (sub z u τ) κ).
Proof.
  intros Hg. apply runtime_typing_mutual; intros.
  all: repeat match goal with
  | H : forall D z u, lc u -> runtime_substitution_context _ _ D z u -> _,
    Hu : lc ?u, Hc : runtime_substitution_context _ _ ?D ?z ?u |- _ =>
    specialize (H D z u Hu Hc)
  end.
  all: autorewrite with trace_open in *.
  all: try solve [eauto 4 using trace_subst_lc, trace_core_eq_sub, trace_core_obliv_sub with runtime_rules].
  all: try solve [
    match goal with
    | Hc : runtime_substitution_context _ _ _ ?z _ |- context [String.eqb ?z ?x] =>
      destruct Hc as [Hrepl Hkeep]; destruct (String.eqb z x) eqn:B;
        [apply String.eqb_eq in B; subst; eauto
        |apply String.eqb_neq in B; eapply RTFVar; eauto]
    end ].
  all: try match goal with
  | H : _ = Some (DFun _ _) |- context [sub ?z ?u _] =>
    rewrite (runtime_global_fun _ _ _ _ _ z u Hg H) in *
  | H : _ = Some (DADT _) |- context [sub ?z ?u _] =>
    rewrite (runtime_global_adt _ _ _ z u Hg H) in *
  | H : _ = Some (DOADT _ _) |- context [sub ?z ?u _] =>
    rewrite (runtime_global_dom _ _ _ _ z u Hg H) in *
  end.
  all: try solve [destruct b; eauto 4 using trace_subst_lc with runtime_rules].
  all: try solve [eauto 4 using trace_subst_lc with runtime_rules].
  all: repeat multimatch goal with
  | H : runtime_typing ?S _ ?e _ ?τ |- _ =>
      first [
        match goal with Hl : lc e |- _ => fail 1 | _ =>
          let Hl := fresh "Hl" in pose proof (proj1 (proj1 (runtime_validity S Hg) _ _ _ _ H)) as Hl
        end
      | match goal with Ht : lc τ |- _ => fail 1 | _ =>
          let Ht := fresh "Ht" in pose proof (proj2 (proj1 (runtime_validity S Hg) _ _ _ _ H)) as Ht
        end ]
  | H : runtime_kinding ?S _ ?τ _ |- _ =>
      match goal with Ht : lc τ |- _ => fail 1 | _ =>
        let Ht := fresh "Ht" in pose proof (proj2 (runtime_validity S Hg) _ _ _ H) as Ht
      end
  end.
  all: repeat match goal with
  | H : forall x, x ∉ ?L -> runtime_typing ?S _ ?e _ ?τ |- _ =>
      let Hl := fresh "Hbodylc" in let Ht := fresh "Hbodytylc" in
      assert (Hl : forall x, x ∉ L -> lc e) by
        (intros x Hx; exact (proj1 (proj1 (runtime_validity S Hg) _ _ _ _ (H x Hx))));
      assert (Ht : forall x, x ∉ L -> lc τ) by
        (intros x Hx; exact (proj2 (proj1 (runtime_validity S Hg) _ _ _ _ (H x Hx))));
      clear H
  | H : forall x, x ∉ ?L -> runtime_kinding ?S _ ?τ _ |- _ =>
      let Ht := fresh "Hbodylc" in
      assert (Ht : forall x, x ∉ L -> lc τ) by
        (intros x Hx; exact (proj2 (runtime_validity S Hg) _ _ _ (H x Hx)));
      clear H
  end.
  all: try match goal with H : lc (EPi _ _ _) |- _ => trace_invert H end.
  all: try solve [match goal with H : ovalty (EBoxedInj _ ?ω _) ?ω |- _ =>
    rewrite (trace_core_sub_otval ω _ _ (proj2 (trace_ovalty_type _ _ H))); now constructor
    end].
  all: try solve [destruct b; eauto 4 with runtime_rules].
  all: try runtime_open_sub.
  all: try solve [eauto 4 using trace_subst_lc, trace_body_substitution,
    trace_core_eq_sub, trace_core_obliv_sub with runtime_rules].
  - destruct (trace_cofinite_sub_open τ1 L z u Hbodytylc H1) as (M & Hopen).
    edestruct (runtime_substitute_tbody Σ Γ Γ' z u l2 τ2 e l1
      (fun x => run τ1 (EFVar x)) (fun x => run (under_atom z τ1 u) (EFVar x))
      L M) as (N & HN); eauto.
    + intros. symmetry. auto.
    + eapply RTAbs; eassumption.
  - destruct (trace_cofinite_sub_open τ2 L z u Hbodytylc H1) as (M & Hopen).
    edestruct (runtime_substitute_tbody Σ Γ Γ' z u l1 τ1 e2 l2
      (fun x => run τ2 (EFVar x)) (fun x => run (under_atom z τ2 u) (EFVar x))
      L M) as (N & HN); eauto.
    + intros. symmetry. auto.
    + eapply RTLet; eassumption.
  - destruct b; exact (RTProj Σ Γ' l _ (sub z u e) (sub z u τ1) (sub z u τ2) H).
  - rewrite (trace_subst_open τ Lclosed z u (ELit true) Hclosed) in H0 by (eauto with trace_lc).
    rewrite (trace_subst_open τ Lclosed z u (ELit false) Hclosed) in H1 by (eauto with trace_lc).
    autorewrite with trace_open in H0, H1.
    eapply RTIf; eauto using trace_body_substitution.
  - assert (Hmot : forall b x, x <> z ->
      sub z u (run τ (EInj false b (ESum false τ1 τ2) (EFVar x))) =
      run (under_atom z τ u) (EInj false b (ESum false (sub z u τ1) (sub z u τ2)) (EFVar x))).
    { intros b x Hneq.
      rewrite (trace_subst_open τ Lclosed z u _ Hclosed) by (eauto with trace_lc).
      autorewrite with trace_open.
      assert (Hb : (z =? x)%string = false) by (apply String.eqb_neq; congruence).
      now rewrite Hb. }
    destruct (runtime_substitute_tbody Σ Γ Γ' z u false τ1 e1 l1
      (fun x => run τ (EInj false true (ESum false τ1 τ2) (EFVar x)))
      (fun x => run (under_atom z τ u)
        (EInj false true (ESum false (sub z u τ1) (sub z u τ2)) (EFVar x))) L1 ∅ H3 H2 Hbodylc0
      (fun x _ _ Hneq => Hmot true x Hneq) (fun x Hx D HC => H0 x Hx D z u H2 HC))
      as (N1 & Hleft).
    destruct (runtime_substitute_tbody Σ Γ Γ' z u false τ2 e2 l2
      (fun x => run τ (EInj false false (ESum false τ1 τ2) (EFVar x)))
      (fun x => run (under_atom z τ u)
        (EInj false false (ESum false (sub z u τ1) (sub z u τ2)) (EFVar x))) L2 ∅ H3 H2 Hbodylc
      (fun x _ _ Hneq => Hmot false x Hneq) (fun x Hx D HC => H1 x Hx D z u H2 HC))
      as (N2 & Hright).
    eapply RTCase; eauto using trace_body_substitution.
  - destruct (runtime_substitute_tbody Σ Γ Γ' z u l0 τ1 e1 l1
      (fun _ => τ) (fun _ => sub z u τ) L1 ∅ H3 H2 Hbodylc0
      (fun _ _ _ _ => eq_refl) (fun x Hx D HC => H0 x Hx D z u H2 HC))
      as (N1 & Hleft).
    destruct (runtime_substitute_tbody Σ Γ Γ' z u l0 τ2 e2 l2
      (fun _ => τ) (fun _ => sub z u τ) L2 ∅ H3 H2 Hbodylc
      (fun _ _ _ _ => eq_refl) (fun x Hx D HC => H1 x Hx D z u H2 HC))
      as (N2 & Hright).
    eapply RTCaseNoDep; eauto using trace_subst_lc.
  - destruct (runtime_substitute_tbody Σ Γ Γ' z u false τ1 e1 l1
      (fun _ => τ) (fun _ => sub z u τ) L1 ∅ H3 H2 Hbodylc0
      (fun _ _ _ _ => eq_refl) (fun x Hx D HC => H0 x Hx D z u H2 HC))
      as (N1 & Hleft).
    destruct (runtime_substitute_tbody Σ Γ Γ' z u false τ2 e2 l2
      (fun _ => τ) (fun _ => sub z u τ) L2 ∅ H3 H2 Hbodylc
      (fun _ _ _ _ => eq_refl) (fun x Hx D HC => H1 x Hx D z u H2 HC))
      as (N2 & Hright).
    eapply RTOCase; eauto using trace_subst_lc.
  - edestruct (runtime_substitute_kbody Σ Γ Γ' z u l τ1 τ2 κ2 L) as (N & HN);
      eauto.
    eapply RKPi; eassumption.
  - edestruct (runtime_substitute_kbody Σ Γ Γ' z u false τ1' τ1 KObliv L1) as (N1 & HN1); eauto.
    edestruct (runtime_substitute_kbody Σ Γ Γ' z u false τ2' τ2 KObliv L2) as (N2 & HN2); eauto.
    eapply RKCase; eassumption.
  - edestruct (runtime_substitute_kbody Σ Γ Γ' z u false τ' τ KObliv L) as (N & HN); eauto.
    eapply RKLet; eassumption.
Qed.

Local Hint Constructors pared : trace_parallel.

Local Lemma trace_step_pared Σ e e' :
  step Σ e e' -> lc e -> pared Σ e e'.
Proof.
  intros Hs. induction Hs; intros Hl.
  all: try solve [
    match goal with H : ectx _ |- _ =>
      destruct H; cbn in *; trace_lc_children; eauto 7 with trace_parallel
    end
  | match goal with H : lectx _ |- _ =>
      destruct H; cbn in *; trace_lc_children; eauto 7 with trace_parallel
    end ].
  all: trace_lc_children.
  all: try solve [eauto 7 with trace_parallel trace_core].
  destruct (trace_le_context_lc _ _ v1 H Hl) as [Harg _].
  trace_lc_children.
  destruct H; cbn in *; trace_lc_children; eauto 7 with trace_parallel.
  eapply (ROIfCase Σ b v1 v2 e1 e2 v1 v2 e1 e2 L1 L2); eauto with trace_parallel.
Qed.

Local Lemma trace_step_conversion Σ e e' :
  gctx_typing Σ -> step Σ e e' -> lc e -> core_eq Σ e e'.
Proof. eauto using trace_step_pared, trace_pared_core_eq. Qed.

Local Lemma runtime_singleton_substitution Σ l A z u :
  sub z u A = A ->
  runtime_typing Σ ∅ u l A ->
  runtime_substitution_context Σ ({[z := (l, A)]}) ∅ z u.
Proof.
  intros HA Hu. split.
  - intros k T H. rewrite lookup_singleton_eq in H. inversion H; subst.
    now rewrite HA.
  - intros x k T Hneq H. rewrite lookup_singleton_ne in H by congruence.
    discriminate.
Qed.

Local Lemma runtime_open_typing Σ (a d : binder) L u k A l :
  gctx_typing Σ ->
  runtime_typing Σ ∅ u k A ->
  (forall x, x ∉ L -> runtime_typing Σ ({[x := (k, A)]})
    (run a (EFVar x)) l (run d (EFVar x))) ->
  runtime_typing Σ ∅ (run a u) l (run d u).
Proof.
  intros Hg Hu Hb.
  destruct (proj1 (runtime_validity Σ Hg) _ _ _ _ Hu) as [Hlu HlA].
  destruct (trace_subst_fresh A HlA u) as (m & HA).
  destruct (abstract_after_read a) as (na & Ha).
  destruct (abstract_after_read d) as (nd & Hd).
  destruct (trace_fresh L (m + na + nd)) as (z & Hfresh & Hlen).
  rewrite <- (Ha z ltac:(lia)), <- (Hd z ltac:(lia)).
  exact (proj1 (runtime_substitution Σ Hg) _ _ _ _ (Hb z Hfresh)
    ∅ z u Hlu (runtime_singleton_substitution Σ k A z u (HA z ltac:(lia)) Hu)).
Qed.

Local Lemma runtime_open_kinding Σ (a : binder) L u A κ :
  gctx_typing Σ ->
  runtime_typing Σ ∅ u false A ->
  (forall x, x ∉ L -> runtime_kinding Σ ({[x := (false, A)]}) (run a (EFVar x)) κ) ->
  runtime_kinding Σ ∅ (run a u) κ.
Proof.
  intros Hg Hu Hb.
  destruct (proj1 (runtime_validity Σ Hg) _ _ _ _ Hu) as [Hlu HlA].
  destruct (trace_subst_fresh A HlA u) as (m & HA).
  destruct (abstract_after_read a) as (na & Ha).
  destruct (trace_fresh L (m + na)) as (z & Hfresh & Hlen).
  rewrite <- (Ha z ltac:(lia)).
  exact (proj2 (runtime_substitution Σ Hg) _ _ _ (Hb z Hfresh)
    ∅ z u Hlu (runtime_singleton_substitution Σ false A z u (HA z ltac:(lia)) Hu)).
Qed.

Local Lemma runtime_open_constant_typing Σ (a : binder) L u k A l τ :
  gctx_typing Σ ->
  runtime_typing Σ ∅ u k A ->
  (forall x, x ∉ L -> runtime_typing Σ ({[x := (k, A)]}) (run a (EFVar x)) l τ) ->
  runtime_typing Σ ∅ (run a u) l τ.
Proof.
  intros Hg Hu Hb.
  destruct (proj1 (runtime_validity Σ Hg) _ _ _ _ Hu) as [Hlu HlA].
  destruct (trace_fresh L 0) as (x & Hx & _).
  pose proof (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ (Hb x Hx))) as Hlcτ.
  destruct (trace_subst_fresh A HlA u) as (m & HA).
  destruct (trace_subst_fresh τ Hlcτ u) as (n & Hτ).
  destruct (abstract_after_read a) as (na & Ha).
  destruct (trace_fresh L (m + n + na)) as (z & Hfresh & Hlen).
  rewrite <- (Ha z ltac:(lia)), <- (Hτ z ltac:(lia)).
  exact (proj1 (runtime_substitution Σ Hg) _ _ _ _ (Hb z Hfresh)
    ∅ z u Hlu (runtime_singleton_substitution Σ k A z u (HA z ltac:(lia)) Hu)).
Qed.

Local Lemma runtime_fresh_motive_subst (a : binder) u :
  locally_closed_body a ->
  exists n, forall z, n < String.length z -> under_atom z a u = a.
Proof.
  intros (L & Hbody).
  assert (Hlc : lc (EPi false EUnitT a)).
  { eapply LCPi; [exact Hbody | constructor]. }
  destruct (trace_subst_fresh _ Hlc u) as (n & Hfresh).
  exists n. intros z Hz.
  pose proof (f_equal view (Hfresh z Hz)) as E.
  autorewrite with trace_open trace_view in E.
  injection E as Ebody. exact Ebody.
Qed.

Local Lemma runtime_open_public_branch Σ A B b (a motive : binder) L v l :
  gctx_typing Σ -> lc A -> lc B -> locally_closed_body motive ->
  runtime_typing Σ ∅ v false (if b then A else B) ->
  (forall x, x ∉ L ->
    runtime_typing Σ ({[x := (false, if b then A else B)]})
      (run a (EFVar x)) l
      (run motive (EInj false b (ESum false A B) (EFVar x)))) ->
  runtime_typing Σ ∅ (run a v) l
    (run motive (EInj false b (ESum false A B) v)).
Proof.
  intros Hg Hla Hlb Hm Hv Hbody.
  pose proof (proj1 (proj1 (runtime_validity Σ Hg) _ _ _ _ Hv)) as Hlv.
  destruct (runtime_fresh_motive_subst motive v Hm) as (nm & Hfresh).
  destruct (trace_subst_fresh A Hla v) as (na & HA).
  destruct (trace_subst_fresh B Hlb v) as (nb & HB).
  destruct (abstract_after_read a) as (nr & Hr).
  destruct Hm as (M & HM).
  destruct (trace_fresh L (na + nb + nm + nr)) as (x & Hx & Hlen).
  assert (Harg : sub x v (if b then A else B) = (if b then A else B))
    by (destruct b; [apply HA | apply HB]; lia).
  pose proof (proj1 (runtime_substitution Σ Hg) _ _ _ _ (Hbody x Hx)
    ∅ x v Hlv (runtime_singleton_substitution _ _ _ _ _ Harg Hv)) as H.
  rewrite (trace_subst_open motive M x v _ HM) in H by eauto with trace_lc.
  autorewrite with trace_open in H.
  rewrite String.eqb_refl, HA, HB, Hfresh in H by lia.
  now rewrite (Hr x ltac:(lia)) in H.
Qed.

Local Lemma runtime_typed_public_injection Σ Γ b ann v l A :
  gctx_typing Σ ->
  runtime_typing Σ Γ (EInj false b ann v) l A ->
  exists C D, ann = ESum false C D /\
    core_eq Σ ann A /\ runtime_typing Σ Γ v l (if b then C else D).
Proof.
  intros Hg H.
  remember (EInj false b ann v) as e eqn:E in H.
  induction H; trace_discriminate.
  - exists τ1, τ2. split; [reflexivity |].
    split; [apply trace_core_eq_refl | exact H].
  - destruct (IHruntime_typing eq_refl) as (C & D & Hann & Heq & Hv).
    exists C, D. split; [exact Hann |]. split.
    + eapply trace_core_eq_trans; eassumption.
    + eapply RTConv; [exact Hv | apply trace_core_eq_refl | | assumption].
      exact (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ Hv)).
Qed.

Local Lemma runtime_public_case_branch Σ A B b ann v (a motive : binder) L l :
  gctx_typing Σ -> locally_closed_body motive ->
  runtime_typing Σ ∅ (EInj false b ann v) false (ESum false A B) ->
  (forall x, x ∉ L ->
    runtime_typing Σ ({[x := (false, if b then A else B)]})
      (run a (EFVar x)) l
      (run motive (EInj false b (ESum false A B) (EFVar x)))) ->
  runtime_typing Σ ∅ (run a v) l (run motive (EInj false b ann v)).
Proof.
  intros Hg (M & HM) Hscr Hbody.
  destruct (proj1 (runtime_validity Σ Hg) _ _ _ _ Hscr) as [Hlc Hsum].
  assert (Hactual : lc ann /\ lc v).
  { pose proof Hlc as H. trace_invert H. auto. }
  destruct Hactual as [Hann Hlv].
  assert (Hcomponents : lc A /\ lc B).
  { pose proof Hsum as H. trace_invert H. auto. }
  destruct Hcomponents as [HA HB].
  destruct (runtime_typed_public_injection _ _ _ _ _ _ _ Hg Hscr)
    as (C & D & Heq & Htypes & Hv).
  subst ann.
  destruct (trace_sum_eq_inv _ _ _ _ _ _ _ Hg Htypes) as (_ & HCA & HDB).
  assert (Harg : runtime_typing Σ ∅ v false (if b then A else B)).
  { eapply RTConv; [exact Hv | | | reflexivity].
    - destruct b; assumption.
    - destruct b; assumption. }
  eapply RTConv.
  - eapply runtime_open_public_branch; [exact Hg | exact HA | exact HB | exists M; exact HM | exact Harg | exact Hbody].
  - eapply (trace_core_eq_open Σ motive motive _ _ M M); try assumption.
    + constructor; assumption.
    + intros; apply trace_core_eq_refl.
    + apply trace_ceq_inj.
      * exact Hsum.
      * exact Hlv.
      * now apply trace_core_eq_sym.
      * apply trace_core_eq_refl.
  - eapply (trace_open_lc M motive); eassumption.
  - destruct l; reflexivity.
Qed.

Local Lemma runtime_label_weaken Σ Γ e l l' A :
  gctx_typing Σ -> l ⊑ l' ->
  runtime_typing Σ Γ e l A -> runtime_typing Σ Γ e l' A.
Proof.
  intros Hg Hl H. eapply RTConv.
  - exact H.
  - apply trace_core_eq_refl.
  - exact (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)).
  - exact Hl.
Qed.

Local Lemma runtime_public_case_reduction Σ b ann v a d l T :
  gctx_typing Σ ->
  runtime_typing Σ ∅ (ECase false (EInj false b ann v) a d) l T ->
  runtime_typing Σ ∅ (if b then run a v else run d v) l T.
Proof.
  intros Hg H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (ECase false (EInj false b ann v) a d) as e eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - destruct b; cbn.
    + eapply runtime_label_weaken with (l := l1).
      * exact Hg.
      * destruct l1, l2; reflexivity.
      * eapply (runtime_public_case_branch Σ τ1 τ2); eassumption.
    + eapply runtime_label_weaken with (l := l2).
      * exact Hg.
      * destruct l1, l2; reflexivity.
      * eapply (runtime_public_case_branch Σ τ1 τ2); eassumption.
  - destruct (runtime_typed_public_injection _ _ _ _ _ _ _ Hg H)
      as (C & D & -> & Hsum & Hv).
    destruct (trace_sum_eq_inv _ _ _ _ _ _ _ Hg Hsum) as (_ & H1' & H2').
    pose proof (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)) as Hkind.
    trace_invert Hkind.
    assert (Harg : runtime_typing Σ ∅ v l0 (if b then τ1 else τ2)).
    { eapply RTConv; [exact Hv | destruct b; assumption | destruct b; assumption |].
      destruct l0; reflexivity. }
    destruct b; cbn.
    + eapply runtime_label_weaken with (l := l1).
      * exact Hg.
      * destruct l0, l1, l2; reflexivity.
      * eapply (runtime_open_constant_typing Σ a L1 v l0 τ1); eassumption.
    + eapply runtime_label_weaken with (l := l2).
      * exact Hg.
      * destruct l0, l1, l2; reflexivity.
      * eapply (runtime_open_constant_typing Σ d L2 v l0 τ2); eassumption.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_ovalty_typing Σ Γ v τ :
  ovalty v τ -> runtime_typing Σ Γ v false τ.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - eapply RTPair; [eassumption | eassumption | reflexivity].
  - apply RTBoxedInj. now constructor.
Qed.

Local Lemma runtime_ovalty_cast Σ Γ v τ T :
  ovalty v τ -> core_eq Σ τ T -> lc T -> runtime_typing Σ Γ v false T.
Proof.
  intros Hval Heq Hlc.
  eapply RTConv; [eapply runtime_ovalty_typing; exact Hval | exact Heq | exact Hlc | reflexivity].
Qed.

Local Lemma runtime_boxed_injection Σ Γ b v ω l τ :
  runtime_typing Σ Γ (EBoxedInj b ω v) l τ ->
  ovalty (EBoxedInj b ω v) ω /\ core_eq Σ ω τ.
Proof.
  intros H.
  remember (EBoxedInj b ω v) as e eqn:E in H.
  induction H; trace_discriminate.
  - split; [assumption | apply trace_core_eq_refl].
  - destruct (IHruntime_typing eq_refl) as (Hval & Heq).
    split; [exact Hval | eapply trace_core_eq_trans; eassumption].
Qed.

Local Lemma runtime_oblivious_case_reduction Σ b ω1 ω2 v a d v1 v2 l T :
  gctx_typing Σ ->
  ovalty v1 ω1 -> ovalty v2 ω2 ->
  runtime_typing Σ ∅ (ECase true (EBoxedInj b (ESum true ω1 ω2) v) a d) l T ->
  runtime_typing Σ ∅
    (EIte true (EBoxedLit b)
      (if b then run a v else run a v1)
      (if b then run d v2 else run d v)) l T.
Proof.
  intros Hg Hval1 Hval2 H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (ECase true (EBoxedInj b (ESum true ω1 ω2) v) a d) as e eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - destruct (runtime_boxed_injection _ _ _ _ _ _ _ H) as (Hval & Hsum).
    trace_invert Hval.
    destruct (trace_sum_eq_inv _ _ _ _ _ _ _ Hg Hsum) as (_ & Heq1 & Heq2).
    pose proof (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)) as Hτ.
    trace_invert Hτ.
    assert (Hv1 : runtime_typing Σ ∅ v1 false τ1) by eauto using runtime_ovalty_cast.
    assert (Hv2 : runtime_typing Σ ∅ v2 false τ2) by eauto using runtime_ovalty_cast.
    assert (Hv : runtime_typing Σ ∅ v false (if b then τ1 else τ2)).
    { destruct b; cbn in *; eauto using runtime_ovalty_cast. }
    destruct b; cbn in *; eapply RTOIf.
    + constructor.
    + eapply (runtime_open_constant_typing Σ a L1 v false τ1); eassumption.
    + eapply (runtime_open_constant_typing Σ d L2 v2 false τ2); eassumption.
    + assumption.
    + constructor.
    + eapply (runtime_open_constant_typing Σ a L1 v1 false τ1); eassumption.
    + eapply (runtime_open_constant_typing Σ d L2 v false τ2); eassumption.
    + assumption.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_mux_reduction Σ Γ b v1 v2 l T :
  runtime_typing Σ Γ (EMux (EBoxedLit b) v1 v2) l T ->
  runtime_typing Σ Γ (if b then v1 else v2) l T.
Proof.
  intros H.
  remember (EMux (EBoxedLit b) v1 v2) as e eqn:E in H.
  induction H; trace_discriminate.
  - destruct b; assumption.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_canonical_obliv Σ Γ v l τ :
  gctx_typing Σ -> runtime_typing Σ Γ v l τ ->
  l = false -> wval v -> core_obliv Σ τ ->
  exists ω, ovalty v ω /\ core_eq Σ τ ω.
Proof.
  intros Hg H. induction H; intros Hl Hv Ho; subst.
  all: try solve [trace_invert Hv].
  all: try solve [
    eexists; split;
      [first [apply OTUnit | apply OTOBool | eassumption] | apply trace_core_eq_refl] ].
  all: try solve [
    exfalso;
    let Hbad := fresh "Hbad" in
    pose proof (trace_core_obliv_symbol _ _ _ Hg Ho ltac:(unfold trace_type_symbol_of;
      autorewrite with trace_view; try match goal with
      | H : _ = Some (DADT _) |- _ => rewrite H
      end; reflexivity)) as Hbad;
    intuition discriminate ].
  - destruct l1, l2; cbn in *; try discriminate.
    trace_invert Hv.
    destruct (trace_core_obliv_prod _ _ _ Hg Ho) as [Ho1 Ho2].
    edestruct IHruntime_typing1 as (ω1 & Hω1 & He1); [reflexivity | eassumption | exact Ho1 |].
    edestruct IHruntime_typing2 as (ω2 & Hω2 & He2); [reflexivity | eassumption | exact Ho2 |].
    exists (EProd ω1 ω2). split; [now constructor|].
    eapply trace_ceq_prod.
    + exact (trace_core_obliv_lc _ _ Hg Ho1).
    + exact (trace_otval_lc _ (proj2 (trace_ovalty_type _ _ Hω2))).
    + exact He1.
    + exact He2.
  - discriminate Hl.
  - destruct l'; cbn in *; try contradiction.
    destruct (IHruntime_typing eq_refl Hv) as (ω & Hω & Heq).
    { eapply trace_core_obliv_transport; eassumption. }
    exists ω. split; [exact Hω |].
    eapply trace_core_eq_trans; [apply trace_core_eq_sym; eassumption | exact Heq].
Qed.

Local Lemma runtime_mux_compatible Σ Γ τ v v' :
  gctx_typing Σ -> core_obliv Σ τ ->
  runtime_typing Σ Γ v false τ -> runtime_typing Σ Γ v' false τ ->
  wval v -> wval v' -> v ≈ v'.
Proof.
  intros Hg Ho H1 H2 Hv Hv'.
  destruct (runtime_canonical_obliv _ _ _ _ _ Hg H1 eq_refl Hv Ho) as (ω & Hw & Heq).
  destruct (runtime_canonical_obliv _ _ _ _ _ Hg H2 eq_refl Hv' Ho) as (ω' & Hw' & Heq').
  assert (ω = ω') as <-.
  { eapply trace_core_otval_eq; [exact Hg | | |].
    - exact (proj2 (trace_ovalty_type _ _ Hw)).
    - exact (proj2 (trace_ovalty_type _ _ Hw')).
    - eapply trace_core_eq_trans; [apply trace_core_eq_sym; exact Heq | exact Heq']. }
  eauto using trace_ovalty_same.
Qed.

Local Definition runtime_checked Σ Γ e :=
  (exists l τ, runtime_typing Σ Γ e l τ) \/
  (exists κ, runtime_kinding Σ Γ e κ) \/ (exists X, e = EGVar X).

Local Lemma runtime_frame_checked Σ Γ E e :
  ectx E -> runtime_checked Σ Γ (E e) -> runtime_checked Σ Γ e.
Proof.
  intros HE [(l & τ & Ht) | [(κ & Hk) | (X & HX)]].
  - remember (E e) as t eqn:Et in Ht.
    induction Ht; try solve [eauto].
    all: destruct HE; trace_discriminate; unfold runtime_checked; eauto 8.
  - remember (E e) as t eqn:Et in Hk.
    induction Hk; try solve [eauto].
    all: destruct HE; trace_discriminate; unfold runtime_checked; eauto 8.
  - destruct HE; trace_discriminate.
Qed.

Local Lemma runtime_focus_checked Σ Γ e f :
  trace_focus e f -> runtime_checked Σ Γ e -> runtime_checked Σ Γ f.
Proof. induction 1; eauto using runtime_frame_checked. Qed.

Local Lemma runtime_typing_mux Σ Γ e v1 v2 l τ :
  runtime_typing Σ Γ (EMux e v1 v2) l τ ->
  exists σ, runtime_typing Σ Γ v1 false σ /\
    runtime_typing Σ Γ v2 false σ /\ core_obliv Σ σ.
Proof.
  intros H.
  remember (EMux e v1 v2) as t eqn:E in H.
  induction H; trace_discriminate; eauto 8.
Qed.

Local Lemma runtime_typing_ocase Σ Γ e a d l τ :
  runtime_typing Σ Γ (ECase true e a d) l τ -> exists σ, runtime_typing Σ Γ e false σ.
Proof.
  intros H.
  remember (ECase true e a d) as t eqn:E in H.
  induction H; trace_discriminate; eauto.
Qed.

Local Lemma runtime_typed_ready Σ Γ e l τ :
  gctx_typing Σ -> runtime_typing Σ Γ e l τ -> trace_ready e.
Proof.
  intros Hg Ht.
  assert (Hchecked : runtime_checked Σ Γ e) by (left; eauto).
  split.
  - intros b v1 v2 Hf Hv1 Hv2.
    destruct (runtime_focus_checked _ _ _ _ Hf Hchecked) as [(l' & T & H)|[(κ & H)|(X & HX)]].
    + destruct (runtime_typing_mux _ _ _ _ _ _ _ H) as (T' & H1 & H2 & H3).
      eapply runtime_mux_compatible; eassumption.
    + remember (EMux (EBoxedLit b) v1 v2) as t eqn:Et in H.
      exfalso. induction H; trace_discriminate; auto.
    + trace_discriminate.
  - intros b ω1 ω2 v a a' Hf.
    destruct (runtime_focus_checked _ _ _ _ Hf Hchecked) as [(l' & T & H)|[(κ & H)|(X & HX)]].
    + destruct (runtime_typing_ocase _ _ _ _ _ _ _ H) as (T' & H').
      destruct (runtime_boxed_injection _ _ _ _ _ _ _ H') as (Hval & _).
      trace_invert Hval. assumption.
    + remember (ECase true (EBoxedInj b (ESum true ω1 ω2) v) a a') as t eqn:Et in H.
      exfalso. induction H; trace_discriminate; auto.
    + trace_discriminate.
Qed.


Local Lemma trace_runtime_preservation_suffices Σ e f τ σ :
  (forall a u, lc u -> lc (run a u) -> locally_closed_body a) ->
  (forall p q l T, runtime_typing Σ ∅ p l T -> step Σ p q ->
    exists m U, runtime_typing Σ ∅ q m U) ->
  Σ; e ▷ τ -> Σ; f ▷ σ -> e ≈ f ->
  trace_indistinguishable Σ e f.
Proof.
  intros Hbody Hpres [Hg He] [_ Hf] Hrel.
  destruct (trace_runtime_typing Σ Hg Hbody) as [Htyped _].
  assert (Hready : forall p l T, runtime_typing Σ ∅ p l T -> trace_always_ready Σ p).
  { intros p l T Ht n q Hn. revert l T Ht.
    induction Hn as [x|n x y z Hxy Hyz IH]; intros l T Ht.
    - eapply runtime_typed_ready; eassumption.
    - destruct (Hpres x y l T Ht Hxy) as (m & U & Hy).
      exact (IH m U Hy). }
  apply trace_all_if_ready; try assumption.
  - eapply (proj1 (trace_typing_lc Σ)); exact He.
  - eapply (proj1 (trace_typing_lc Σ)); exact Hf.
  - eapply Hready, Htyped, He.
  - eapply Hready, Htyped, Hf.
Qed.

Local Lemma runtime_convert_type Σ Γ e l A T :
  gctx_typing Σ ->
  runtime_typing Σ Γ e l A -> core_eq Σ A T ->
  runtime_typing Σ Γ e l T.
Proof.
  intros Hg H Heq. eapply RTConv.
  - exact H.
  - exact Heq.
  - apply (trace_core_eq_lc Σ A T Hg Heq).
    exact (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)).
  - destruct l; reflexivity.
Qed.

Local Lemma runtime_abstraction_type Σ Γ b A (a : binder) l T :
  gctx_typing Σ ->
  runtime_typing Σ Γ (EAbs b A a) l T ->
  exists (d : binder) (L : aset),
    (forall x, x ∉ L ->
      runtime_typing Σ (<[x := (b, A)]> Γ) (run a (EFVar x)) l (run d (EFVar x))) /\
    core_eq Σ (EPi b A d) T.
Proof.
  intros Hg H. remember (EAbs b A a) as e eqn:E in H.
  induction H; trace_discriminate.
  - exists τ1, L. split; [assumption | apply trace_core_eq_refl].
  - destruct (IHruntime_typing eq_refl) as (d & L & Hbody & Heq).
    exists d, L. split.
    + intros x Hx. eapply runtime_label_weaken; eauto.
    + eapply trace_core_eq_trans; eassumption.
Qed.

Local Lemma runtime_beta_contract Σ b b' A B (a d : binder) v l :
  gctx_typing Σ ->
  runtime_typing Σ ∅ (EAbs b A a) l (EPi b' B d) ->
  runtime_typing Σ ∅ v b' B ->
  runtime_typing Σ ∅ (run a v) l (run d v).
Proof.
  intros Hg Hf Hv.
  destruct (runtime_abstraction_type _ _ _ _ _ _ _ Hg Hf) as (t & Lt & Ht & Hpi).
  destruct (trace_pi_eq_inv _ _ _ _ _ _ _ Hg Hpi) as (<- & Hdomain & Leq & Heq).
  destruct (proj1 (runtime_validity Σ Hg) _ _ _ _ Hv) as [Hlv _].
  pose proof (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ Hf)) as Hd.
  trace_invert Hd.
  eapply runtime_convert_type; [exact Hg| |].
  - eapply (runtime_open_typing Σ a t Lt v b A l).
    + exact Hg.
    + eapply runtime_convert_type; [exact Hg | exact Hv | now apply trace_core_eq_sym].
    + exact Ht.
  - eapply (trace_core_eq_open Σ t d v v Leq L).
    + exact Hg.
    + exact Hlv.
    + exact H0.
    + exact Heq.
    + apply trace_core_eq_refl.
Qed.

Local Lemma runtime_application_reduction Σ b A (a : binder) v l T :
  gctx_typing Σ ->
  runtime_typing Σ ∅ (EApp (EAbs b A a) v) l T ->
  runtime_typing Σ ∅ (run a v) l T.
Proof.
  intros Hg H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (EApp (EAbs b A a) v) as e eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - eapply runtime_beta_contract; eassumption.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_let_reduction Σ (a : binder) v l T :
  gctx_typing Σ ->
  runtime_typing Σ ∅ (ELet v a) l T ->
  runtime_typing Σ ∅ (run a v) l T.
Proof.
  intros Hg H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (ELet v a) as e eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - eapply runtime_label_weaken with (l := l2).
    + exact Hg.
    + destruct l1, l2; reflexivity.
    + eapply runtime_open_typing; eassumption.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_pair_type Σ Γ a d l T :
  gctx_typing Σ -> runtime_typing Σ Γ (EPair a d) l T ->
  exists A B, runtime_typing Σ Γ a l A /\ runtime_typing Σ Γ d l B /\
    core_eq Σ (EProd A B) T.
Proof.
  intros Hg H. remember (EPair a d) as e eqn:E in H.
  induction H; trace_discriminate.
  - exists τ1, τ2. split; [|split].
    + eapply runtime_label_weaken with (l := l1);
        [exact Hg | destruct l1, l2; reflexivity | eassumption].
    + eapply runtime_label_weaken with (l := l2);
        [exact Hg | destruct l1, l2; reflexivity | eassumption].
    + apply trace_core_eq_refl.
  - destruct (IHruntime_typing eq_refl) as (A & B & Ha & Hd & Heq).
    exists A, B. split; [|split].
    + eapply runtime_label_weaken; eassumption.
    + eapply runtime_label_weaken; eassumption.
    + eapply trace_core_eq_trans; eassumption.
Qed.

Local Lemma runtime_projection_reduction Σ Γ b a d l T :
  gctx_typing Σ ->
  runtime_typing Σ Γ (EProj b (EPair a d)) l T ->
  runtime_typing Σ Γ (if b then a else d) l T.
Proof.
  intros Hg H. remember (EProj b (EPair a d)) as e eqn:E in H.
  induction H; trace_discriminate.
  - destruct (runtime_pair_type _ _ _ _ _ _ Hg H) as (A & B & Ha & Hd & Hprod).
    destruct (trace_prod_eq_inv _ _ _ _ _ Hg Hprod) as [Heq1 Heq2].
    destruct b; cbn; eapply runtime_convert_type; eassumption.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_fold_type Σ Γ X v l T :
  gctx_typing Σ -> runtime_typing Σ Γ (EFold X v) l T ->
  exists U, Σ !! X = Some (DADT U) /\ runtime_typing Σ Γ v l U /\ core_eq Σ (EGVar X) T.
Proof.
  intros Hg H. remember (EFold X v) as e eqn:E in H.
  induction H; trace_discriminate.
  - exists τ. split; [assumption|]. split; [assumption | apply trace_core_eq_refl].
  - destruct (IHruntime_typing eq_refl) as (U & Hdef & Hv & Heq).
    exists U. split; [exact Hdef|]. split.
    + eapply runtime_label_weaken; eassumption.
    + eapply trace_core_eq_trans; eassumption.
Qed.

Local Lemma runtime_unfold_reduction Σ Γ X Y v l T :
  gctx_typing Σ ->
  runtime_typing Σ Γ (EUnfold X (EFold Y v)) l T ->
  runtime_typing Σ Γ v l T.
Proof.
  intros Hg H. remember (EUnfold X (EFold Y v)) as e eqn:E in H.
  induction H; trace_discriminate.
  - destruct (runtime_fold_type _ _ _ _ _ _ Hg H0) as (U & Hdef & Hv & Heq).
    assert (Htag : SymbolAdt Y = SymbolAdt X).
    { eapply (trace_type_symbol_eq Σ (EGVar Y) (EGVar X)); try assumption;
      unfold trace_type_symbol_of; rewrite view_EGVar;
      first [now rewrite Hdef | now rewrite H]. }
    inversion Htag; subst Y.
    pose proof (eq_trans (eq_sym H) Hdef) as HU. now inversion HU; subst.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_if_reduction Σ Γ b a d l T :
  gctx_typing Σ ->
  runtime_typing Σ Γ (EIte false (ELit b) a d) l T ->
  runtime_typing Σ Γ (if b then a else d) l T.
Proof.
  intros Hg H. remember (EIte false (ELit b) a d) as e eqn:E in H.
  induction H; trace_discriminate.
  - destruct b; cbn.
    + eapply runtime_label_weaken; [exact Hg | | exact H0].
      destruct l1, l2; reflexivity.
    + eapply runtime_label_weaken; [exact Hg | | exact H1].
      destruct l1, l2; reflexivity.
  - destruct b; cbn.
    + eapply runtime_label_weaken; [exact Hg | | exact H0].
      destruct l0, l1, l2; reflexivity.
    + eapply runtime_label_weaken; [exact Hg | | exact H1].
      destruct l0, l1, l2; reflexivity.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_sec_reduction Σ Γ b l T :
  gctx_typing Σ ->
  runtime_typing Σ Γ (ESec (ELit b)) l T ->
  runtime_typing Σ Γ (EBoxedLit b) l T.
Proof.
  intros Hg H. remember (ESec (ELit b)) as e eqn:E in H.
  induction H; trace_discriminate.
  - eapply runtime_label_weaken with (l := false); [exact Hg | destruct l; reflexivity | constructor].
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_global_bodies Σ :
  gctx_typing Σ ->
  (forall a u, lc u -> lc (run a u) -> locally_closed_body a) ->
  (forall x l τ e, Σ !! x = Some (DFun (l, τ) e) ->
    runtime_typing Σ ∅ e l τ) /\
  (forall x A (a : binder), Σ !! x = Some (DOADT A a) ->
    exists L : aset, forall y, y ∉ L ->
      runtime_kinding Σ ({[y := (false, A)]}) (run a (EFVar y)) KObliv).
Proof.
  intros Hg Hbody. destruct (trace_runtime_typing Σ Hg Hbody) as [Htyped Hkind].
  split.
  - intros x l τ e H. pose proof (Hg _ _ H) as Hdef.
    inversion Hdef; subst. eauto.
  - intros x A a H. pose proof (Hg _ _ H) as Hdef.
    inversion Hdef; subst. eexists. eauto.
Qed.

Local Lemma runtime_unfold_function Σ x l τ e l' T :
  Σ !! x = Some (DFun (l, τ) e) ->
  runtime_typing Σ ∅ e l τ ->
  runtime_typing Σ ∅ (EGVar x) l' T ->
  runtime_typing Σ ∅ e l' T.
Proof.
  intros Hdef He H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (EGVar x) as t eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - pose proof (eq_trans (eq_sym Hdef) H) as Hsame.
    now inversion Hsame; subst.
  - eapply RTConv; [apply IHruntime_typing; reflexivity | eassumption | eassumption | eassumption].
Qed.

Local Lemma runtime_unfold_oadt Σ X A (a : binder) v κ L :
  gctx_typing Σ -> Σ !! X = Some (DOADT A a) ->
  (forall x, x ∉ L ->
    runtime_kinding Σ ({[x := (false, A)]}) (run a (EFVar x)) KObliv) ->
  runtime_kinding Σ ∅ (EApp (EGVar X) v) κ ->
  runtime_kinding Σ ∅ (run a v) κ.
Proof.
  intros Hg Hdef Hbody H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (EApp (EGVar X) v) as t eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - pose proof (eq_trans (eq_sym Hdef) H) as Hsame.
    inversion Hsame; subst.
    eapply runtime_open_kinding; eassumption.
  - eapply RKSub; [apply IHruntime_kinding; reflexivity | eassumption].
Qed.

Local Lemma runtime_oblivious_injection_reduction Σ Γ b ω v l T :
  gctx_typing Σ -> otval ω -> oval v ->
  runtime_typing Σ Γ (EInj true b ω v) l T ->
  runtime_typing Σ Γ (EBoxedInj b ω v) l T.
Proof.
  intros Hg Hω Hval H. remember (EInj true b ω v) as e eqn:E in H.
  induction H; trace_discriminate.
  - trace_invert Hω.
    assert (Hsel : otval (if b then τ1 else τ2)) by (destruct b; assumption).
    assert (Hother : otval (if b then τ2 else τ1)) by (destruct b; assumption).
    assert (Hobl : core_obliv Σ (if b then τ1 else τ2)).
    { eexists. split; [apply trace_obliv_type_otval, Hsel | apply trace_core_eq_refl]. }
    destruct (runtime_canonical_obliv _ _ _ _ _ Hg H eq_refl (trace_oval_wval _ Hval) Hobl)
      as (U & HU & Heq).
    assert ((if b then τ1 else τ2) = U).
    { eapply trace_core_otval_eq; try eassumption.
      exact (proj2 (trace_ovalty_type _ _ HU)). }
    subst U. apply RTBoxedInj. now constructor.
  - eapply RTConv; eauto.
Qed.

Local Lemma runtime_tape_type Σ Γ e l T :
  gctx_typing Σ -> runtime_typing Σ Γ (ETape e) l T ->
  exists k, runtime_typing Σ Γ e k T /\ core_obliv Σ T.
Proof.
  intros Hg H. remember (ETape e) as t eqn:E in H.
  induction H; trace_discriminate.
  - eauto.
  - destruct (IHruntime_typing eq_refl) as (k & Ht & Hobl).
    exists k. split.
    + eapply runtime_convert_type; eassumption.
    + exact (trace_core_obliv_transport Σ τ τ' (trace_core_eq_sym Σ τ' τ H0) Hobl).
Qed.

Local Lemma runtime_oblivious_if_type Σ Γ h a d l T :
  gctx_typing Σ -> runtime_typing Σ Γ (EIte true h a d) l T ->
  exists k1 k2, runtime_typing Σ Γ a k1 T /\ runtime_typing Σ Γ d k2 T.
Proof.
  intros Hg H. remember (EIte true h a d) as t eqn:E in H.
  induction H; trace_discriminate.
  - eauto.
  - destruct (IHruntime_typing eq_refl) as (k1 & k2 & Ha & Hd).
    exists k1, k2. split; eapply runtime_convert_type; eassumption.
Qed.

Local Lemma runtime_tape_if_reduction Σ Γ b a d l T :
  gctx_typing Σ -> runtime_typing Σ Γ (ETape (EIte true (EBoxedLit b) a d)) l T ->
  runtime_typing Σ Γ (EMux (EBoxedLit b) (ETape a) (ETape d)) l T.
Proof.
  intros Hg H.
  destruct (runtime_tape_type _ _ _ _ _ Hg H) as (k & Hif & Hob).
  destruct (runtime_oblivious_if_type _ _ _ _ _ _ _ Hg Hif) as (k1 & k2 & Ha & Hd).
  eapply runtime_label_weaken with (l := false).
  - exact Hg.
  - destruct l; reflexivity.
  - apply RTMux; [apply RTBoxedLit | eapply RTTape; eassumption |
      eapply RTTape; eassumption | exact Hob].
Qed.

Local Lemma runtime_tape_pair_reduction Σ Γ a d l T :
  gctx_typing Σ -> runtime_typing Σ Γ (ETape (EPair a d)) l T ->
  runtime_typing Σ Γ (EPair (ETape a) (ETape d)) l T.
Proof.
  intros Hg H.
  destruct (runtime_tape_type _ _ _ _ _ Hg H) as (k & Hpair & Hob).
  destruct (runtime_pair_type _ _ _ _ _ _ Hg Hpair) as (A & B & Ha & Hd & Heq).
  destruct (trace_core_obliv_prod _ _ _ Hg
    (trace_core_obliv_transport _ _ _ Heq Hob)) as [HoA HoB].
  eapply runtime_label_weaken with (l := false).
  - exact Hg.
  - destruct l; reflexivity.
  - eapply runtime_convert_type; [exact Hg | | exact Heq].
    eapply RTPair with (l1 := false) (l2 := false);
      try (eapply RTTape; eassumption); reflexivity.
Qed.

Local Lemma runtime_unit_type Σ Γ l T :
  runtime_typing Σ Γ EUnitV l T -> core_eq Σ EUnitT T.
Proof.
  intros H. remember EUnitV as e eqn:E in H.
  induction H; trace_discriminate.
  - apply trace_core_eq_refl.
  - eapply trace_core_eq_trans; [apply IHruntime_typing; reflexivity | eassumption].
Qed.

Local Lemma runtime_boxed_bool_type Σ Γ b l T :
  runtime_typing Σ Γ (EBoxedLit b) l T -> core_eq Σ (EBool true) T.
Proof.
  intros H. remember (EBoxedLit b) as e eqn:E in H.
  induction H; trace_discriminate.
  - apply trace_core_eq_refl.
  - eapply trace_core_eq_trans; [apply IHruntime_typing; reflexivity | eassumption].
Qed.

Local Lemma runtime_ovalty_type_agreement Σ Γ v l T ω :
  gctx_typing Σ -> ovalty v ω -> runtime_typing Σ Γ v l T -> core_eq Σ ω T.
Proof.
  intros Hg Hω. revert T l.
  induction Hω; intros T l Hv.
  - eapply runtime_unit_type; eassumption.
  - eapply runtime_boxed_bool_type; eassumption.
  - destruct (runtime_pair_type _ _ _ _ _ _ Hg Hv) as (A & B & Hv1 & Hv2 & Heq).
    eapply trace_core_eq_trans; [| exact Heq].
    eapply trace_ceq_prod.
    + exact (trace_otval_lc _ (proj2 (trace_ovalty_type _ _ Hω1))).
    + exact (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ Hv2)).
    + eauto.
    + eauto.
  - exact (proj2 (runtime_boxed_injection _ _ _ _ _ _ _ Hv)).
Qed.

Local Lemma runtime_tape_ovalty_reduction Σ Γ v l T ω :
  gctx_typing Σ -> ovalty v ω ->
  runtime_typing Σ Γ (ETape v) l T -> runtime_typing Σ Γ v l T.
Proof.
  intros Hg Hω H.
  destruct (runtime_tape_type _ _ _ _ _ Hg H) as (k & Hv & _).
  eapply runtime_label_weaken with (l := false).
  - exact Hg.
  - destruct l; reflexivity.
  - eapply runtime_ovalty_cast.
    + exact Hω.
    + eapply runtime_ovalty_type_agreement; eassumption.
    + exact (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ Hv)).
Qed.

Local Lemma runtime_tape_boxed_injection_reduction Σ Γ b ω v l T :
  gctx_typing Σ ->
  runtime_typing Σ Γ (ETape (EBoxedInj b ω v)) l T ->
  runtime_typing Σ Γ (EBoxedInj b ω v) l T.
Proof.
  intros Hg H.
  destruct (runtime_tape_type _ _ _ _ _ Hg H) as (k & Hv & _).
  pose proof (proj1 (runtime_boxed_injection _ _ _ _ _ _ _ Hv)) as Hω.
  eapply runtime_tape_ovalty_reduction; eassumption.
Qed.
Local Lemma runtime_kinding_let_reduction Σ (a : binder) v κ :
  gctx_typing Σ ->
  runtime_kinding Σ ∅ (ELet v a) κ ->
  runtime_kinding Σ ∅ (run a v) κ.
Proof.
  intros Hg H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (ELet v a) as e eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - eapply runtime_open_kinding; eassumption.
  - eapply RKSub; [apply IHruntime_kinding; reflexivity | eassumption].
Qed.

Local Lemma runtime_kinding_if_reduction Σ Γ b a d κ :
  runtime_kinding Σ Γ (EIte false (ELit b) a d) κ ->
  runtime_kinding Σ Γ (if b then a else d) κ.
Proof.
  intros H. remember (EIte false (ELit b) a d) as e eqn:E in H.
  induction H; trace_discriminate.
  - destruct b; assumption.
  - eapply RKSub; eauto.
Qed.

Local Lemma runtime_public_injection_argument Σ Γ b ann v l A B :
  gctx_typing Σ ->
  runtime_typing Σ Γ (EInj false b ann v) l (ESum false A B) ->
  runtime_typing Σ Γ v l (if b then A else B).
Proof.
  intros Hg H.
  destruct (runtime_typed_public_injection _ _ _ _ _ _ _ Hg H)
    as (C & D & Hann & Hsum & Hv).
  subst ann.
  destruct (trace_sum_eq_inv _ _ _ _ _ _ _ Hg Hsum) as (_ & Heq1 & Heq2).
  eapply runtime_convert_type; [exact Hg | exact Hv | destruct b; assumption].
Qed.

Local Lemma runtime_kinding_case_reduction Σ b ann v a d κ :
  gctx_typing Σ ->
  runtime_kinding Σ ∅ (ECase false (EInj false b ann v) a d) κ ->
  runtime_kinding Σ ∅ (if b then run a v else run d v) κ.
Proof.
  intros Hg H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (ECase false (EInj false b ann v) a d) as e eqn:E in H.
  revert G. induction H; intros G; subst; trace_discriminate.
  - pose proof (runtime_public_injection_argument _ _ _ _ _ _ _ _ Hg H) as Harg.
    destruct b; cbn in *.
    + eapply (runtime_open_kinding Σ a L1 v); eassumption.
    + eapply (runtime_open_kinding Σ d L2 v); eassumption.
  - eapply RKSub; [apply IHruntime_kinding; reflexivity | eassumption].
Qed.

Local Lemma runtime_kinding_fun_impossible Σ Γ X l τ e κ :
  Σ !! X = Some (DFun (l, τ) e) ->
  runtime_kinding Σ Γ (EGVar X) κ -> False.
Proof.
  intros Hlookup H.
  remember (EGVar X) as g eqn:E in H.
  induction H; trace_discriminate.
  - pose proof (eq_trans (eq_sym Hlookup) H) as Hdef. discriminate Hdef.
  - now apply IHruntime_kinding.
Qed.

Local Lemma runtime_gvar_origin Σ Γ X l τ :
  runtime_typing Σ Γ (EGVar X) l τ ->
  exists k A e, Σ !! X = Some (DFun (k, A) e).
Proof.
  intros H. remember (EGVar X) as e eqn:E in H.
  induction H; trace_discriminate; eauto 8.
Qed.

Local Lemma runtime_typing_oadt_impossible Σ Γ X A (a : binder) v l T :
  Σ !! X = Some (DOADT A a) ->
  runtime_typing Σ Γ (EApp (EGVar X) v) l T -> False.
Proof.
  intros Hlookup H. remember (EApp (EGVar X) v) as e eqn:E in H.
  induction H; trace_discriminate.
  - destruct (runtime_gvar_origin _ _ _ _ _ H) as (k & B & d & Hdef).
    pose proof (eq_trans (eq_sym Hlookup) Hdef) as E. discriminate E.
  - now apply IHruntime_typing.
Qed.
Local Definition runtime_keeps_types Σ e e' :=
  (forall l τ, runtime_typing Σ ∅ e l τ -> runtime_typing Σ ∅ e' l τ) /\
  (forall κ, runtime_kinding Σ ∅ e κ -> runtime_kinding Σ ∅ e' κ).

Local Definition runtime_frame_preservation Σ :=
  forall E e e', ectx E -> step Σ e e' -> runtime_keeps_types Σ e e' ->
    runtime_keeps_types Σ (E e) (E e').

Local Definition runtime_oblivious_if_preservation Σ :=
  forall E b a d, lectx E ->
    runtime_keeps_types Σ
      (E (EIte true (EBoxedLit b) a d))
      (EIte true (EBoxedLit b) (E a) (E d)).

Local Lemma runtime_preservation_from_contexts Σ :
  gctx_typing Σ ->
  (forall a u, lc u -> lc (run a u) -> locally_closed_body a) ->
  runtime_frame_preservation Σ ->
  runtime_oblivious_if_preservation Σ ->
  forall e e', step Σ e e' -> runtime_keeps_types Σ e e'.
Proof.
  intros Hg Hbody Hframe Hcommute e e' Hstep.
  destruct (runtime_global_bodies Σ Hg Hbody) as [Hfunction Hoadt].
  induction Hstep;
    try solve [eapply Hframe; eassumption | apply Hcommute; eassumption].
  all: split; [intros lnew Tnew Htyped | intros κnew Hkinded].
  all: try solve [
    eauto 4 using runtime_application_reduction, runtime_let_reduction, runtime_if_reduction,
      runtime_public_case_reduction, runtime_projection_reduction, runtime_unfold_reduction,
      runtime_sec_reduction, runtime_oblivious_injection_reduction, runtime_mux_reduction,
      runtime_oblivious_case_reduction, runtime_tape_if_reduction, runtime_tape_pair_reduction,
      runtime_tape_ovalty_reduction, runtime_tape_boxed_injection_reduction, OTUnit, OTOBool,
      runtime_kinding_let_reduction, runtime_kinding_if_reduction, runtime_kinding_case_reduction].
  all: try match goal with
  | Hlookup : _ = Some (DFun ?signature _) |- _ =>
      let r := fresh "r" in let U := fresh "U" in destruct signature as [r U]
  end.
  all: try match goal with
  | Hlookup : ?S !! ?x = Some (DFun (?l, ?τ) ?e),
    Htyped : runtime_typing ?S ∅ (EGVar ?x) ?k ?T |- _ =>
      exact (runtime_unfold_function S x l τ e k T Hlookup
        (Hfunction x l τ e Hlookup) Htyped)
  end.
  all: try solve [exfalso; eapply runtime_kinding_fun_impossible; eassumption].
  all: try solve [exfalso; eapply runtime_typing_oadt_impossible; eassumption].
  all: try solve [
    match goal with
    | H : ?S !! ?X = Some (DOADT ?A ?a) |- _ =>
      destruct (Hoadt X A a H) as (L & Hdef);
      eapply (runtime_unfold_oadt S X A a); eassumption
    end ].
  all: lazymatch goal with Hk : runtime_kinding _ _ ?p _ |- _ =>
    let t := fresh "subject" in let Heq := fresh "Heq" in
    remember p as t eqn:Heq in Hk;
    induction Hk; trace_discriminate; eauto with runtime_rules
  end.
Qed.


Local Lemma trace_obliviousness_from_contexts Σ e f τ σ :
  (forall a u, lc u -> lc (run a u) -> locally_closed_body a) ->
  runtime_frame_preservation Σ ->
  runtime_oblivious_if_preservation Σ ->
  Σ; e ▷ τ -> Σ; f ▷ σ -> e ≈ f ->
  trace_indistinguishable Σ e f.
Proof.
  intros Hbody Hframe Hcommute He Hf Heq.
  eapply trace_runtime_preservation_suffices; [exact Hbody | | exact He | exact Hf | exact Heq].
  intros p q l T Htyped Hstep.
  pose proof (runtime_preservation_from_contexts Σ (proj1 He) Hbody Hframe Hcommute p q Hstep)
    as [Hpres _].
  exists l, T. now apply Hpres.
Qed.

Local Lemma runtime_kinding_through_frame Σ E p q :
  gctx_typing Σ -> ectx E -> step Σ p q -> runtime_keeps_types Σ p q ->
  forall κ, runtime_kinding Σ ∅ (E p) κ -> runtime_kinding Σ ∅ (E q) κ.
Proof.
  intros Hg HE Hstep [Ht Hk] κ H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (E p) as e eqn:Eq in H.
  revert G. induction H; intros G; subst;
    try solve [eapply RKSub; [apply IHruntime_kinding; reflexivity | eassumption]].
  all: destruct HE; cbn in *; trace_discriminate;
    try solve [eauto 5 with runtime_rules].
  all: exfalso; match goal with
  | S : step ?Σ (EGVar ?X) _,
    Hdef : ?Σ !! ?X = Some (DOADT _ _) |- _ =>
      destruct (trace_gvar_steps _ _ _ S) as [D HD];
      pose proof (eq_trans (eq_sym Hdef) HD) as Hbad; discriminate Hbad
  end.
Qed.

Local Lemma runtime_motive_after_step Σ (a : binder) p q L :
  gctx_typing Σ -> step Σ p q -> lc p ->
  (forall x, x ∉ L -> lc (run a (EFVar x))) ->
  core_eq Σ (run a q) (run a p).
Proof.
  intros Hg Hstep Hp Ha. apply trace_core_eq_sym.
  eapply (trace_core_eq_open Σ a a p q ∅ L); try eassumption.
  - intros; apply trace_core_eq_refl.
  - eapply trace_step_conversion; eassumption.
Qed.

Local Lemma runtime_typing_through_frame Σ E p q :
  gctx_typing Σ -> ectx E -> step Σ p q -> runtime_keeps_types Σ p q ->
  forall l T, runtime_typing Σ ∅ (E p) l T -> runtime_typing Σ ∅ (E q) l T.
Proof.
  intros Hg HE Hstep [Ht Hk] l T H.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (E p) as e eqn:Eq in H.
  revert G. induction H; intros G; subst;
    try solve [eapply RTConv; [apply IHruntime_typing; reflexivity | eassumption | eassumption | eassumption]].
  all: destruct HE; cbn in *; trace_discriminate;
    try solve [eauto 5 with runtime_rules].

  - eapply runtime_convert_type with (A := run τ2 q).
    + exact Hg.
    + eapply RTLet; [exact (Ht _ _ H) | exact H0 | reflexivity].
    + apply (runtime_motive_after_step Σ τ2 p q L Hg Hstep).
      * exact (proj1 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)).
      * intros x Hx. exact (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ (H0 x Hx))).
  - pose proof (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)) as Hpi.
    trace_invert Hpi.
    eapply runtime_convert_type with (A := run τ1 q).
    + exact Hg.
    + eapply RTApp; [exact H | exact (Ht _ _ H0)].
    + eapply runtime_motive_after_step; [exact Hg | exact Hstep | | eassumption].
      exact (proj1 (proj1 (runtime_validity Σ Hg) _ _ _ _ H0)).
  - destruct H2 as (L & HL).
    eapply runtime_convert_type with (A := run τ q).
    + exact Hg.
    + eapply RTIf; [exact (Ht _ _ H) | exact H0 | exact H1 | exists L; exact HL | reflexivity].
    + apply (runtime_motive_after_step Σ τ p q L Hg Hstep).
      * exact (proj1 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)).
      * exact HL.
  - destruct H4 as (L & HL).
    eapply runtime_convert_type with (A := run τ q).
    + exact Hg.
    + eapply RTCase; [exact (Ht _ _ H) | exact H0 | exact H2 | exists L; exact HL | reflexivity].
    + apply (runtime_motive_after_step Σ τ p q L Hg Hstep).
      * exact (proj1 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)).
      * exact HL.
  - pose proof (proj2 (runtime_validity Σ Hg) _ _ _ H0) as Hp.
    pose proof (trace_step_pared _ _ _ Hstep Hp) as Hpar.
    assert (Hshape : exists U V, q = ESum true U V).
    { remember (ESum true τ1 τ2) as s eqn:Es in Hpar.
      destruct Hpar; trace_discriminate; eauto. }
    pose proof (trace_step_conversion _ _ _ Hg Hstep Hp) as Heq.
    destruct Hshape as (U & V & ->).
    destruct (trace_sum_eq_inv _ _ _ _ _ _ _ Hg Heq) as (_ & HU & HV).
    eapply runtime_convert_type with (A := ESum true U V).
    + exact Hg.
    + eapply RTOInj.
      * eapply runtime_convert_type; [exact Hg | exact H | destruct b0; assumption].
      * exact (Hk _ H0).
    + now apply trace_core_eq_sym.
Qed.

Local Lemma trace_runtime_frame_preservation Σ :
  gctx_typing Σ -> runtime_frame_preservation Σ.
Proof.
  intros Hg E p q HE Hstep Hpres; split.
  - eapply runtime_typing_through_frame; eassumption.
  - eapply runtime_kinding_through_frame; eassumption.
Qed.

Local Lemma runtime_oblivious_if_label Σ Γ h a d l T :
  runtime_typing Σ Γ (EIte true h a d) l T -> l = true.
Proof.
  intros H. remember (EIte true h a d) as e eqn:E in H.
  induction H; trace_discriminate; try reflexivity.
  specialize (IHruntime_typing eq_refl). subst l'.
  destruct l; cbn in *; intuition discriminate.
Qed.

Local Lemma runtime_oblivious_if_branches Σ Γ h a d l T :
  gctx_typing Σ -> runtime_typing Σ Γ (EIte true h a d) l T ->
  l = true /\ runtime_typing Σ Γ a true T /\ runtime_typing Σ Γ d true T.
Proof.
  intros Hg H. split; [eapply runtime_oblivious_if_label; exact H |].
  destruct (runtime_oblivious_if_type _ _ _ _ _ _ _ Hg H) as (l1 & l2 & Ha & Hd).
  split.
  - eapply runtime_label_weaken with (l := l1); [exact Hg | destruct l1; reflexivity | exact Ha].
  - eapply runtime_label_weaken with (l := l2); [exact Hg | destruct l2; reflexivity | exact Hd].
Qed.

Local Lemma runtime_typing_commute_oblivious_if Σ E b a d :
  gctx_typing Σ -> lectx E ->
  forall l T, runtime_typing Σ ∅ (E (EIte true (EBoxedLit b) a d)) l T ->
  runtime_typing Σ ∅ (EIte true (EBoxedLit b) (E a) (E d)) l T.
Proof.
  intros Hg HE l T H.
  pose proof (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)) as Hlc.
  remember (∅ : tctx) as Γ eqn:G in H.
  remember (E (EIte true (EBoxedLit b) a d)) as e eqn:Eq in H.
  revert G Hlc. induction H; intros G Hlc; subst.
  all: try solve [
    eapply RTConv; [| eassumption | eassumption | eassumption];
    apply IHruntime_typing; try reflexivity;
    exact (proj2 (proj1 (runtime_validity Σ Hg) _ _ _ _ H)) ].
  all: destruct HE; cbn in *; trace_discriminate.
  all: match goal with Hit : runtime_typing _ _ (EIte true (EBoxedLit _) _ _) _ _ |- _ =>
    destruct (runtime_oblivious_if_branches _ _ _ _ _ _ _ Hg Hit) as (Hl & Ha & Hd);
    try discriminate Hl; subst; cbn in *
  end.
  all: eapply RTOIf; [constructor | eauto 6 with runtime_rules | eauto 6 with runtime_rules | exact Hlc].
Qed.

Local Lemma runtime_kinding_in_oblivious_if_context Σ E b a d κ :
  lectx E -> runtime_kinding Σ ∅ (E (EIte true (EBoxedLit b) a d)) κ -> False.
Proof.
  intros HE H.
  remember (E (EIte true (EBoxedLit b) a d)) as e eqn:Eq in H.
  induction H; try solve [now apply IHruntime_kinding].
  all: destruct HE; cbn in *; trace_discriminate.
  all: match goal with Hit : runtime_typing _ _ (EIte true (EBoxedLit _) _ _) _ _ |- _ =>
    pose proof (runtime_oblivious_if_label _ _ _ _ _ _ _ Hit) as Hl;
    discriminate Hl
  end.
Qed.

Local Lemma trace_runtime_oblivious_if_preservation Σ :
  gctx_typing Σ -> runtime_oblivious_if_preservation Σ.
Proof.
  intros Hg E b a d HE; split.
  - apply runtime_typing_commute_oblivious_if; assumption.
  - intros κ H. exfalso. eapply runtime_kinding_in_oblivious_if_context; eassumption.
Qed.

Local Lemma trace_scoped_reopen
    (read_zero : forall a x, scoped_binder 0 a -> scoped 0 (run a (EFVar x))) e :
  scoped 0 e -> forall z, sub z (EFVar z) e = e.
Proof.
  induction e as [e IH] using (well_founded_induction
    (wf_inverse_image _ _ lt height Nat.lt_wf_0)).
  intros Hscope z.
  apply (proj1 (scoped_view 0 e)) in Hscope.
  pose proof (height_view e) as Hheight.
  pose proof (pack_view e) as Hpack.
  destruct (view e); cbn in Hscope, Hheight, Hpack; subst e;
    try lia; autorewrite with trace_open;
    try reflexivity; try solve [destruct (String.eqb z x) eqn:E; [apply String.eqb_eq in E; subst|]; reflexivity].
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: f_equal; try solve [apply IH; [lia | assumption]].
  all: lazymatch goal with
  | H : scoped_binder 0 ?a |- under_atom ?z ?a (EFVar ?z) = ?a =>
      destruct (abstract_after_read a) as (n & Hread);
      destruct (trace_fresh ({[z]} : aset) (n + local_name_bound (EFVar z)))
        as (y & Hy & Hlong);
      apply not_elem_of_singleton in Hy;
      rewrite <- (Hread y ltac:(lia)) at 1;
      rewrite under_abstract by (try lia; try congruence; auto);
      rewrite (IH (run a (EFVar y)) ltac:(rewrite run_height; lia) (read_zero a y H) z);
      apply Hread; lia
  end.
Qed.

Local Lemma trace_scoped_subst
    (recover : forall a u, scoped 0 (run a u) -> scoped_binder 0 a)
    (read_zero : forall a x, scoped_binder 0 a -> scoped 0 (run a (EFVar x))) e :
  scoped 0 e -> forall z u, scoped 0 u -> scoped 0 (sub z u e).
Proof.
  induction e as [e IH] using (well_founded_induction
    (wf_inverse_image _ _ lt height Nat.lt_wf_0)).
  intros Hscope z u Hu.
  apply (proj1 (scoped_view 0 e)) in Hscope.
  pose proof (height_view e) as Hheight.
  pose proof (pack_view e) as Hpack.
  destruct (view e); cbn in Hscope, Hheight, Hpack; subst e;
    try lia; autorewrite with trace_open.
  { destruct (String.eqb z x); [exact Hu | trace_scope; exact I]. }
  all: trace_scope.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat split; try assumption;
    try solve [eapply IH; [lia | eassumption | eassumption]].
  all: lazymatch goal with
  | H : scoped_binder 0 ?a |- scoped_binder 0 (under_atom ?z ?a ?u) =>
      destruct (abstract_after_read a) as (n & Hread);
      destruct (trace_fresh ({[z]} : aset) (n + local_name_bound u))
        as (y & Hy & Hlong);
      apply not_elem_of_singleton in Hy;
      apply (recover _ (EFVar y));
      rewrite <- (Hread y ltac:(lia)) at 1;
      rewrite under_abstract by (try lia; try congruence; auto);
      pose proof (IH (run a (EFVar y)) ltac:(rewrite run_height; lia)
        (read_zero a y H) z u Hu) as Hsub;
      now rewrite (trace_scoped_reopen read_zero _ Hsub)
  end.
Qed.

Local Lemma trace_lc_before_subst
    (recover : forall a u, scoped 0 (run a u) -> scoped_binder 0 a)
    (read_zero : forall a x, scoped_binder 0 a -> scoped 0 (run a (EFVar x))) e :
  scoped 0 e -> forall z u, scoped 0 u -> lc (sub z u e) -> lc e.
Proof.
  induction e as [e IH] using (well_founded_induction
    (wf_inverse_image _ _ lt height Nat.lt_wf_0)).
  intros Hscope z u Hu Hlc.
  apply (proj1 (scoped_view 0 e)) in Hscope.
  pose proof (height_view e) as Hheight.
  pose proof (pack_view e) as Hpack.
  destruct (view e); cbn in Hscope, Hheight, Hpack; subst e;
    try lia; autorewrite with trace_open in Hlc; try constructor;
    try solve [exact Hlc].
  all: trace_invert Hlc; try assumption.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try solve [constructor; eapply IH; [lia | eassumption | eassumption | eassumption]].
  all: lazymatch goal with
  | |- lc (EPi _ _ ?a) => destruct (abstract_after_read a) as (n & Ha); eapply LCPi
  | |- lc (EAbs _ _ ?a) => destruct (abstract_after_read a) as (n & Ha); eapply LCAbs
  | |- lc (ELet _ ?a) => destruct (abstract_after_read a) as (n & Ha); eapply LCLet
  | |- lc (ECase _ _ ?a ?b) =>
      destruct (abstract_after_read a) as (n & Ha);
      destruct (abstract_after_read b) as (m & Hb);
      eapply LCCase
  | _ => idtac
  end.
  all: try solve [eapply IH; [lia | eassumption | eassumption | eassumption]].
  all: lazymatch goal with
  | Ho : scoped_binder 0 ?a,
    Hopen : forall x, x ∉ ?L -> lc (run (under_atom ?z ?a ?u) (EFVar x)),
    Ha : forall x : string, (?n < String.length x)%nat ->
      abstract_atom x (run ?a (EFVar x)) = ?a |-
    forall x, x ∉ ?M -> lc (run ?a (EFVar x)) =>
      unify M (L ∪ {[z]} ∪ beyond (n + local_name_bound u));
      intros y Hy;
      apply not_elem_of_union in Hy as [Hy Hl];
      apply not_elem_of_union in Hy as [Hy Hneq];
      apply not_elem_of_singleton in Hneq;
      apply beyond_length in Hl;
      assert (Hn : n < String.length y) by lia;
      specialize (Ha y Hn);
      specialize (Hopen y Hy);
      replace (under_atom z a u) with (under_atom z (abstract_atom y (run a (EFVar y))) u)
        in Hopen by (now rewrite Ha);
      rewrite under_abstract in Hopen by (try lia; try congruence; eauto);
      rewrite (trace_scoped_reopen read_zero) in Hopen
        by (eapply trace_scoped_subst; eauto);
      exact (IH (run a (EFVar y)) ltac:(rewrite run_height; lia)
        (read_zero a y Ho) z u Hu Hopen)
  end.
Qed.

Local Lemma trace_opening_regular_from_scopes
    (recover : forall a u, scoped 0 (run a u) -> scoped_binder 0 a)
    (read_zero : forall a x, scoped_binder 0 a -> scoped 0 (run a (EFVar x))) a u :
  lc u -> lc (run a u) -> locally_closed_body a.
Proof.
  intros Hu Hrun.
  pose proof (recover a u (trace_lc_scoped _ Hrun)) as Ha.
  destruct (abstract_after_read a) as (n & Hread).
  exists (beyond n). intros x Hx. apply beyond_length in Hx.
  apply (trace_lc_before_subst recover read_zero _ (read_zero a x Ha) x u
    (trace_lc_scoped u Hu)).
  now rewrite Hread.
Qed.

Local Lemma trace_obliviousness_if_opening_regular Σ e f τ σ :
  (forall a u, lc u -> lc (run a u) -> locally_closed_body a) ->
  Σ; e ▷ τ -> Σ; f ▷ σ -> e ≈ f ->
  trace_indistinguishable Σ e f.
Proof.
  intros Hbody He Hf Heq.
  eapply trace_obliviousness_from_contexts; try eassumption.
  - apply trace_runtime_frame_preservation. exact (proj1 He).
  - apply trace_runtime_oblivious_if_preservation. exact (proj1 He).
Qed.

Local Lemma trace_obliviousness_from_scopes Σ e f τ σ :
  (forall a u, scoped 0 (run a u) -> scoped_binder 0 a) ->
  (forall a x, scoped_binder 0 a -> scoped 0 (run a (EFVar x))) ->
  Σ; e ▷ τ -> Σ; f ▷ σ -> e ≈ f ->
  trace_indistinguishable Σ e f.
Proof.
  intros recover read_zero.
  apply trace_obliviousness_if_opening_regular.
  exact (trace_opening_regular_from_scopes recover read_zero).
Qed.

Local Lemma trace_obliviousness_at_most_one_step Σ e f τ σ :
  Σ; e ▷ τ ->
  Σ; f ▷ σ ->
  e ≈ f ->
  forall n e', n <= 1 -> Σ ⊨ e -->{n} e' ->
    (exists f', Σ ⊨ f -->{n} f') /\
    (forall f', Σ ⊨ f -->{n} f' -> e' ≈ f').
Proof.
  intros [Hg He] [_ Hf] Hrel [|[|n]] e' Hn Hrun; try lia.
  - inversion Hrun; subst. split.
    + exists f. constructor.
    + intros f' Hrun'. inversion Hrun'; now subst.
  - inversion Hrun as [|m x y z Hxy Hyz]; subst.
    inversion Hyz; subst.
    destruct (trace_typed_step_match Σ ∅ e f e' false false τ σ Hg He Hf Hrel Hxy)
      as (v & Hv & Hev).
    split.
    + exists v. eapply nsteps_l; [exact Hv | constructor].
    + intros w Hrun'. inversion Hrun' as [|m' x' y' z' Hxy' Hyz']; subst.
      inversion Hyz'; subst.
      eapply trace_trans; [exact Hev |].
      eapply trace_step_unique; [|exact Hv|exact Hxy'].
      eapply (proj1 (trace_typing_lc Σ)); eassumption.
Qed.

Theorem obliviousness Σ e1 e2 τ1 τ2 :
  Σ; e1 ▷ τ1 ->
  Σ; e2 ▷ τ2 ->
  e1 ≈ e2 ->
  trace_indistinguishable Σ e1 e2.
