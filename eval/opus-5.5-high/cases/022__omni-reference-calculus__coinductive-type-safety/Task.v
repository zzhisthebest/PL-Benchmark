Set Implicit Arguments.

Require Import STLC_Ref_Soundness_Common.

Implicit Types Y : phi.

Implicit Types P : conf->Prop.

CoInductive coomnibig : conf -> (conf->Prop) -> Prop :=
  | coomnibig_val : forall c P,
      value (fst c) ->
      P c ->
      coomnibig c P
  | coomnibig_beta : forall mu t1 t2 P,
      sto_ok mu ->
      term (trm_abs t1) ->
      value t2 ->
      coomnibig (t1 ^^ t2, mu) P ->
      coomnibig (trm_app (trm_abs t1) t2, mu) P
  | coomnibig_rand : forall mu n P,
      (forall m, 0 <= m < max n 1 -> P ((trm_int m), mu)) ->
      coomnibig (trm_rand (trm_int n), mu) P
  | coomnibig_ref : forall mu t1 P,
      sto_ok mu ->
      value t1 ->
      (forall l, l # mu ->
        P (trm_loc l, (mu & l ~ t1))) ->
      coomnibig (trm_ref t1, mu) P
  | coomnibig_get : forall mu l t P,
      sto_ok mu ->
      binds l t mu ->
      P (t, mu) ->
      coomnibig (trm_get (trm_loc l), mu) P
  | coomnibig_set : forall mu l t2 P,
      sto_ok mu ->
      value t2 ->
      P (trm_unit, mu & l ~ t2) ->
      coomnibig (trm_set (trm_loc l) t2, mu) P

  | coomnibig_app_1 : forall mu t1 t2 P1 P,
      ~ value t1 ->
      coomnibig (t1, mu) P1 ->
      (forall t1' mu', P1 (t1',mu') -> coomnibig (trm_app t1' t2, mu') P) ->
      coomnibig (trm_app t1 t2, mu) P
  | coomnibig_app_2 : forall mu t1 t2 P1 P,
      value t1 ->
      ~ value t2 ->
      coomnibig (t2, mu) P1 ->
      (forall t2' mu', P1 (t2',mu') -> coomnibig (trm_app t1 t2', mu') P) ->
      coomnibig (trm_app t1 t2, mu) P
  | coomnibig_ref_1 : forall mu t1 P1 P,
      ~ value t1 ->
      coomnibig (t1, mu) P1 ->
      (forall t1' mu', P1 (t1',mu') -> coomnibig (trm_ref t1', mu') P) ->
      coomnibig (trm_ref t1, mu) P
  | coomnibig_get_1 : forall mu t1 P1 P,
      coomnibig (t1, mu) P1 ->
      (forall t1' mu', P1 (t1',mu') -> coomnibig (trm_get t1', mu') P) ->
      coomnibig (trm_get t1, mu) P
  | coomnibig_set_1 : forall mu t1 t2 P1 P,
      ~ value t1 ->
      coomnibig (t1, mu) P1 ->
      (forall t1' mu', P1 (t1',mu') -> coomnibig (trm_set t1' t2, mu') P) ->
      coomnibig (trm_set t1 t2, mu) P
  | coomnibig_set_2 : forall mu t1 t2 P1 P,
      value t1 ->
      ~ value t2 ->
      coomnibig (t2, mu) P1 ->
      (forall t2' mu', P1 (t2',mu') -> coomnibig (trm_set t1 t2', mu') P) ->
      coomnibig (trm_set t1 t2, mu) P
  | coomnibig_rand_1 : forall mu t1 P1 P,
      ~ value t1 ->
      coomnibig (t1, mu) P1 ->
      (forall t1' mu', P1 (t1',mu') -> coomnibig (trm_rand t1', mu') P) ->
      coomnibig (trm_rand t1, mu) P.

Definition post (Y:phi) (T:typ) : conf->Prop :=
  fun '(t,mu) =>
    exists Y', extends Y Y'
             /\ Y' |== mu
             /\ value t
             /\ empty ! Y' |= t ~: T.

Definition coomnibig_soundness := forall mu t Y T,
  Y |== mu ->
  empty ! Y |= t ~: T ->
  coomnibig (t,mu) (post Y T).

(* ********************************************************************** *)
(** * Metatheory helpers *)

Fixpoint fv (t : trm) {struct t} : vars :=
  match t with
  | trm_bvar i    => \{}
  | trm_fvar x    => \{x}
  | trm_abs t1    => fv t1
  | trm_app t1 t2 => fv t1 \u fv t2
  | trm_unit      => \{}
  | trm_int n     => \{}
  | trm_loc l     => \{}
  | trm_ref t1    => fv t1
  | trm_get t1    => fv t1
  | trm_set t1 t2 => fv t1 \u fv t2
  | trm_rand t1   => fv t1
  end.

Fixpoint subst (z : var) (u : trm) (t : trm) {struct t} : trm :=
  match t with
  | trm_bvar i    => trm_bvar i
  | trm_fvar x    => If x = z then u else (trm_fvar x)
  | trm_abs t1    => trm_abs (subst z u t1)
  | trm_app t1 t2 => trm_app (subst z u t1) (subst z u t2)
  | trm_unit      => trm_unit
  | trm_int n     => trm_int n
  | trm_loc l     => trm_loc l
  | trm_ref t1    => trm_ref (subst z u t1)
  | trm_get t1    => trm_get (subst z u t1)
  | trm_set t1 t2 => trm_set (subst z u t1) (subst z u t2)
  | trm_rand t1   => trm_rand (subst z u t1)
  end.

Notation "[ z ~> u ] t" := (subst z u t) (at level 68).

Ltac gather_vars :=
  let A := gather_vars_with (fun x : vars => x) in
  let B := gather_vars_with (fun x : var => \{x}) in
  let C := gather_vars_with (fun x : env => dom x) in
  let D := gather_vars_with (fun x : trm => fv x) in
  constr:(A \u B \u C \u D).

Ltac pick_fresh X :=
  let L := gather_vars in (pick_fresh_gen L X).

Tactic Notation "apply_fresh" constr(T) "as" ident(x) :=
  apply_fresh_base T gather_vars x.

Tactic Notation "apply_fresh" "*" constr(T) "as" ident(x) :=
  apply_fresh T as x; autos*.

Hint Constructors term value typing : core.

Lemma open_rec_term_core : forall t j v i u, i <> j ->
  {j ~> v}t = {i ~> u}({j ~> v}t) -> t = {i ~> u}t.
Proof.
  induction t; introv Neq Equ; simpl in *; inversion* Equ; fequals*.
  case_nat*. case_nat*.
Qed.

Lemma open_rec_term : forall t u,
  term t -> forall k, t = {k ~> u}t.
Proof.
  induction 1; intros; simpl; fequals*. unfolds open.
  pick_fresh x. apply* (@open_rec_term_core t1 0 (trm_fvar x)).
Qed.

Lemma subst_fresh : forall x t u,
  x \notin fv t -> [x ~> u] t = t.
Proof. intros. induction t; simpls; fequals*. case_var*. Qed.

Lemma subst_open : forall x u t1 t2, term u ->
  [x ~> u] (t1 ^^ t2) = ([x ~> u]t1) ^^ ([x ~> u]t2).
Proof.
  intros. unfold open. generalize 0.
  induction t1; intros; simpl; fequals*.
  case_nat*. case_var*. apply* open_rec_term.
Qed.

Lemma subst_open_var : forall x y u t, y <> x -> term u ->
  ([x ~> u]t) ^ y = [x ~> u] (t ^ y).
Proof.
  introv Neq Wu. rewrite* subst_open. simpl. case_var*.
Qed.

Lemma subst_intro : forall x t u,
  x \notin (fv t) -> term u ->
  t ^^ u = [x ~> u](t ^ x).
Proof.
  introv Fr Wu. rewrite* subst_open.
  rewrite* subst_fresh. simpl. case_var*.
Qed.

Lemma typing_regular : forall E Y t T,
  E ! Y |= t ~: T -> ok E /\ term t.
Proof.
  induction 1; try solve [ autos* ].
  split.
    pick_fresh y. destruct (H0 y) as [K _]. auto. applys* ok_concat_inv_l K.
    apply_fresh term_abs as y. destruct (H0 y) as [_ K]. auto. auto.
Qed.

Lemma typing_weaken : forall G E F Y t T,
  (E & G) ! Y |= t ~: T ->
  ok (E & F & G) ->
  (E & F & G) ! Y |= t ~: T.
Proof.
  introv Typ. gen_eq H: (E & G). gen G.
  induction Typ; intros G EQ Ok; subst; eauto.
  apply* typing_var. apply* binds_weaken.
  apply_fresh typing_abs as y. apply_ih_bind* H0.
Qed.

Lemma typing_subst : forall F U E Y t T z u,
  E & z ~ U & F ! Y |= t ~: T ->
  E ! Y |= u ~: U ->
  E & F ! Y |= [z ~> u]t ~: T.
Proof.
  introv Typt Typu. gen_eq G: (E & z ~ U & F). gen F.
  induction Typt; intros G Equ; subst; simpl subst;
    try solve [ econstructor; eauto; applys* ok_remove ].
  case_var.
    binds_get H0. apply_empty* typing_weaken.
    binds_cases H0; apply* typing_var.
  apply_fresh typing_abs as y.
   rewrite* subst_open_var. apply_ih_bind* H0.
   applys typing_regular Typu.
Qed.

Lemma typing_extends : forall E Y Y' t T,
  E ! Y |= t ~: T -> extends Y Y' -> E ! Y' |= t ~: T.
Proof.
  introv Typ Ext. induction Typ; eauto.
  all: try (apply_fresh typing_abs as y; autos*).
Qed.

Lemma extends_trans : forall Y1 Y2 Y3,
  extends Y1 Y2 -> extends Y2 Y3 -> extends Y1 Y3.
Proof. unfold extends. autos*. Qed.

Lemma post_extends : forall Y Y' T c,
  extends Y Y' -> post Y' T c -> post Y T c.
Proof.
  introv Ext H. destruct c as [t mu]. simpls.
  destruct H as (Y''&E&S&V&T'). exists Y''. splits; auto. applys extends_trans Ext E.
Qed.

Lemma value_term : forall t, value t -> term t.
Proof. introv H. inverts* H. Qed.

Lemma canonical_arrow : forall Y t T1 T2,
  value t -> empty ! Y |= t ~: typ_arrow T1 T2 -> exists t1, t = trm_abs t1.
Proof. introv V Ty. inverts V; inverts* Ty. Qed.

Lemma canonical_ref : forall Y t T,
  value t -> empty ! Y |= t ~: typ_ref T -> exists l, t = trm_loc l /\ binds l T Y.
Proof. introv V Ty. inverts V; inverts* Ty. Qed.

Lemma canonical_int : forall Y t,
  value t -> empty ! Y |= t ~: typ_int -> exists n, t = trm_int n.
Proof. introv V Ty. inverts V; inverts* Ty. Qed.

Lemma typing_beta : forall Y t1 t2 U T,
  empty ! Y |= trm_abs t1 ~: typ_arrow U T ->
  empty ! Y |= t2 ~: U ->
  empty ! Y |= t1 ^^ t2 ~: T.
Proof.
  introv H1 H2. inverts H1 as H1.
  pick_fresh x. rewrite (@subst_intro x).
  2:{ auto. }
  2:{ applys typing_regular H2. }
  forwards K: H1 x. auto.
  lets K': (@typing_subst empty U empty Y (t1 ^ x) T x t2).
  rewrite !concat_empty_r in K'. applys K' K H2.
Qed.

Lemma sto_typing_ref : forall Y mu l t T,
  Y |== mu -> l # mu -> value t -> empty ! Y |= t ~: T ->
  (Y & l ~ T) |== (mu & l ~ t) /\ extends Y (Y & l ~ T).
Proof.
  introv (Ok&Dom&Bd) Fr V Ty.
  asserts Ext: (extends Y (Y & l ~ T)).
  { applys extends_push. applys* Dom. }
  split; [ | exact Ext ].
  splits.
  { constructors. exact Ok. applys value_term V. }
  { intros l' Fr'. rewrite dom_push in Fr' |- *.
    rewrite notin_union in Fr' |- *. destruct Fr' as [F1 F2].
    split. exact F1. applys Dom F2. }
  { intros l' T' B. lets [(E1&E2)|(N&B')]: binds_push_inv B.
    { subst. exists t. splits. exact V. applys binds_push_eq.
      applys typing_extends Ty Ext. }
    { forwards (t'&V'&B''&Ty'): Bd B'. exists t'. splits.
      exact V'. applys binds_push_neq B'' N. applys typing_extends Ty' Ext. } }
Qed.

Lemma sto_typing_set : forall Y mu l t T,
  Y |== mu -> binds l T Y -> value t -> empty ! Y |= t ~: T ->
  Y |== (mu & l ~ t).
Proof.
  introv (Ok&Dom&Bd) Bl V Ty. splits.
  { constructors. exact Ok. applys value_term V. }
  { intros l' Fr'. rewrite dom_push in Fr'.
    rewrite notin_union in Fr'. destruct Fr' as [F1 F2]. applys Dom F2. }
  { intros l' T' B. tests N: (l' = l).
    { lets E: binds_functional B Bl. subst. exists t. splits.
      exact V. applys binds_push_eq. exact Ty. }
    { forwards (t'&V'&B''&Ty'): Bd B. exists t'. splits.
      exact V'. applys binds_push_neq B'' N. exact Ty'. } }
Qed.

Lemma coomnibig_soundness_gen : forall mu t Y T P,
  Y |== mu ->
  empty ! Y |= t ~: T ->
  (forall c, post Y T c -> P c) ->
  coomnibig (t,mu) P.
Proof.
  cofix IH. introv HS HT HP.
  tests Hv: (value t).
  { applys coomnibig_val. auto. applys HP. simpl. exists Y. splits; eauto using extends_refl. }
  inverts HT as.
  { introv Ok B. false. applys binds_empty_inv B. }
  { introv Hb. false Hv. constructors. applys typing_regular (typing_abs _ Hb). }
  { intros U H1 H2.
    tests Hv1: (value t1).
    { tests Hv2: (value t2).
      { lets (t1'&->): canonical_arrow Hv1 H1.
        applys coomnibig_beta.
        { destruct* HS. }
        { applys* typing_regular H1. }
        { auto. }
        { applys IH HS. applys* typing_beta. auto. } }
      { applys coomnibig_app_2 (post Y U) Hv1 Hv2.
        { applys IH HS H2. auto. }
        { introv (Y'&Ext&HS'&V'&Ty'). applys IH HS'.
          applys typing_app. applys typing_extends H1 Ext. apply Ty'.
          intros c Hc. applys HP. applys post_extends Ext Hc. } } }
    { applys coomnibig_app_1 (post Y (typ_arrow U T)) Hv1.
      { applys IH HS H1. auto. }
      { introv (Y'&Ext&HS'&V'&Ty'). applys IH HS'.
        applys typing_app Ty'. applys typing_extends H2 Ext.
        intros c Hc. applys HP. applys post_extends Ext Hc. } } }
  { introv Ok. false Hv. constructors. }
  { introv Ok. false Hv. constructors. }
  { introv Ok B. false Hv. constructors. }
  { introv H1. rename T0 into U.
    tests Hv1: (value t1).
    { applys coomnibig_ref.
      { destruct* HS. }
      { auto. }
      { introv Fr. lets (HS'&Ext): sto_typing_ref HS Fr Hv1 H1.
        applys HP. exists (Y & l ~ U). splits; [exact Ext | exact HS' | constructors | ].
        applys typing_loc. auto. applys binds_push_eq. } }
    { applys coomnibig_ref_1 (post Y U) Hv1.
      { applys IH HS H1. auto. }
      { introv (Y'&Ext&HS'&V'&Ty'). applys IH HS'.
        applys typing_ref Ty'.
        intros c Hc. applys HP. applys post_extends Ext Hc. } } }
  { introv H1.
    tests Hv1: (value t1).
    { lets (l&->&Bl): canonical_ref Hv1 H1.
      lets HS0: HS. destruct HS0 as (Ok&Dom&Bd).
      forwards (v&V&Bv&Tv): Bd Bl.
      applys coomnibig_get Bv. auto.
      applys HP. exists Y. splits; eauto using extends_refl. }
    { applys coomnibig_get_1 (post Y (typ_ref T)).
      { applys IH HS H1. auto. }
      { introv (Y'&Ext&HS'&V'&Ty'). applys IH HS'.
        applys typing_get Ty'.
        intros c Hc. applys HP. applys post_extends Ext Hc. } } }
  { intros U H1 H2.
    tests Hv1: (value t1).
    { tests Hv2: (value t2).
      { lets (l&->&Bl): canonical_ref Hv1 H1.
        applys coomnibig_set. destruct* HS. auto.
        applys HP. exists Y. splits.
          applys extends_refl.
          applys* sto_typing_set.
          constructors.
          applys typing_unit. auto. }
      { applys coomnibig_set_2 (post Y U) Hv1 Hv2.
        { applys IH HS H2. auto. }
        { introv (Y'&Ext&HS'&V'&Ty'). applys IH HS'.
          applys typing_set. applys typing_extends H1 Ext. apply Ty'.
          intros c Hc. applys HP. applys post_extends Ext Hc. } } }
    { applys coomnibig_set_1 (post Y (typ_ref U)) Hv1.
      { applys IH HS H1. auto. }
      { introv (Y'&Ext&HS'&V'&Ty'). applys IH HS'.
        applys typing_set Ty'. applys typing_extends H2 Ext.
        intros c Hc. applys HP. applys post_extends Ext Hc. } } }
  { introv H1.
    tests Hv1: (value t1).
    { lets (n&->): canonical_int Hv1 H1.
      applys coomnibig_rand. introv Hm.
      applys HP. exists Y. splits; eauto using extends_refl.
      }
    { applys coomnibig_rand_1 (post Y typ_int) Hv1.
      { applys IH HS H1. auto. }
      { introv (Y'&Ext&HS'&V'&Ty'). applys IH HS'.
        applys typing_rand Ty'.
        intros c Hc. applys HP. applys post_extends Ext Hc. } } }
Qed.


Theorem coomnibig_soundness_result : coomnibig_soundness.
Proof.
  introv HS HT. applys coomnibig_soundness_gen HS HT. auto.
Qed.

