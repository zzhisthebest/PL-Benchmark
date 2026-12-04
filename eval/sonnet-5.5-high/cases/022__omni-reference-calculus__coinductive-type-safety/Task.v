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


(* ---------- Helpers ---------- *)

Fixpoint tfv (t : trm) : vars :=
  match t with
  | trm_bvar _ => \{}
  | trm_fvar x => \{x}
  | trm_abs t1 => tfv t1
  | trm_app t1 t2 => tfv t1 \u tfv t2
  | trm_unit => \{}
  | trm_int _ => \{}
  | trm_loc _ => \{}
  | trm_ref t1 => tfv t1
  | trm_get t1 => tfv t1
  | trm_set t1 t2 => tfv t1 \u tfv t2
  | trm_rand t1 => tfv t1
  end.

Fixpoint tsubst (z : var) (u : trm) (t : trm) {struct t} : trm :=
  match t with
  | trm_bvar i => trm_bvar i
  | trm_fvar x => If x = z then u else trm_fvar x
  | trm_abs t1 => trm_abs (tsubst z u t1)
  | trm_app t1 t2 => trm_app (tsubst z u t1) (tsubst z u t2)
  | trm_unit => trm_unit
  | trm_int n => trm_int n
  | trm_loc l => trm_loc l
  | trm_ref t1 => trm_ref (tsubst z u t1)
  | trm_get t1 => trm_get (tsubst z u t1)
  | trm_set t1 t2 => trm_set (tsubst z u t1) (tsubst z u t2)
  | trm_rand t1 => trm_rand (tsubst z u t1)
  end.

Lemma tsubst_fresh : forall z u t,
  z \notin tfv t -> tsubst z u t = t.
Proof.
  induction t; simpl; intros Fr; auto;
    try (rewrite notin_union in Fr; destruct Fr as [F1 F2]);
    try (rewrite IHt; auto);
    try (rewrite IHt1; auto; rewrite IHt2; auto).
  case_if; auto. rewrite notin_singleton in Fr. false.
Qed.

Lemma open_rec_term_core : forall t j v i u,
  i <> j -> open_rec j v t = open_rec i u (open_rec j v t) ->
  t = open_rec i u t.
Proof.
  induction t; introv Neq Eq; simpl in *.
  - revert Eq. case_if; case_if; intros;
      first [solve [auto] | (false; apply Neq; congruence) | (simpl in Eq; case_if; auto)].
  - auto.
  - inversion Eq. f_equal. eapply IHt with (j := S j) (i := S i) (v := v); eauto.
  - inversion Eq. f_equal; [eapply IHt1 | eapply IHt2]; eauto.
  - auto.
  - auto.
  - auto.
  - inversion Eq. f_equal. eapply IHt; eauto.
  - inversion Eq. f_equal. eapply IHt; eauto.
  - inversion Eq. f_equal; [eapply IHt1 | eapply IHt2]; eauto.
  - inversion Eq. f_equal. eapply IHt; eauto.
Qed.

Lemma open_rec_term : forall t u,
  term t -> forall k, t = open_rec k u t.
Proof.
  intros t u Ht. induction Ht; intros k; simpl; f_equal; auto.
  destruct (var_fresh (L \u tfv t1)) as [x Hx].
  rewrite notin_union in Hx. destruct Hx as [H1 H2].
  eapply open_rec_term_core with (j := 0) (v := trm_fvar x); eauto.
Qed.

Lemma tsubst_open_rec : forall z u w t n,
  term u ->
  tsubst z u (open_rec n w t) = open_rec n (tsubst z u w) (tsubst z u t).
Proof.
  intros z u w t n Tu. gen n. induction t; intros k; simpl; auto;
    try (rewrite IHt; auto; fail);
    try (rewrite IHt1; rewrite IHt2; auto; fail).
  - case_if; simpl; auto.
  - case_if; simpl; auto. apply open_rec_term; auto.
Qed.

Lemma tsubst_open_var : forall x y u t,
  y <> x -> term u -> (tsubst x u t) ^ y = tsubst x u (t ^ y).
Proof.
  intros. unfold open. rewrite tsubst_open_rec; auto. simpl. case_if. auto.
Qed.

Lemma tsubst_intro : forall x t u,
  x \notin tfv t -> term u -> t ^^ u = tsubst x u (t ^ x).
Proof.
  intros. unfold open. rewrite tsubst_open_rec; auto. simpl. case_if.
  rewrite tsubst_fresh; auto.
Qed.

Lemma typing_ok_env : forall E Y t T,
  E ! Y |= t ~: T -> ok E.
Proof.
  induction 1; auto.
  destruct (var_fresh L) as [x Hx].
  specialize (H0 x Hx). apply ok_push_inv in H0. destruct H0; auto.
Qed.

Lemma typing_term : forall E Y t T,
  E ! Y |= t ~: T -> term t.
Proof.
  induction 1; try constructor; auto.
  eapply term_abs; eauto.
Qed.

Lemma typing_weaken_Y : forall E Y Y' t T,
  E ! Y |= t ~: T -> extends Y Y' -> E ! Y' |= t ~: T.
Proof.
  induction 1; intros Ext; try (econstructor; eauto; fail).
Qed.

Lemma typing_weaken : forall G E F Y t T,
  (E & G) ! Y |= t ~: T -> ok (E & F & G) -> (E & F & G) ! Y |= t ~: T.
Proof.
  introv Typ. remember (E & G) as K. gen E G F.
  induction Typ; introv EQ Ok; subst; auto.
  - constructor; auto. apply binds_weaken; auto.
  - apply typing_abs with (L := L \u dom (E0 & F & G)). intros x Fr.
    rewrite notin_union in Fr. destruct Fr as [Fr1 Fr2].
    rewrite <- concat_assoc.
    apply H0; auto.
    + rewrite concat_assoc. auto.
    + rewrite concat_assoc. apply ok_push; auto.
  - econstructor; eauto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto.
  - constructor; auto.
Qed.

Lemma typing_weaken_r : forall E F Y t T,
  E ! Y |= t ~: T -> ok (E & F) -> (E & F) ! Y |= t ~: T.
Proof.
  intros. assert (HH: (E & empty) ! Y |= t ~: T) by (rewrite concat_empty_r; auto).
  apply typing_weaken with (F := F) in HH.
  - rewrite concat_empty_r in HH. auto.
  - rewrite concat_empty_r; auto.
Qed.

Lemma typing_subst : forall F E Y t T z U u,
  (E & z ~ U & F) ! Y |= t ~: T ->
  E ! Y |= u ~: U ->
  (E & F) ! Y |= tsubst z u t ~: T.
Proof.
  introv Typ Typu. assert (Tu : term u) by (eapply typing_term; eauto).
  remember (E & z ~ U & F) as K. gen F.
  induction Typ; intros F0 EQ; subst; simpl.
  - assert (Ok': ok (E & F0)) by (eapply ok_remove; eauto).
    case_if.
    + subst. assert (T = U) by (eapply binds_middle_eq_inv; eauto). subst.
      apply typing_weaken_r; auto.
    + constructor; auto. eapply binds_remove; eauto.
  - apply typing_abs with (L := L \u \{z}). intros x Fr.
    rewrite notin_union in Fr. destruct Fr as [Fr1 Fr2].
    rewrite notin_singleton in Fr2.
    rewrite tsubst_open_var; auto.
    rewrite <- concat_assoc. apply H0; auto.
    rewrite concat_assoc. auto.
  - econstructor; eauto.
  - constructor. eapply ok_remove; eauto.
  - constructor. eapply ok_remove; eauto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto.
  - constructor; auto.
Qed.

Lemma typing_open : forall L Y t U T u,
  (forall x, x \notin L -> (empty & x ~ U) ! Y |= t ^ x ~: T) ->
  empty ! Y |= u ~: U ->
  empty ! Y |= t ^^ u ~: T.
Proof.
  intros. destruct (var_fresh (L \u tfv t)) as [x Hx].
  rewrite notin_union in Hx. destruct Hx as [H1 H2].
  assert (Tu : term u) by (eapply typing_term; eauto).
  rewrite (@tsubst_intro x t u H2 Tu).
  assert (HH: (empty & x ~ U & empty) ! Y |= t ^ x ~: T)
    by (rewrite concat_empty_r; auto).
  apply (typing_subst HH) in H0. rewrite concat_empty_r in H0. auto.
Qed.

Lemma value_term : forall t, value t -> term t.
Proof. intros. inversion H; subst; first [assumption | constructor]. Qed.

Lemma canon_arrow : forall Y t T1 T2,
  value t -> empty ! Y |= t ~: typ_arrow T1 T2 -> exists t1, t = trm_abs t1.
Proof. intros. inversion H; subst; inversion H0; subst; eauto. Qed.

Lemma canon_int : forall Y t,
  value t -> empty ! Y |= t ~: typ_int -> exists n, t = trm_int n.
Proof. intros. inversion H; subst; inversion H0; subst; eauto. Qed.

Lemma canon_ref : forall Y t T,
  value t -> empty ! Y |= t ~: typ_ref T -> exists l, t = trm_loc l /\ binds l T Y.
Proof. intros. inversion H; subst; inversion H0; subst; eauto. Qed.

Lemma extends_refl : forall (Y:phi), extends Y Y.
Proof. unfold extends; auto. Qed.

Lemma extends_trans : forall (Y1 Y2 Y3:phi),
  extends Y1 Y2 -> extends Y2 Y3 -> extends Y1 Y3.
Proof. unfold extends; auto. Qed.

Lemma post_value : forall Y Y0 T t mu,
  value t -> Y |== mu -> empty ! Y |= t ~: T -> extends Y0 Y ->
  post Y0 T (t, mu).
Proof. intros. unfold post. exists Y. splits; auto. Qed.

Lemma post_ref : forall Y Y0 T t1 mu l,
  value t1 -> Y |== mu -> empty ! Y |= t1 ~: T -> extends Y0 Y ->
  l # mu ->
  post Y0 (typ_ref T) (trm_loc l, mu & l ~ t1).
Proof.
  intros Y Y0 T t1 mu l Val Sto Typ Ext Fr.
  destruct Sto as [Ok [Dom Bnd]].
  assert (FrY: l # Y) by auto.
  assert (ExtY: extends Y (Y & l ~ T)).
  { intros x v B. apply binds_push_neq; auto.
    intro Eq. subst. eapply binds_fresh_inv; eauto. }
  unfold post. exists (Y & l ~ T). splits.
  - eapply extends_trans; eauto.
  - splits.
    + constructor; auto. apply value_term; auto.
    + intros l' Fl. rewrite dom_push in Fl. rewrite dom_push.
      rewrite notin_union in Fl. destruct Fl as [F1 F2].
      rewrite notin_union. split; auto.
    + intros l' T' B. apply binds_push_inv in B.
      destruct B as [[? ?] | [? B]]; subst.
      * exists t1. splits; auto.
        all: first [apply binds_push_eq | eapply typing_weaken_Y; eauto].
      * destruct (Bnd _ _ B) as [t [V [B' Ty]]].
        exists t. splits; auto.
        all: first [apply binds_push_neq; auto | eapply typing_weaken_Y; eauto].
  - constructor.
  - constructor.
    + auto.
    + apply binds_push_eq.
Qed.

Lemma post_set : forall Y Y0 T t2 mu l,
  value t2 -> Y |== mu -> empty ! Y |= t2 ~: T -> binds l T Y ->
  extends Y0 Y ->
  post Y0 typ_unit (trm_unit, mu & l ~ t2).
Proof.
  intros Y Y0 T t2 mu l Val Sto Typ Bl Ext.
  assert (Sto' := Sto).
  destruct Sto as [Ok [Dom Bnd]].
  unfold post. exists Y. splits; auto.
  - splits.
    + constructor; auto. apply value_term; auto.
    + intros l' Fl. rewrite dom_push in Fl.
      rewrite notin_union in Fl. destruct Fl as [F1 F2]. auto.
    + intros l' T' B.
      destruct (Bnd _ _ B) as [t [V [B' Ty]]].
      destruct (classic (l' = l)) as [?|?].
      * subst. assert (T' = T) by (eapply binds_functional; eauto). subst.
        exists t2. splits; auto.
        all: try apply binds_push_eq.
      * exists t. splits; auto.
        all: try (apply binds_push_neq; auto).
  - constructor.
  - constructor; try apply ok_empty.
Qed.

Lemma post_get : forall Y Y0 T mu l,
  Y |== mu -> binds l T Y -> extends Y0 Y ->
  exists t, binds l t mu /\ post Y0 T (t, mu).
Proof.
  intros Y Y0 T mu l Sto Bl Ext.
  assert (Sto' := Sto).
  destruct Sto as [Ok [Dom Bnd]].
  destruct (Bnd _ _ Bl) as [t [V [B' Ty]]].
  exists t. split; auto.
  eapply post_value; eauto.
Qed.

Lemma coomnibig_main : forall t mu Y T Y0,
  Y |== mu -> empty ! Y |= t ~: T -> extends Y0 Y ->
  coomnibig (t,mu) (post Y0 T).
Proof.
  cofix CIH.
  intros t mu Y T Y0 Sto Typ Ext.
  inversion Typ; subst.
  - false. eapply binds_empty_inv; eauto.
  - apply coomnibig_val.
    + simpl. constructor. eapply typing_term; eauto.
    + eapply post_value; eauto. constructor. eapply typing_term; eauto.
  - destruct (classic (value t1)) as [Hv1|Hv1].
    + destruct (classic (value t2)) as [Hv2|Hv2].
      * destruct (canon_arrow Hv1 H) as [t' ?]. subst.
        inversion H; subst.
        eapply coomnibig_beta.
        -- exact (proj1 Sto).
        -- exact (value_term Hv1).
        -- exact Hv2.
        -- eapply CIH; [exact Sto | eapply typing_open; eauto | exact Ext].
      * eapply coomnibig_app_2 with (P1 := post Y T1); auto.
        -- eapply CIH; eauto using extends_refl.
        -- intros t2' mu' HP. destruct HP as [Y' [E1 [S1 [V1 T1']]]].
           eapply CIH; eauto.
           ++ econstructor; eauto. eapply typing_weaken_Y; eauto.
           ++ eapply extends_trans; eauto.
    + eapply coomnibig_app_1 with (P1 := post Y (typ_arrow T1 T)); auto.
      * eapply CIH; eauto using extends_refl.
      * intros t1' mu' HP. destruct HP as [Y' [E1 [S1 [V1 T1']]]].
        eapply CIH; eauto.
        -- econstructor; eauto. eapply typing_weaken_Y; eauto.
        -- eapply extends_trans; eauto.
  - apply coomnibig_val.
    + simpl. constructor.
    + eapply post_value; eauto. constructor.
  - apply coomnibig_val.
    + simpl. constructor.
    + eapply post_value; eauto. constructor; try apply ok_empty.
  - apply coomnibig_val.
    + simpl. constructor.
    + eapply post_value; eauto. constructor; auto.
  - destruct (classic (value t1)) as [Hv1|Hv1].
    + apply coomnibig_ref; auto.
      * exact (proj1 Sto).
      * intros l Fl. eapply post_ref; eauto.
    + eapply coomnibig_ref_1 with (P1 := post Y T0); auto.
      * eapply CIH; eauto using extends_refl.
      * intros t1' mu' HP. destruct HP as [Y' [E1 [S1 [V1 T1']]]].
        eapply CIH; eauto.
        -- constructor; auto.
        -- eapply extends_trans; eauto.
  - eapply coomnibig_get_1 with (P1 := post Y (typ_ref T)).
    + eapply CIH; eauto using extends_refl.
    + intros t1' mu' HP. destruct HP as [Y' [E1 [S1 [V1 T1']]]].
      destruct (canon_ref V1 T1') as [l [? Bl]]. subst.
      destruct (post_get S1 Bl (extends_trans Ext E1)) as [t [Bt Pt]].
      eapply coomnibig_get.
      * exact (proj1 S1).
      * exact Bt.
      * exact Pt.
  - destruct (classic (value t1)) as [Hv1|Hv1].
    + destruct (classic (value t2)) as [Hv2|Hv2].
      * destruct (canon_ref Hv1 H) as [l [? Bl]]. subst.
        eapply coomnibig_set.
        -- exact (proj1 Sto).
        -- exact Hv2.
        -- eapply post_set; eauto.
      * eapply coomnibig_set_2 with (P1 := post Y T0); auto.
        -- eapply CIH; eauto using extends_refl.
        -- intros t2' mu' HP. destruct HP as [Y' [E1 [S1 [V1 T1']]]].
           eapply CIH; eauto.
           ++ econstructor; eauto. eapply typing_weaken_Y; eauto.
           ++ eapply extends_trans; eauto.
    + eapply coomnibig_set_1 with (P1 := post Y (typ_ref T0)); auto.
      * eapply CIH; eauto using extends_refl.
      * intros t1' mu' HP. destruct HP as [Y' [E1 [S1 [V1 T1']]]].
        eapply CIH; eauto.
        -- econstructor; eauto. eapply typing_weaken_Y; eauto.
        -- eapply extends_trans; eauto.
  - destruct (classic (value t1)) as [Hv1|Hv1].
    + destruct (canon_int Hv1 H) as [n ?]. subst.
      apply coomnibig_rand. intros m Hm.
      eapply post_value; eauto. 
      * constructor.
      * constructor; try apply ok_empty.
    + eapply coomnibig_rand_1 with (P1 := post Y typ_int); auto.
      * eapply CIH; eauto using extends_refl.
      * intros t1' mu' HP. destruct HP as [Y' [E1 [S1 [V1 T1']]]].
        eapply CIH; eauto.
        -- constructor; auto.
        -- eapply extends_trans; eauto.
Qed.

Theorem coomnibig_soundness_result : coomnibig_soundness.
Proof.
  intros mu t Y T Sto Typ.
  eapply coomnibig_main; eauto using extends_refl.
Qed.
