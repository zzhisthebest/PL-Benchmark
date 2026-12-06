Require Export Arith.EqNat.

From Stdlib Require Export PeanoNat.

Require Export stlc1.

Require Export stlc2.

Inductive equiv_val : stack vl_stack -> vl -> vl_stack -> Prop :=
  | equiv_const : forall b st, equiv_val st (vbool b) (vbool_stack b)
  | equiv_abs : forall H1 H2 idx lS i t c1 c2 H fr,
                      get_stack_frame lS i = Some (fr, idx) ->
                      equiv_env lS (Def H1 H2 idx) (H, (fr, idx)) ->
                      equiv_val lS (vabs (Def H1 H2 idx) c1 t c2) (vabs_stack H i c1 t c2)
with equiv_env : stack vl_stack -> venv -> venv_stack -> Prop :=
  | eqv_forall : forall lS H1 H1s H2 H2s H20,
                      Forall2(fun v vs => equiv_val lS v vs) H1 H1s ->
                      Forall2(fun v vs => equiv_val lS v vs) H2 H2s ->
                      equiv_env lS (Def H1 (H2++H20) (length H20)) (H1s, (H2s, length H20))
.

Inductive equiv_opt: stack vl_stack -> option (vl) -> option (vl_stack) -> Prop :=
| e_stuck : forall lS, equiv_opt lS None None
| e_val : forall lS v v_stack, equiv_val lS v v_stack -> equiv_opt lS (Some v) ((Some v_stack)).

Inductive equiv_res: stack vl_stack -> option (option vl) -> option (option vl_stack) -> Prop :=
| e_time : forall lS, equiv_res lS None None
| e_res : forall lS v v_stack, equiv_opt lS v v_stack -> equiv_res lS ((Some v)) ((Some v_stack)).


(* ---------- index lemmas ---------- *)

Lemma index_lt {X : Type} : forall n (l : list X) a,
  index n l = Some a -> n < length l.
Proof.
  induction l; simpl; intros. discriminate.
  destruct (Nat.eqb_spec n (length l)). lia. apply IHl in H. lia.
Qed.

Lemma index_ge {X : Type} : forall n (l : list X),
  length l <= n -> index n l = None.
Proof.
  induction l; simpl; intros. auto.
  destruct (Nat.eqb_spec n (length l)). lia. apply IHl. lia.
Qed.

Lemma index_app_some {X : Type} : forall n (l l' : list X) a,
  index n l = Some a -> index n (l' ++ l) = Some a.
Proof.
  induction l'; simpl; intros. auto.
  rewrite (IHl' a0) by auto. apply index_lt in H.
  destruct (Nat.eqb_spec n (length (l' ++ l))); auto.
  rewrite length_app in e. lia.
Qed.

Lemma index_app_ge {X : Type} : forall n (l1 l2 : list X),
  length l2 <= n -> index n (l1 ++ l2) = index (n - length l2) l1.
Proof.
  induction l1; simpl; intros.
  - rewrite index_ge by auto. auto.
  - rewrite length_app. rewrite IHl1 by auto.
    destruct (Nat.eqb_spec n (length l1 + length l2));
    destruct (Nat.eqb_spec (n - length l2) (length l1)); auto; lia.
Qed.

Lemma index_last {X : Type} : forall (l l' : list X) a,
  index (length l) (l' ++ a :: l) = Some a.
Proof.
  intros. apply (index_app_some (length l) (a :: l) l' a). simpl. rewrite Nat.eqb_refl. auto.
Qed.

Lemma Forall2_index {A B : Type} (R : A -> B -> Prop) : forall l1 l2 n,
  Forall2 R l1 l2 ->
  (index n l1 = None /\ index n l2 = None) \/
  exists a b, index n l1 = Some a /\ index n l2 = Some b /\ R a b.
Proof.
  intros l1 l2 n H. induction H; simpl. left; auto.
  rewrite (Forall2_length H0). destruct (n =? length l'); [right; eauto | exact IHForall2].
Qed.

(* ---------- stack lemmas ---------- *)

Lemma stack_split_app : forall lS' fr lS,
  stack_split (lS' ++ fr :: lS) (length (fr :: lS)) = Some (lS', fr :: lS).
Proof.
  induction lS'; intros.
  - simpl. rewrite Nat.eqb_refl. auto.
  - change ((a :: lS') ++ fr :: lS) with (a :: (lS' ++ fr :: lS)).
    unfold stack_split; fold stack_split. rewrite IHlS'.
    replace (length (a :: lS' ++ fr :: lS) =? length (fr :: lS)) with false; auto.
    symmetry. apply Nat.eqb_neq. simpl. rewrite length_app. simpl. lia.
Qed.

Lemma stack_split_eq : forall st n a b,
  stack_split st n = Some (a, b) -> st = a ++ b.
Proof.
  induction st; intros n a0 b H. discriminate.
  unfold stack_split in H; fold stack_split in H.
  destruct (length (a :: st) =? n). inversion H; subst; auto.
  destruct (stack_split st n) as [[l1 l2]|] eqn:E; inversion H; subst.
  simpl. f_equal. eauto.
Qed.

Lemma sc_env_app_r : forall X st, sc_env (X ++ st) -> sc_env st.
Proof.
  induction X; simpl; intros; auto. inversion H; auto.
Qed.

Lemma sc_env_index : forall st i fr,
  sc_env st -> index i st = Some fr -> Forall (fun v => wf_val Second v) (fst fr).
Proof.
  induction 1; simpl; intros. discriminate.
  destruct (i =? length vstack). inversion H1; subst; auto. auto.
Qed.

Lemma sc_env_frame : forall st i fr,
  sc_env st -> get_stack_frame st i = Some fr -> Forall (fun v => wf_val Second v) (fst fr).
Proof.
  intros. destruct i; simpl in *. inversion H0; subst; simpl; auto.
  eapply sc_env_index; eauto.
Qed.

Lemma fc_env_index : forall h i v, fc_env h -> index i h = Some v -> wf_val First v.
Proof.
  induction 1; simpl; intros. discriminate.
  destruct (i =? length vheap). inversion H1; subst; auto. auto.
Qed.

Lemma wf_first_second : forall v, wf_val First v -> wf_val Second v.
Proof. intros. inversion H; constructor; auto. Qed.

Lemma Forall_index {X : Type} (P : X -> Prop) : forall l i x,
  Forall P l -> index i l = Some x -> P x.
Proof.
  induction 1; simpl; intros. discriminate.
  destruct (i =? length l). inversion H1; subst; auto. auto.
Qed.

Lemma shape3 {A : Type} : forall (X3 X2 X1 so : list A) f,
  exists X, X3 ++ f :: X2 ++ X1 ++ so = X ++ so.
Proof. intros. exists (X3 ++ f :: X2 ++ X1). rewrite <- !app_assoc. simpl. rewrite <- !app_assoc. reflexivity. Qed.

(* ---------- induction principle for equiv_val / equiv_env ---------- *)

Section EquivInd.
  Variable P : stack vl_stack -> vl -> vl_stack -> Prop.
  Variable Q : stack vl_stack -> venv -> venv_stack -> Prop.
  Hypothesis Hc : forall b st, P st (vbool b) (vbool_stack b).
  Hypothesis Ha : forall H1 H2 idx lS i t c1 c2 H fr,
      get_stack_frame lS i = Some (fr, idx) ->
      Q lS (Def H1 H2 idx) (H, (fr, idx)) ->
      P lS (vabs (Def H1 H2 idx) c1 t c2) (vabs_stack H i c1 t c2).
  Hypothesis He : forall lS H1 H1s H2 H2s H20,
      Forall2 (fun v vs => P lS v vs) H1 H1s ->
      Forall2 (fun v vs => P lS v vs) H2 H2s ->
      Q lS (Def H1 (H2 ++ H20) (length H20)) (H1s, (H2s, length H20)).

  Fixpoint equiv_val_ind2 lS v vs (h : equiv_val lS v vs) {struct h} : P lS v vs :=
    match h in equiv_val lS v vs return P lS v vs with
    | equiv_const b st => Hc b st
    | equiv_abs H1 H2 idx lS i t c1 c2 H fr Hg Hen =>
        Ha H1 H2 idx lS i t c1 c2 H fr Hg (equiv_env_ind2 _ _ _ Hen)
    end
  with equiv_env_ind2 lS e es (h : equiv_env lS e es) {struct h} : Q lS e es :=
    match h in equiv_env lS e es return Q lS e es with
    | eqv_forall lS H1 H1s H2 H2s H20 F1 F2 =>
        let F := (fix F l1 l2 (f : Forall2 (fun v vs => equiv_val lS v vs) l1 l2)
                    : Forall2 (fun v vs => P lS v vs) l1 l2 :=
                    match f in Forall2 _ l1 l2 return Forall2 (fun v vs => P lS v vs) l1 l2 with
                    | @Forall2_nil _ _ _ => @Forall2_nil _ _ _
                    | @Forall2_cons _ _ _ x y l l' r f' =>
                        @Forall2_cons _ _ _ x y l l' (equiv_val_ind2 lS x y r) (F l l' f')
                    end) in
        He lS H1 H1s H2 H2s H20 (F H1 H1s F1) (F H2 H2s F2)
    end.
End EquivInd.

Lemma Forall2_imp {A B : Type} (R1 R2 : A -> B -> Prop) : forall l1 l2,
  (forall a b, R1 a b -> R2 a b) -> Forall2 R1 l1 l2 -> Forall2 R2 l1 l2.
Proof. intros. induction H0; constructor; auto. Qed.

Lemma equiv_weaken_both :
  (forall lS v vs, equiv_val lS v vs -> forall X, equiv_val (X ++ lS) v vs) /\
  (forall lS e es, equiv_env lS e es -> forall X, equiv_env (X ++ lS) e es).
Proof.
  split; [refine (equiv_val_ind2 (fun lS v vs => forall X, equiv_val (X ++ lS) v vs)
                     (fun lS e es => forall X, equiv_env (X ++ lS) e es) _ _ _)
         | refine (equiv_env_ind2 (fun lS v vs => forall X, equiv_val (X ++ lS) v vs)
                     (fun lS e es => forall X, equiv_env (X ++ lS) e es) _ _ _)];
  intros.
  all: try constructor.
  all: try (econstructor; [ | auto]; destruct i; simpl in *; auto; apply index_app_some; auto).
  all: eapply Forall2_imp; [ | eauto]; simpl; auto.
Qed.

Lemma equiv_val_weaken : forall lS v vs X, equiv_val lS v vs -> equiv_val (X ++ lS) v vs.
Proof. intros. apply equiv_weaken_both; auto. Qed.

Lemma equiv_env_weaken : forall lS e es X, equiv_env lS e es -> equiv_env (X ++ lS) e es.
Proof. intros. apply equiv_weaken_both; auto. Qed.

Lemma equiv_vals_weaken : forall lS l ls X,
  Forall2 (fun v vs => equiv_val lS v vs) l ls -> Forall2 (fun v vs => equiv_val (X ++ lS) v vs) l ls.
Proof. intros. eapply Forall2_imp; [ | eauto]. intros; apply equiv_val_weaken; auto. Qed.

Lemma equiv_first_any :
  forall lS v vs, equiv_val lS v vs -> wf_val First vs -> forall lS2, equiv_val lS2 v vs.
Proof.
  refine (equiv_val_ind2 (fun lS v vs => wf_val First vs -> forall lS2, equiv_val lS2 v vs) (fun lS e es => fst (snd es) = [] -> fc_env (fst es) ->
                                          forall lS2, equiv_env lS2 e es) _ _ _).
  - intros; constructor.
  - intros H1 H2 idx lS i t c1 c2 Hh fr Hg HQ Hwf lS2.
    inversion Hwf; subst. simpl in Hg. inversion Hg; subst.
    econstructor. reflexivity. apply HQ; simpl; auto.
  - intros lS G1 H1s H2 H2s H20 F1 F2 Hnil Hfc lS2.
    simpl in *. subst. inversion F2; subst. constructor; [ | constructor].
    clear F2. generalize dependent H1s.
    induction G1; intros; inversion F1; subst; inversion Hfc; subst; constructor; auto.
Qed.

(* ---------- shape / well-formedness of the stack evaluator ---------- *)

Ltac wf_triv Hst :=
  inversion Hst; subst; split; [exists []; reflexivity | split; auto; intros ? Hx; inversion Hx; subst; constructor].

Lemma teval_stack_wf : forall k st_max st_over env t n v st,
  teval_stack k st_max st_over env t n = (v, st) ->
  fc_env env -> sc_env st_over ->
  (exists X, st = X ++ st_over) /\ sc_env st /\
  (forall x, v = Some (Some x) -> wf_val n x).
Proof.
  induction k; intros st_max st_over env t n v st Hst Hfc Hsc.
  - simpl in Hst. wf_triv Hst.
  - cbn [teval_stack] in Hst.
    destruct (stack_split st_over st_max) as [[sa sb]|] eqn:Esp; [ | wf_triv Hst].
    pose proof (stack_split_eq _ _ _ _ Esp) as Eso.
    assert (Hscb : sc_env sb) by (subst; eapply sc_env_app_r; eauto).
    assert (Triv : forall x, (Some x, st_over) = (v, st) -> (forall y, x = Some y -> wf_val n y) ->
              (exists X, st = X ++ st_over) /\ sc_env st /\
              (forall x, v = Some (Some x) -> wf_val n x)).
    { intros. inversion H; subst. split; [exists []; auto | split; auto].
      intros. inversion H1; subst; auto. }
    destruct t.
    + eapply Triv; eauto. intros. inversion H; constructor.
    + eapply Triv; eauto. intros. inversion H; constructor.
    + destruct v0 as [[] i]; destruct n; eapply Triv; eauto; simpl; intros; try discriminate.
      * eapply fc_env_index; eauto.
      * apply wf_first_second. eapply fc_env_index; eauto.
      * destruct sb as [|[fl off] sb']; try discriminate.
        destruct (off <=? i); try discriminate. inversion Hscb; subst.
        eapply Forall_index; eauto.
    + destruct (teval_stack k st_max st_over env t1 Second) as [r1 st1] eqn:E1.
      destruct (IHk _ _ _ _ _ _ _ E1 Hfc Hsc) as [[X1 HX1] [Hsc1 Hwf1]].
      destruct r1 as [[v1|]|]; [ | wf_triv Hst | wf_triv Hst].
      destruct v1 as [b | env2 i m ey retcl]; [wf_triv Hst | ].
      assert (Hw1 := Hwf1 _ eq_refl).
      assert (Hfc2 : fc_env env2) by (inversion Hw1; auto).
      destruct retcl, n; simpl in Hst; [ | | wf_triv Hst | ].
      all: destruct (teval_stack k st_max st1 env t2 m) as [r2 st2] eqn:E2.
      all: destruct (IHk _ _ _ _ _ _ _ E2 Hfc Hsc1) as [[X2 HX2] [Hsc2 Hwf2]].
      all: destruct r2 as [[vx|]|]; [ | wf_triv Hst | wf_triv Hst].
      all: assert (Hwx := Hwf2 _ eq_refl).
      all: destruct (get_stack_frame st1 i) as [[frl fidx]|] eqn:Eg; [ | wf_triv Hst].
      all: pose proof (sc_env_frame _ _ _ Hsc1 Eg) as Hfrl; simpl in Hfrl.
      all: destruct m; simpl in Hst.
      all: match type of Hst with context [teval_stack ?kk ?a ?b ?c ?e ?d] =>
             destruct (teval_stack kk a b c e d) as [r3 st3] eqn:E3 end.
      all: edestruct (IHk _ _ _ _ _ _ _ E3) as [[X3 HX3] [Hsc3 Hwf3]];
             [ repeat constructor; auto
             | constructor; auto; repeat constructor; auto | ].
      all: destruct r3 as [[v3|]|]; inversion Hst; subst; (split; [ | split]);
        try solve [exists []; reflexivity | apply shape3];
        auto; intros ? Hx; inversion Hx; subst; eauto using wf_first_second.
    + destruct n; destruct sb as [|[fl off] sb']; eapply Triv; eauto; intros y Hy;
        inversion Hy; subst; constructor; auto.
Qed.

Lemma ev_cons1 : forall S f v vs, equiv_val S v vs -> equiv_val (f :: S) v vs.
Proof. intros. apply (equiv_val_weaken _ _ _ [f]); auto. Qed.

Lemma ev_cons2 : forall S X f v vs, equiv_val S v vs -> equiv_val (f :: X ++ S) v vs.
Proof. intros. apply (equiv_val_weaken _ _ _ (f :: X)); auto. Qed.

Lemma evs_cons2 : forall S X f l ls,
  Forall2 (fun v vs => equiv_val S v vs) l ls ->
  Forall2 (fun v vs => equiv_val (f :: X ++ S) v vs) l ls.
Proof. intros. apply (equiv_vals_weaken _ _ _ (f :: X)); auto. Qed.

Lemma res_transfer : forall st st' tv r,
  equiv_res st tv r ->
  (forall vs, r = Some (Some vs) -> wf_val First vs) ->
  equiv_res st' tv r.
Proof.
  intros. inversion H; subst; constructor.
  inversion H1; subst; constructor.
  eapply equiv_first_any; eauto.
Qed.

Lemma teval_equiv_gen : forall k n t env lS lS' fr env_stack v_stack st,
  teval_stack k (length (fr::lS)) (lS' ++ fr::lS) env_stack t n = (v_stack, st) ->
  equiv_env (fr::lS) env (env_stack,fr) -> fc_env env_stack -> sc_env (lS' ++ fr::lS) ->
  equiv_res st (teval k env t n) v_stack.
Proof.
  induction k; intros n t env lS lS' fr env_stack v_stack st Hst Heq Hfc Hsc.
  - simpl in Hst. inversion Hst; subst. constructor.
  - cbn [teval_stack] in Hst. rewrite stack_split_app in Hst.
    inversion Heq as [lS0 H1 H1s H2 H2s H20 F1 F2 EE1 EE2 EE3]; subst.
    destruct t.
    + simpl in Hst. inversion Hst; subst. simpl. repeat constructor.
    + simpl in Hst. inversion Hst; subst. simpl. repeat constructor.
    + destruct v as [[] i]; destruct n; simpl in Hst; inversion Hst; subst; simpl.
      * destruct (Forall2_index _ _ _ i F1) as [[-> ->]|(a&b&->&->&R)]; repeat constructor.
        apply equiv_val_weaken; auto.
      * destruct (Forall2_index _ _ _ i F1) as [[-> ->]|(a&b&->&->&R)]; repeat constructor.
        apply equiv_val_weaken; auto.
      * destruct (Nat.leb_spec (length (H2 ++ H20)) i); [rewrite index_ge by auto | ];
          repeat constructor.
      * destruct (Nat.leb_spec (length H20) i); [rewrite index_app_ge by auto | repeat constructor].
        destruct (Forall2_index _ _ _ (i - length H20) F2) as [[-> ->]|(a&b&->&->&R)];
          repeat constructor.
        apply equiv_val_weaken; auto.
    + simpl in Hst. simpl.
      match type of Hst with context [teval_stack k ?a ?b ?e t1 Second] =>
        destruct (teval_stack k a b e t1 Second) as [r1 st1] eqn:E1 end.
      pose proof (IHk Second t1 _ lS lS' _ _ r1 st1 E1 Heq Hfc Hsc) as IH1.
      destruct (teval_stack_wf _ _ _ _ _ _ _ _ E1 Hfc Hsc) as [[X1 HX1] [Hsc1 Hwf1]].
      rewrite app_assoc in HX1.
      remember (teval k (Def H1 (H2 ++ H20) (length H20)) t1 Second) as tv1 eqn:T1. clear T1.
      inversion IH1 as [|? o os Ho]; subst; [inversion Hst; subst; constructor | ].
      inversion Ho as [|? v1 vs1 Hv]; subst; [inversion Hst; subst; repeat constructor | ].
      inversion Hv as [b ?|G1 G2 gidx ? i t c1 c2 Gs gfr Hg Hge]; subst;
        [inversion Hst; subst; repeat constructor | ].
      inversion Hge as [? K1 K1s K2 K2s K20 KF1 KF2]; subst.
      assert (Hw1 := Hwf1 _ eq_refl).
      assert (HfcK : fc_env Gs) by (inversion Hw1; auto).
      pose proof (sc_env_frame _ _ _ Hsc1 Hg) as Hfrl; simpl in Hfrl.
      destruct c2, n; simpl in Hst |- *; [ | | inversion Hst; subst; repeat constructor | ].
      all: match type of Hst with context [teval_stack ?kk ?a ?b ?e ?tt ?c] =>
             destruct (teval_stack kk a b e tt c) as [r2 st2] eqn:E2 end.
      all: pose proof (IHk _ t2 _ lS (X1 ++ lS') _ _ r2 st2 E2 Heq Hfc Hsc1) as IH2.
      all: destruct (teval_stack_wf _ _ _ _ _ _ _ _ E2 Hfc Hsc1) as [[X2 HX2] [Hsc2 Hwf2]].
      all: remember (teval k (Def H1 (H2 ++ H20) (length H20)) t2 c1) as tv2 eqn:T2; clear T2.
      all: inversion IH2 as [|? o2 os2 Ho2]; subst; [inversion Hst; subst; constructor | ].
      all: inversion Ho2 as [|? vx vxs Hvx]; subst; [inversion Hst; subst; repeat constructor | ].
      all: rewrite Hg in Hst.
      all: assert (Hwx := Hwf2 _ eq_refl).
      all: destruct c1; simpl in Hst |- *.
      all: match type of Hst with context [teval_stack ?kk ?a ?b ?e ?tt ?c] =>
             destruct (teval_stack kk a b e tt c) as [r3 st3] eqn:E3 end.
      all: match type of E3 with teval_stack _ _ (?f :: ?s) ?e _ _ = _ =>
             assert (HfcX : fc_env e) by (repeat constructor; auto);
             assert (HscX : sc_env (f :: s)) by (constructor; auto; repeat constructor; auto) end.
      all: destruct (teval_stack_wf _ _ _ _ _ _ _ _ E3 HfcX HscX) as [_ [_ Hwf3]].
      all: pose proof (fun env HeqX => IHk _ _ env _ [] _ _ _ _ E3 HeqX HfcX HscX) as IH3.
      all: destruct r3 as [[v3|]|]; inversion Hst; subst.
      all: try (eapply res_transfer; [apply IH3 | intros ? Hx; inversion Hx; subst; solve [auto]]).
      all: try apply IH3.
      all: first [eapply (eqv_forall _ (vx :: G1) (vxs :: Gs) (_ :: K2) (_ :: gfr) K20)
                 | eapply (eqv_forall _ G1 Gs (vx :: _ :: K2) (vxs :: _ :: gfr) K20)].
      all: repeat apply Forall2_cons.
      all: try apply ev_cons1; try apply ev_cons2; try apply evs_cons2; auto.
      all: try (apply equiv_val_weaken; auto).
    + destruct n; simpl in Hst; inversion Hst; subst; simpl.
      * assert (Hlen : length (H2 ++ H20) = length H20 + length H2s)
          by (rewrite length_app, (Forall2_length F2); lia).
        rewrite <- Hlen. repeat constructor. econstructor. reflexivity.
        change (H2 ++ H20) with ([] ++ (H2 ++ H20)). constructor; auto.
        apply equiv_vals_weaken; auto.
      * repeat constructor. econstructor. apply index_last.
        apply equiv_env_weaken; auto.
Qed.

Theorem teval_equiv : forall k n t env v lS lS' fr env_stack v_stack st,
     teval k env t n = v ->
     teval_stack k (length (fr::lS)) (lS' ++ fr::lS) env_stack t n = (v_stack, st) ->

     equiv_env (fr::lS) env (env_stack,fr) ->
     fc_env env_stack -> sc_env (lS' ++ fr::lS) ->
     equiv_res st v v_stack.
Proof.
  intros. subst v. eapply teval_equiv_gen; eauto.
Qed.

