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


Section EquivInd.
Variable PV : stack vl_stack -> vl -> vl_stack -> Prop.
Variable PE : stack vl_stack -> venv -> venv_stack -> Prop.
Hypothesis Hconst : forall b st, PV st (vbool b) (vbool_stack b).
Hypothesis Habs : forall H1 H2 idx lS i t c1 c2 H fr,
   get_stack_frame lS i = Some (fr, idx) ->
   equiv_env lS (Def H1 H2 idx) (H, (fr, idx)) ->
   PE lS (Def H1 H2 idx) (H, (fr, idx)) ->
   PV lS (vabs (Def H1 H2 idx) c1 t c2) (vabs_stack H i c1 t c2).
Hypothesis Henv : forall lS H1 H1s H2 H2s H20,
   Forall2 (fun v vs => equiv_val lS v vs) H1 H1s ->
   Forall2 (PV lS) H1 H1s ->
   Forall2 (fun v vs => equiv_val lS v vs) H2 H2s ->
   Forall2 (PV lS) H2 H2s ->
   PE lS (Def H1 (H2++H20) (length H20)) (H1s, (H2s, length H20)).

Fixpoint equiv_val_rect' lS v vs (H : equiv_val lS v vs) {struct H} : PV lS v vs :=
  match H in equiv_val l v vs return PV l v vs with
  | equiv_const b st => Hconst b st
  | equiv_abs H1 H2 idx lS i t c1 c2 H fr Hg He =>
      Habs H1 H2 idx lS i t c1 c2 H fr Hg He (equiv_env_rect' lS _ _ He)
  end
with equiv_env_rect' lS e es (H : equiv_env lS e es) {struct H} : PE lS e es :=
  match H in equiv_env l e es return PE l e es with
  | eqv_forall lS H1 H1s H2 H2s H20 F1 F2 =>
      Henv lS H1 H1s H2 H2s H20 F1
        ((fix go a b (F : Forall2 (fun v vs => equiv_val lS v vs) a b) {struct F}
            : Forall2 (PV lS) a b :=
            match F in Forall2 _ a b return Forall2 (PV lS) a b with
            | Forall2_nil _ => Forall2_nil _
            | Forall2_cons x y Hxy Hr =>
                Forall2_cons x y (equiv_val_rect' lS x y Hxy) (go _ _ Hr)
            end) _ _ F1)
        F2
        ((fix go a b (F : Forall2 (fun v vs => equiv_val lS v vs) a b) {struct F}
            : Forall2 (PV lS) a b :=
            match F in Forall2 _ a b return Forall2 (PV lS) a b with
            | Forall2_nil _ => Forall2_nil _
            | Forall2_cons x y Hxy Hr =>
                Forall2_cons x y (equiv_val_rect' lS x y Hxy) (go _ _ Hr)
            end) _ _ F2)
  end.
End EquivInd.

Lemma Forall2_impl' : forall (A B : Type) (P Q : A -> B -> Prop) l l',
  (forall a b, P a b -> Q a b) -> Forall2 P l l' -> Forall2 Q l l'.
Proof. intros A B P Q l l' H F. induction F; constructor; auto. Qed.

Definition ext (a b : stack vl_stack) : Prop := exists l, b = l ++ a.

Lemma ext_refl : forall a, ext a a.
Proof. intro a. exists []. reflexivity. Qed.

Lemma ext_trans : forall a b c, ext a b -> ext b c -> ext a c.
Proof. intros a b c [l1 ->] [l2 ->]. exists (l2 ++ l1). rewrite app_assoc. reflexivity. Qed.

Lemma ext_cons : forall a b f, ext a b -> ext a (f :: b).
Proof. intros a b f [l ->]. exists (f :: l). reflexivity. Qed.

Lemma index_app_r : forall (X:Type) (l1 l2 : list X) i, i < length l2 ->
  index i (l1 ++ l2) = index i l2.
Proof.
  intros X l1 l2 i Hi. induction l1; simpl; auto.
  destruct (Nat.eqb_spec i (length (l1 ++ l2))); auto.
  rewrite length_app in e. lia.
Qed.

Lemma index_lt : forall (X:Type) (l : list X) i a, index i l = Some a -> i < length l.
Proof.
  intros X l i a. induction l; simpl; try discriminate.
  destruct (Nat.eqb_spec i (length l)); intros H; [lia|]. apply IHl in H. lia.
Qed.

Lemma index_ge : forall (X:Type) (l : list X) i, length l <= i -> index i l = None.
Proof.
  intros X l i. induction l; simpl; auto.
  intros H. destruct (Nat.eqb_spec i (length l)); [lia|]. apply IHl. lia.
Qed.

Lemma get_stack_frame_ext : forall a b p x, ext a b ->
  get_stack_frame a p = Some x -> get_stack_frame b p = Some x.
Proof.
  intros a b p x [l ->]. destruct p; simpl; auto.
  intros H. rewrite index_app_r; auto. eapply index_lt; eauto.
Qed.

Lemma equiv_weaken :
  (forall lS v vs, equiv_val lS v vs -> forall l, equiv_val (l ++ lS) v vs) /\
  (forall lS e es, equiv_env lS e es -> forall l, equiv_env (l ++ lS) e es).
Proof.
  split.
  - intros lS v vs H. revert lS v vs H.
    refine (equiv_val_rect' (fun lS v vs => forall l, equiv_val (l ++ lS) v vs)
                            (fun lS e es => forall l, equiv_env (l ++ lS) e es) _ _ _).
    + intros. constructor.
    + intros H1 H2 idx lS i t c1 c2 H fr Hg He IH l.
      econstructor; [|apply IH]. eapply get_stack_frame_ext; [exists l; reflexivity|exact Hg].
    + intros lS H1 H1s H2 H2s H20 F1 G1 F2 G2 l.
      constructor.
      * eapply Forall2_impl'; [|exact G1]. intros a b Hab. apply Hab.
      * eapply Forall2_impl'; [|exact G2]. intros a b Hab. apply Hab.
  - intros lS e es H. revert lS e es H.
    refine (equiv_env_rect' (fun lS v vs => forall l, equiv_val (l ++ lS) v vs)
                            (fun lS e es => forall l, equiv_env (l ++ lS) e es) _ _ _).
    + intros. constructor.
    + intros H1 H2 idx lS i t c1 c2 H fr Hg He IH l.
      econstructor; [|apply IH]. eapply get_stack_frame_ext; [exists l; reflexivity|exact Hg].
    + intros lS H1 H1s H2 H2s H20 F1 G1 F2 G2 l.
      constructor.
      * eapply Forall2_impl'; [|exact G1]. intros a b Hab. apply Hab.
      * eapply Forall2_impl'; [|exact G2]. intros a b Hab. apply Hab.
Qed.

Lemma equiv_val_ext : forall a b v vs, ext a b -> equiv_val a v vs -> equiv_val b v vs.
Proof. intros a b v vs [l ->] H. apply (proj1 equiv_weaken); auto. Qed.

Lemma equiv_env_ext : forall a b e es, ext a b -> equiv_env a e es -> equiv_env b e es.
Proof. intros a b v vs [l ->] H. apply (proj2 equiv_weaken); auto. Qed.

Lemma fc_env_Forall : forall h, fc_env h -> Forall (fun v => wf_val First v) h.
Proof. intros h H. induction H; constructor; auto. Qed.

Lemma wf_first_second : forall v, wf_val First v -> wf_val Second v.
Proof. intros v H. inversion H; constructor; auto. Qed.

Lemma equiv_strengthen :
  (forall lS v vs, equiv_val lS v vs -> wf_val First vs -> forall lS', equiv_val lS' v vs) /\
  (forall lS e es, equiv_env lS e es ->
     forall H idx, es = (H, ([], idx)) -> fc_env H -> forall lS', equiv_env lS' e es).
Proof.
  split.
  - intros lS v vs H. revert lS v vs H.
    refine (equiv_val_rect' (fun lS v vs => wf_val First vs -> forall lS', equiv_val lS' v vs)
       (fun lS e es => forall H idx, es = (H, ([], idx)) -> fc_env H -> forall lS', equiv_env lS' e es) _ _ _).
    + intros. constructor.
    + intros H1 H2 idx lS i t c1 c2 H fr Hg He IH Hwf lS'.
      inversion Hwf; subst. simpl in Hg. inversion Hg; subst.
      econstructor; [simpl; reflexivity|].
      eapply IH; eauto.
    + intros lS H1 H1s H2 H2s H20 F1 G1 F2 G2 H idx Heq Hfc lS'.
      inversion Heq; subst.
      inversion F2; subst.
      apply fc_env_Forall in Hfc.
      apply (eqv_forall lS' H1 _ [] [] H20).
      * clear - G1 Hfc. induction G1; inversion Hfc; subst; constructor; auto.
      * constructor.
  - intros lS e es H. revert lS e es H.
    refine (equiv_env_rect' (fun lS v vs => wf_val First vs -> forall lS', equiv_val lS' v vs)
       (fun lS e es => forall H idx, es = (H, ([], idx)) -> fc_env H -> forall lS', equiv_env lS' e es) _ _ _).
    + intros. constructor.
    + intros H1 H2 idx lS i t c1 c2 H fr Hg He IH Hwf lS'.
      inversion Hwf; subst. simpl in Hg. inversion Hg; subst.
      econstructor; [simpl; reflexivity|].
      eapply IH; eauto.
    + intros lS H1 H1s H2 H2s H20 F1 G1 F2 G2 H idx Heq Hfc lS'.
      inversion Heq; subst.
      inversion F2; subst.
      apply fc_env_Forall in Hfc.
      apply (eqv_forall lS' H1 _ [] [] H20).
      * clear - G1 Hfc. induction G1; inversion Hfc; subst; constructor; auto.
      * constructor.
Qed.

Lemma equiv_val_first : forall lS v vs lS', equiv_val lS v vs -> wf_val First vs -> equiv_val lS' v vs.
Proof. intros. eapply (proj1 equiv_strengthen); eauto. Qed.

Lemma stack_split_app : forall l1 l2 f, stack_split (l1 ++ f :: l2) (length (f :: l2)) = Some (l1, f :: l2).
Proof.
  intros l1 l2 f. induction l1; simpl.
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec (length (l1 ++ f :: l2)) (length l2)).
    + rewrite length_app in e; simpl in e; lia.
    + simpl in IHl1. rewrite IHl1. reflexivity.
Qed.

Lemma stack_split_ext : forall fr lS st_over, ext (fr :: lS) st_over ->
  exists l, stack_split st_over (length (fr :: lS)) = Some (l, fr :: lS).
Proof. intros fr lS st_over [l ->]. exists l. apply stack_split_app. Qed.

Lemma Forall2_index : forall (X Y : Type) (R : X -> Y -> Prop) l l', Forall2 R l l' -> forall i,
  (index i l = None /\ index i l' = None) \/
  (exists a b, index i l = Some a /\ index i l' = Some b /\ R a b).
Proof.
  intros X Y R l l' F i. induction F; simpl.
  - left; auto.
  - apply Forall2_length in F. rewrite F.
    destruct (Nat.eqb i (length l')).
    + right. exists x, y. auto.
    + exact IHF.
Qed.

Lemma index_app_l : forall (X:Type) (H2 H20 : list X) i, length H20 <= i ->
  index i (H2 ++ H20) = index (i - length H20) H2.
Proof.
  intros X H2 H20 i Hi. induction H2; simpl.
  - apply index_ge. lia.
  - rewrite length_app.
    destruct (Nat.eqb_spec i (length H2 + length H20));
    destruct (Nat.eqb_spec (i - length H20) (length H2)); try lia; auto.
Qed.

Lemma fc_env_index : forall h i a, fc_env h -> index i h = Some a -> wf_val First a.
Proof.
  intros h i a H. induction H; simpl; try discriminate.
  destruct (Nat.eqb i (length vheap)); intros E; [inversion E; subst; auto|auto].
Qed.

Lemma Forall_index : forall (X:Type) (P : X -> Prop) l i a, Forall P l -> index i l = Some a -> P a.
Proof.
  intros X P l i a H. induction H; simpl; try discriminate.
  destruct (Nat.eqb i (length l)); intros E; [inversion E; subst; auto|auto].
Qed.

Lemma sc_env_suffix : forall l s, sc_env (l ++ s) -> sc_env s.
Proof. intros l s. induction l; simpl; auto. intros H. inversion H; subst. auto. Qed.

Lemma sc_env_index : forall s i fr idx, sc_env s -> index i s = Some (fr, idx) -> Forall (fun v => wf_val Second v) fr.
Proof.
  intros s i fr idx H. induction H; simpl; try discriminate.
  destruct (Nat.eqb i (length vstack)); intros E; [inversion E; subst; auto|auto].
Qed.

Lemma sc_env_frame : forall s p fr idx, sc_env s -> get_stack_frame s p = Some (fr, idx) ->
  Forall (fun v => wf_val Second v) fr.
Proof.
  intros s p fr idx H. destruct p; simpl.
  - intros E. inversion E; subst. constructor.
  - apply sc_env_index; auto.
Qed.

Definition wfres (n : class) (r : option (option vl_stack)) : Prop :=
  match r with Some (Some v) => wf_val n v | _ => True end.

Definition MainP (k : nat) : Prop := forall env t n env_stack fr lS st_over v_stack st,
  ext (fr::lS) st_over ->
  teval_stack k (length (fr::lS)) st_over env_stack t n = (v_stack, st) ->
  equiv_env (fr::lS) env (env_stack, fr) -> fc_env env_stack -> sc_env st_over ->
  ext st_over st /\ sc_env st /\ equiv_res st (teval k env t n) v_stack /\ wfres n v_stack.

Lemma equiv_res_move : forall a b x y, equiv_res a x y ->
  (forall w, y = Some (Some w) -> wf_val First w) -> equiv_res b x y.
Proof.
  intros a b x y H Hw. inversion H; subst.
  - constructor.
  - inversion H0; subst.
    + repeat constructor.
    + constructor. constructor. eapply equiv_val_first; eauto.
Qed.

Lemma equiv_env_inv : forall lS H1 H2 idx H fr,
  equiv_env lS (Def H1 H2 idx) (H, (fr, idx)) ->
  exists H2a H20, H2 = H2a ++ H20 /\ idx = length H20 /\
    Forall2 (fun v vs => equiv_val lS v vs) H1 H /\
    Forall2 (fun v vs => equiv_val lS v vs) H2a fr.
Proof.
  intros lS H1 H2 idx H fr He. inversion He; subst.
  do 2 eexists. repeat split; eauto.
Qed.

Lemma call_env : forall m st' st'' H1 H2a H20 env2 frc clo clos vx vxs env' fr',
  ext st' st'' -> sc_env st'' ->
  Forall2 (fun v vs => equiv_val st' v vs) H1 env2 ->
  Forall2 (fun v vs => equiv_val st' v vs) H2a frc ->
  equiv_val st' clo clos ->
  equiv_val st'' vx vxs ->
  fc_env env2 -> Forall (fun v => wf_val Second v) frc -> wf_val Second clos -> wf_val m vxs ->
  expand_env_stack (expand_env_stack (env2, (frc, length H20)) clos Second) vxs m = (env', fr') ->
  fc_env env' /\ sc_env (fr'::st'') /\
  equiv_env (fr'::st'') (expand_env (expand_env (Def H1 (H2a++H20) (length H20)) clo Second) vx m) (env', fr').
Proof.
  intros m st' st'' H1 H2a H20 env2 frc clo clos vx vxs env' fr' Hext Hsc F1 F2 Hclo Hvx Hfc Hfrc Hwc Hwx Hexp.
  assert (Hext' : forall f, ext st' (f :: st'')) by (intros f; apply ext_cons; auto).
  assert (Hext'' : forall f, ext st'' (f :: st'')) by (intros f; exists [f]; reflexivity).
  assert (Vx : forall f, equiv_val (f :: st'') vx vxs) by (intros f; eapply equiv_val_ext; [apply Hext''|exact Hvx]).
  assert (Vc : forall f, equiv_val (f :: st'') clo clos) by (intros f; eapply equiv_val_ext; [apply Hext'|exact Hclo]).
  assert (G1 : forall f, Forall2 (fun v vs => equiv_val (f :: st'') v vs) H1 env2)
    by (intros f; eapply Forall2_impl'; [|exact F1]; intros a b Hab; eapply equiv_val_ext; [apply Hext'|exact Hab]).
  assert (G2 : forall f, Forall2 (fun v vs => equiv_val (f :: st'') v vs) H2a frc)
    by (intros f; eapply Forall2_impl'; [|exact F2]; intros a b Hab; eapply equiv_val_ext; [apply Hext'|exact Hab]).
  destruct m; simpl in Hexp; inversion Hexp; subst; clear Hexp.
  - repeat split.
    + constructor; auto.
    + repeat (constructor; auto).
    + apply (eqv_forall _ (vx :: H1) (vxs :: env2) (clo :: H2a) (clos :: frc) H20).
      * constructor; auto.
      * constructor; auto.
  - repeat split.
    + auto.
    + repeat (constructor; auto).
    + apply (eqv_forall _ H1 _ (vx :: clo :: H2a) (vxs :: clos :: frc) H20).
      * auto.
      * constructor; auto.
Qed.

Lemma equiv_env_inv2 : forall lS env H frl off,
  equiv_env lS env (H, (frl, off)) ->
  exists H1 H2a H20, env = Def H1 (H2a ++ H20) (length H20) /\ off = length H20 /\
    Forall2 (fun v vs => equiv_val lS v vs) H1 H /\
    Forall2 (fun v vs => equiv_val lS v vs) H2a frl.
Proof.
  intros lS env H frl off He. inversion He; subst.
  do 3 eexists. repeat split; eauto.
Qed.

Lemma equiv_val_abs_inv : forall st H1 H2 idx m ey retcl vs,
  equiv_val st (vabs (Def H1 H2 idx) m ey retcl) vs ->
  exists env2 i, vs = vabs_stack env2 i m ey retcl.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma tapp_tail : forall k', MainP k' ->
 forall n env ex env_stack fr lS st_over st' H1 H2 idx env2 i m ey retcl v_stack st,
 ext (fr::lS) st_over -> equiv_env (fr::lS) env (env_stack, fr) -> fc_env env_stack ->
 sc_env st_over -> ext st_over st' -> sc_env st' ->
 equiv_val st' (vabs (Def H1 H2 idx) m ey retcl) (vabs_stack env2 i m ey retcl) ->
 wf_val Second (vabs_stack env2 i m ey retcl) ->
 (retcl = Second -> n = Second) ->
 (match teval_stack k' (length (fr::lS)) st' env_stack ex m with
   | (None, _) => (None, st_over)
   | (Some None, _) => (Some None, st_over)
   | (Some (Some vx), st'') =>
       match get_stack_frame st' i with
       | None => (Some None, st_over)
       | Some fr0 =>
           let (env', fr') := expand_env_stack (expand_env_stack (env2, fr0) (vabs_stack env2 i m ey retcl) Second) vx m in
           let frames := fr' :: st'' in
           let (v, st''') := teval_stack k' (length frames) frames env' ey retcl in
           match (v, retcl) with
           | (Some (Some v), Second) => (Some (Some v), st''')
           | _ => (v, st_over)
           end
       end
   end = (v_stack, st)) ->
 ext st_over st /\ sc_env st /\
 equiv_res st (match teval k' env ex m with
               | None => None
               | Some None => Some None
               | Some (Some vx) => teval k' (expand_env (expand_env (Def H1 H2 idx) (vabs (Def H1 H2 idx) m ey retcl) Second) vx m) ey retcl
               end) v_stack /\ wfres n v_stack.
Proof.
  intros k' IH n env ex env_stack fr lS st_over st' H1 H2 idx env2 i m ey retcl v_stack st
    Hext He Hfc Hsc Hx1 Hsc1 Hclo Hwc Hrn Hst.
  assert (Hext1 : ext (fr::lS) st') by (eapply ext_trans; eauto).
  destruct (teval_stack k' (length (fr::lS)) st' env_stack ex m) as [r2 st''] eqn:E2.
  destruct (IH env ex m env_stack fr lS st' r2 st'' Hext1 E2 He Hfc Hsc1) as (Hx2 & Hsc2 & Hr2 & Hw2).
  destruct (teval k' env ex m) as [o|] eqn:E0; try rewrite E0 in Hr2.
  2: { inversion Hr2; subst. inversion Hst; subst.
       refine (conj (ext_refl _) (conj Hsc (conj _ _))); [constructor | exact I]. }
  inversion Hr2 as [|? ? ? Hopt]; subst.
  inversion Hopt as [|? ? ? Hvx]; subst.
  - inversion Hst; subst.
    refine (conj (ext_refl _) (conj Hsc (conj _ _))); [repeat constructor | exact I].
  - inversion Hclo as [| H1' H2' idx' lS' i' t' c1' c2' H' fr' Hg Hene]; subst.
    apply equiv_env_inv in Hene.
    destruct Hene as (H2a & H20 & -> & -> & F1 & F2).
    rewrite Hg in Hst.
    inversion Hwc as [ | | tm0 vheap cl0 i0 rc0 Hfe2 ]; subst.
    pose proof (sc_env_frame _ _ _ _ Hsc1 Hg) as Hfrc.
    destruct (expand_env_stack (expand_env_stack (env2, (fr', length H20)) (vabs_stack env2 i m ey retcl) Second) v_stack1 m) as [env' fr''] eqn:Eexp.
    try rewrite Eexp in Hst.
    destruct (call_env m st' st'' H1 H2a H20 env2 fr' _ _ v v_stack1 env' fr'' Hx2 Hsc2 F1 F2 Hclo Hvx Hfe2 Hfrc Hwc Hw2 Eexp) as (Hfc' & Hsc' & Hee').
    cbv beta iota zeta in Hst.
    destruct (teval_stack k' (length (fr''::st'')) (fr''::st'') env' ey retcl) as [rv st3] eqn:E3.
    try rewrite E3 in Hst.
    destruct (IH _ ey retcl env' fr'' st'' (fr''::st'') rv st3 (ext_refl _) E3 Hee' Hfc' Hsc') as (Hx3 & Hsc3 & Hr3 & Hw3).
    assert (Hall : ext st_over (fr''::st'')) by (eapply ext_trans; [exact Hx1|eapply ext_trans; [exact Hx2|apply ext_cons; apply ext_refl]]).
    destruct retcl.
    + destruct rv as [[w|]|]; simpl in Hst; inversion Hst; subst;
      (refine (conj (ext_refl _) (conj Hsc (conj _ _)));
       [ eapply equiv_res_move; [exact Hr3 | intros w' E; inversion E; subst; try exact Hw3]
       | first [exact I | destruct n; [exact Hw3 | exact (wf_first_second _ Hw3)]]]).
    + specialize (Hrn eq_refl). subst n.
      destruct rv as [[w|]|]; simpl in Hst; inversion Hst; subst.
      * refine (conj _ (conj Hsc3 (conj Hr3 Hw3))). eapply ext_trans; [exact Hall|exact Hx3].
      * refine (conj (ext_refl _) (conj Hsc (conj _ _)));
        [ eapply equiv_res_move; [exact Hr3 | intros w' E; inversion E] | exact I ].
      * refine (conj (ext_refl _) (conj Hsc (conj _ _)));
        [ eapply equiv_res_move; [exact Hr3 | intros w' E; inversion E] | exact I ].
Qed.

Lemma sc_env_head : forall fr lS st_over, ext (fr::lS) st_over -> sc_env st_over ->
  Forall (fun v => wf_val Second v) (fst fr).
Proof.
  intros fr lS st_over [l ->] H. apply sc_env_suffix in H. inversion H; subst. simpl. auto.
Qed.

Lemma lookup_first : forall lS H1 H1s x,
  Forall2 (fun v vs => equiv_val lS v vs) H1 H1s -> fc_env H1s ->
  equiv_res lS (Some (index x H1)) (Some (index x H1s)) /\
  wfres First (Some (index x H1s)) /\ wfres Second (Some (index x H1s)).
Proof.
  intros lS H1 H1s x F Hfc.
  destruct (Forall2_index _ _ _ _ _ F x) as [[E1 E2]|(a & b & E1 & E2 & Hab)];
    rewrite E1, E2.
  - repeat split; repeat constructor.
  - pose proof (fc_env_index _ _ _ Hfc E2) as Hw.
    repeat split; try (constructor; constructor; auto).
    + exact Hw.
    + exact (wf_first_second _ Hw).
Qed.

Lemma lookup_second : forall lS H2a H20 H2s x,
  Forall2 (fun v vs => equiv_val lS v vs) H2a H2s ->
  Forall (fun v => wf_val Second v) H2s ->
  equiv_res lS (Some (if length H20 <=? x then index x (H2a ++ H20) else None))
               (Some (if length H20 <=? x then index (x - length H20) H2s else None)) /\
  wfres Second (Some (if length H20 <=? x then index (x - length H20) H2s else None)).
Proof.
  intros lS H2a H20 H2s x F Hw.
  destruct (length H20 <=? x) eqn:Hle.
  - apply Nat.leb_le in Hle. rewrite index_app_l; auto.
    destruct (Forall2_index _ _ _ _ _ F (x - length H20)) as [[E1 E2]|(a & b & E1 & E2 & Hab)];
      rewrite E1, E2.
    + repeat split; repeat constructor.
    + split; [repeat constructor; auto|]. exact (Forall_index _ _ _ _ _ Hw E2).
  - split; repeat constructor.
Qed.

Lemma main_lemma : forall k, MainP k.
Proof.
  induction k; unfold MainP in *; intros env t n env_stack fr lS st_over v_stack st Hext Hst He Hfc Hsc.
  - cbn [teval_stack] in Hst. inversion Hst; subst. cbn [teval].
    refine (conj (ext_refl _) (conj Hsc (conj _ _))); [constructor | exact I].
  - destruct (stack_split_ext _ _ _ Hext) as [l0 Hsplit].
    cbn [teval_stack] in Hst. rewrite Hsplit in Hst. cbv iota beta in Hst.
    cbn [teval].
    destruct t as [| | [c x] | ef ex | m y retcl].
    + inversion Hst; subst.
      refine (conj (ext_refl _) (conj Hsc (conj _ _))); [repeat constructor | constructor].
    + inversion Hst; subst.
      refine (conj (ext_refl _) (conj Hsc (conj _ _))); [repeat constructor | constructor].
    + pose proof (sc_env_head _ _ _ Hext Hsc) as Hfr.
      destruct fr as [frl off]. simpl in Hfr.
      destruct (equiv_env_inv2 _ _ _ _ _ He) as (H1 & H2a & H20 & -> & -> & F1 & F2).
      assert (F1' : Forall2 (fun v vs => equiv_val st_over v vs) H1 env_stack)
        by (eapply Forall2_impl'; [|exact F1]; intros a b Hab; eapply equiv_val_ext; [exact Hext|exact Hab]).
      assert (F2' : Forall2 (fun v vs => equiv_val st_over v vs) H2a frl)
        by (eapply Forall2_impl'; [|exact F2]; intros a b Hab; eapply equiv_val_ext; [exact Hext|exact Hab]).
      destruct c; destruct n; cbn in Hst; inversion Hst; subst; 
        refine (conj (ext_refl _) (conj Hsc _)).
      * destruct (lookup_first _ _ _ x F1' Hfc) as (A & B & C). exact (conj A B).
      * destruct (lookup_first _ _ _ x F1' Hfc) as (A & B & C). exact (conj A C).
      * refine (conj _ I). cbn.
        destruct (length (H2a ++ H20) <=? x) eqn:Hle.
        -- apply Nat.leb_le in Hle. rewrite (index_ge _ _ _ Hle). repeat constructor.
        -- repeat constructor.
      * exact (lookup_second _ _ _ _ x F2' Hfr).
    + destruct (teval_stack k (length (fr::lS)) st_over env_stack ef Second) as [r1 st'] eqn:E1.
      try rewrite E1 in Hst.
      destruct (IHk env ef Second env_stack fr lS st_over r1 st' Hext E1 He Hfc Hsc) as (Hx1 & Hsc1 & Hr1 & Hw1).
      destruct (teval k env ef Second) as [o|] eqn:E0; try rewrite E0 in Hr1.
      2: { inversion Hr1; subst. cbv iota beta in Hst. inversion Hst; subst. cbn.
           refine (conj (ext_refl _) (conj Hsc (conj _ _))); [constructor | exact I]. }
      inversion Hr1 as [|? ? ? Hopt]; subst.
      destruct o as [vv|]; inversion Hopt as [| ? ? ? Hvv]; subst.
      * destruct vv as [b | [H1 H2 idx] m ey retcl].
        -- inversion Hvv; subst. cbv iota beta in Hst. inversion Hst; subst. cbn.
           refine (conj (ext_refl _) (conj Hsc (conj _ _))); [repeat constructor | exact I].
        -- destruct (equiv_val_abs_inv _ _ _ _ _ _ _ _ Hvv) as (env2 & i & ->).
           destruct retcl; destruct n.
           ++ refine (tapp_tail k IHk First env ex env_stack fr lS st_over st' H1 H2 idx env2 i m ey First _ _ Hext He Hfc Hsc Hx1 Hsc1 Hvv Hw1 _ Hst).
              intros HH; discriminate HH.
           ++ refine (tapp_tail k IHk Second env ex env_stack fr lS st_over st' H1 H2 idx env2 i m ey First _ _ Hext He Hfc Hsc Hx1 Hsc1 Hvv Hw1 _ Hst).
              intros HH; discriminate HH.
           ++ cbv iota beta in Hst. inversion Hst; subst. cbn.
              refine (conj (ext_refl _) (conj Hsc (conj _ _))); [repeat constructor | exact I].
           ++ refine (tapp_tail k IHk Second env ex env_stack fr lS st_over st' H1 H2 idx env2 i m ey Second _ _ Hext He Hfc Hsc Hx1 Hsc1 Hvv Hw1 _ Hst).
              intros _. reflexivity.
      * cbv iota beta in Hst. inversion Hst; subst. cbn.
        refine (conj (ext_refl _) (conj Hsc (conj _ _))); [repeat constructor | exact I].
    + pose proof (sc_env_head _ _ _ Hext Hsc) as Hfr.
      destruct fr as [frl off]. simpl in Hfr.
      destruct (equiv_env_inv2 _ _ _ _ _ He) as (H1 & H2a & H20 & -> & -> & F1 & F2).
      assert (F1' : Forall2 (fun v vs => equiv_val st_over v vs) H1 env_stack)
        by (eapply Forall2_impl'; [|exact F1]; intros a b Hab; eapply equiv_val_ext; [exact Hext|exact Hab]).
      assert (F2' : Forall2 (fun v vs => equiv_val st_over v vs) H2a frl)
        by (eapply Forall2_impl'; [|exact F2]; intros a b Hab; eapply equiv_val_ext; [exact Hext|exact Hab]).
      destruct n; cbn in Hst; injection Hst as Ev Es; subst v_stack st;
        refine (conj (ext_refl _) (conj Hsc _)).
      * refine (conj _ _).
        -- cbn. constructor. constructor.
           refine (equiv_abs _ _ _ _ _ _ _ _ _ [] _ _).
           ++ simpl. rewrite length_app, (Forall2_length F2), Nat.add_comm. reflexivity.
           ++ apply (eqv_forall st_over H1 env_stack [] [] (H2a ++ H20)); [exact F1' | constructor].
        -- cbn. apply wf_val_closureF. exact Hfc.
      * assert (Hg : get_stack_frame st_over (Si (length lS)) = Some (frl, length H20)).
        { destruct Hext as [l ->]. simpl. rewrite index_app_r by (simpl; lia).
          simpl. rewrite Nat.eqb_refl. reflexivity. }
        refine (conj _ _).
        -- cbn. constructor. constructor.
           refine (equiv_abs _ _ _ _ _ _ _ _ _ _ Hg _).
           apply (eqv_forall st_over H1 env_stack H2a frl H20); assumption.
        -- cbn. apply wf_val_closureS. exact Hfc.
Qed.

Theorem teval_equiv : forall k n t env v lS lS' fr env_stack v_stack st,
     teval k env t n = v ->
     teval_stack k (length (fr::lS)) (lS' ++ fr::lS) env_stack t n = (v_stack, st) ->

     equiv_env (fr::lS) env (env_stack,fr) ->
     fc_env env_stack -> sc_env (lS' ++ fr::lS) ->
     equiv_res st v v_stack.
Proof.
  intros k n t env v lS lS' fr env_stack v_stack st Hv Hst He Hfc Hsc. subst v.
  destruct (main_lemma k env t n env_stack fr lS (lS' ++ fr::lS) v_stack st
              (ex_intro _ lS' eq_refl) Hst He Hfc Hsc) as (_ & _ & H & _).
  exact H.
Qed.
