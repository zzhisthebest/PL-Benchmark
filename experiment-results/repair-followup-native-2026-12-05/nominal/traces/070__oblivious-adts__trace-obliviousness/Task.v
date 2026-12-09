From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.closure.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

From Stdlib Require Import Lists.List Strings.String Lia Bool.Bool.
Module TraceProof.
Local Open Scope nat_scope.

(* An untyped calculus used to interpret type conversion. *)
Inductive code_expr :=
| cvar : nat -> code_expr
| cfree : atom -> code_expr
| cglobal : atom -> code_expr
| ctag : nat -> code_expr
| clam : code_expr -> code_expr
| capp : code_expr -> code_expr -> code_expr
| cpair : code_expr -> code_expr -> code_expr
| cproj : bool -> code_expr -> code_expr
| cinj : bool -> code_expr -> code_expr
| ccase : code_expr -> code_expr -> code_expr -> code_expr
| cbit : bool -> code_expr
| cif : code_expr -> code_expr -> code_expr -> code_expr.

Local Definition up_ren (r : nat -> nat) (i : nat) :=
  match i with 0 => 0 | S i => S (r i) end.

Local Fixpoint rename (r : nat -> nat) (t : code_expr) : code_expr :=
  match t with
  | cvar i => cvar (r i)
  | clam t => clam (rename (up_ren r) t)
  | capp t u => capp (rename r t) (rename r u)
  | cpair t u => cpair (rename r t) (rename r u)
  | cproj b t => cproj b (rename r t)
  | cinj b t => cinj b (rename r t)
  | ccase s t u => ccase (rename r s) (rename r t) (rename r u)
  | cif s t u => cif (rename r s) (rename r t) (rename r u)
  | t => t
  end.

Local Definition up_sub (σ : nat -> code_expr) (i : nat) :=
  match i with 0 => cvar 0 | S i => rename S (σ i) end.

Local Fixpoint inst (σ : nat -> code_expr) (t : code_expr) : code_expr :=
  match t with
  | cvar i => σ i
  | clam t => clam (inst (up_sub σ) t)
  | capp t u => capp (inst σ t) (inst σ u)
  | cpair t u => cpair (inst σ t) (inst σ u)
  | cproj b t => cproj b (inst σ t)
  | cinj b t => cinj b (inst σ t)
  | ccase s t u => ccase (inst σ s) (inst σ t) (inst σ u)
  | cif s t u => cif (inst σ s) (inst σ t) (inst σ u)
  | t => t
  end.

Local Definition head_sub (t : code_expr) (i : nat) :=
  match i with 0 => t | S i => cvar i end.

Local Lemma rename_ext t r r' : (forall i, r i = r' i) -> rename r t = rename r' t.
Proof.
  induction t in r, r' |- *; intros Hr; cbn; try f_equal; eauto.
  apply IHt. now intros [|i]; cbn; f_equal.
Qed.

Local Lemma inst_ext t σ σ' : (forall i, σ i = σ' i) -> inst σ t = inst σ' t.
Proof.
  induction t in σ, σ' |- *; intros Hσ; cbn; try f_equal; eauto.
  apply IHt. now intros [|i]; cbn; f_equal.
Qed.

Local Lemma inst_id t : inst cvar t = t.
Proof.
  induction t; cbn; f_equal; auto.
  rewrite <- IHt at 2. apply inst_ext. now intros [|i].
Qed.

Local Lemma rename_rename t r s :
  rename r (rename s t) = rename (fun i => r (s i)) t.
Proof.
  induction t in r, s |- *; cbn; f_equal; auto.
  rewrite IHt. apply rename_ext. now intros [|i].
Qed.

Local Lemma inst_rename t σ r :
  inst σ (rename r t) = inst (fun i => σ (r i)) t.
Proof.
  induction t in σ, r |- *; cbn; f_equal; auto.
  rewrite IHt. apply inst_ext. now intros [|i].
Qed.

Local Lemma rename_inst t r σ :
  rename r (inst σ t) = inst (fun i => rename r (σ i)) t.
Proof.
  induction t in σ, r |- *; cbn; try f_equal; auto.
  rewrite IHt. apply inst_ext. intros [|i]; cbn; [reflexivity|].
  now repeat rewrite rename_rename.
Qed.

Local Lemma inst_inst t σ ρ :
  inst σ (inst ρ t) = inst (fun i => inst σ (ρ i)) t.
Proof.
  induction t in σ, ρ |- *; cbn; try f_equal; auto.
  rewrite IHt. apply inst_ext. intros [|i]; cbn; [reflexivity|].
  now rewrite inst_rename, rename_inst.
Qed.

Local Lemma rename_beta t v r :
  rename r (inst (head_sub v) t) =
  inst (head_sub (rename r v)) (rename (up_ren r) t).
Proof.
  rewrite rename_inst, inst_rename. apply inst_ext. now intros [|i].
Qed.

Local Lemma inst_beta t v σ :
  inst σ (inst (head_sub v) t) =
  inst (head_sub (inst σ v)) (inst (up_sub σ) t).
Proof.
  rewrite !inst_inst. apply inst_ext. intros [|i]; cbn; [reflexivity|].
  now rewrite inst_rename, inst_id.
Qed.

Local Fixpoint code_closed (k : nat) (t : code_expr) : Prop :=
  match t with
  | cvar i => i < k
  | clam t => code_closed (S k) t
  | capp t u | cpair t u => code_closed k t /\ code_closed k u
  | cproj _ t | cinj _ t => code_closed k t
  | ccase t u v | cif t u v => code_closed k t /\ code_closed k u /\ code_closed k v
  | _ => True
  end.

Local Lemma rename_closed k t r :
  code_closed k t -> (forall i, i < k -> r i = i) -> rename r t = t.
Proof.
  induction t in k, r |- *; intros Ht Hr; cbn in *; f_equal; intuition eauto.
  apply (IHt (S k)); auto. intros [|i] Hi; cbn; [reflexivity|]. f_equal. apply Hr. lia.
Qed.

Local Lemma inst_closed k t σ :
  code_closed k t -> (forall i, i < k -> σ i = cvar i) -> inst σ t = t.
Proof.
  induction t in k, σ |- *; intros Ht Hσ; cbn in *; try f_equal; intuition eauto.
  apply (IHt (S k)); auto. intros [|i] Hi; cbn; [reflexivity|]. rewrite Hσ by lia. reflexivity.
Qed.

Section CodeReduction.
Context (globals : atom -> option code_expr).
Context (globals_closed : forall x t, globals x = Some t -> code_closed 0 t).

Inductive code_par : code_expr -> code_expr -> Prop :=
| CPRefl t : code_par t t
| CPGlobal x t : globals x = Some t -> code_par (cglobal x) t
| CPLam t t' : code_par t t' -> code_par (clam t) (clam t')
| CPApp t t' u u' : code_par t t' -> code_par u u' -> code_par (capp t u) (capp t' u')
| CPBeta t t' u u' : code_par t t' -> code_par u u' -> code_par (capp (clam t) u) (inst (head_sub u') t')
| CPPair t t' u u' : code_par t t' -> code_par u u' -> code_par (cpair t u) (cpair t' u')
| CPProj b t t' : code_par t t' -> code_par (cproj b t) (cproj b t')
| CPProjPair b t t' u u' : code_par t t' -> code_par u u' -> code_par (cproj b (cpair t u)) (if b then t' else u')
| CPInj b t t' : code_par t t' -> code_par (cinj b t) (cinj b t')
| CPCase t t' u u' v v' : code_par t t' -> code_par u u' -> code_par v v' -> code_par (ccase t u v) (ccase t' u' v')
| CPCaseInj b t t' u u' v v' : code_par t t' -> code_par u u' -> code_par v v' ->
    code_par (ccase (cinj b t) u v) (capp (if b then u' else v') t')
| CPIf t t' u u' v v' : code_par t t' -> code_par u u' -> code_par v v' -> code_par (cif t u v) (cif t' u' v')
| CPIfBit b u u' v v' : code_par u u' -> code_par v v' -> code_par (cif (cbit b) u v) (if b then u' else v').

Local Hint Constructors code_par : code.

Local Lemma par_rename t t' r : code_par t t' -> code_par (rename r t) (rename r t').
Proof.
  intros H; induction H in r |- *; cbn; try solve [eauto with code].
  - rewrite (rename_closed 0 t r) by (eauto; lia). now constructor.
  - rewrite rename_beta. now constructor.
  - specialize (IHcode_par1 r). specialize (IHcode_par2 r).
    pose proof (CPProjPair b _ _ _ _ IHcode_par1 IHcode_par2) as Hstep.
    destruct b; exact Hstep.
  - specialize (IHcode_par1 r). specialize (IHcode_par2 r). specialize (IHcode_par3 r).
    pose proof (CPCaseInj b _ _ _ _ _ _ IHcode_par1 IHcode_par2 IHcode_par3) as Hstep.
    destruct b; exact Hstep.
  - specialize (IHcode_par1 r). specialize (IHcode_par2 r).
    pose proof (CPIfBit b _ _ _ _ IHcode_par1 IHcode_par2) as Hstep.
    destruct b; exact Hstep.
Qed.

Local Lemma par_inst_refl t σ ρ :
  (forall i, code_par (σ i) (ρ i)) -> code_par (inst σ t) (inst ρ t).
Proof.
  induction t in σ, ρ |- *; intros H; cbn; try solve [eauto with code].
  constructor. apply IHt. intros [|i]; cbn; eauto using par_rename with code.
Qed.

Local Lemma par_inst t t' σ ρ :
  code_par t t' -> (forall i, code_par (σ i) (ρ i)) -> code_par (inst σ t) (inst ρ t').
Proof.
  intros H; induction H in σ, ρ |- *; intros Hσ; cbn; try solve [eauto using par_inst_refl with code].
  - rewrite (inst_closed 0 t ρ) by (eauto; lia). now constructor.
  - constructor. apply IHcode_par. intros [|i]; cbn; eauto using par_rename with code.
  - rewrite inst_beta. constructor; auto. apply IHcode_par1.
    intros [|i]; cbn; eauto using par_rename with code.
  - specialize (IHcode_par1 σ ρ Hσ). specialize (IHcode_par2 σ ρ Hσ).
    pose proof (CPProjPair b _ _ _ _ IHcode_par1 IHcode_par2) as Hstep.
    destruct b; exact Hstep.
  - specialize (IHcode_par1 σ ρ Hσ). specialize (IHcode_par2 σ ρ Hσ). specialize (IHcode_par3 σ ρ Hσ).
    pose proof (CPCaseInj b _ _ _ _ _ _ IHcode_par1 IHcode_par2 IHcode_par3) as Hstep.
    destruct b; exact Hstep.
  - specialize (IHcode_par1 σ ρ Hσ). specialize (IHcode_par2 σ ρ Hσ).
    pose proof (CPIfBit b _ _ _ _ IHcode_par1 IHcode_par2) as Hstep.
    destruct b; exact Hstep.
Qed.

Fixpoint develop_code (t : code_expr) : code_expr :=
  match t with
  | cglobal x => from_option id t (globals x)
  | clam t => clam (develop_code t)
  | capp (clam t) u => inst (head_sub (develop_code u)) (develop_code t)
  | capp t u => capp (develop_code t) (develop_code u)
  | cpair t u => cpair (develop_code t) (develop_code u)
  | cproj b (cpair t u) => if b then develop_code t else develop_code u
  | cproj b t => cproj b (develop_code t)
  | cinj b t => cinj b (develop_code t)
  | ccase (cinj b t) u v => capp (if b then develop_code u else develop_code v) (develop_code t)
  | ccase t u v => ccase (develop_code t) (develop_code u) (develop_code v)
  | cif (cbit b) u v => if b then develop_code u else develop_code v
  | cif t u v => cif (develop_code t) (develop_code u) (develop_code v)
  | _ => t
  end.

Local Lemma par_lam_shape t z : code_par (clam t) z ->
  exists u, z = clam u /\ code_par t u.
Proof. inversion 1; subst; eauto with code. Qed.

Local Lemma par_lam_body t u : code_par (clam t) (clam u) -> code_par t u.
Proof. inversion 1; eauto with code. Qed.

Local Lemma par_pair_shape t u z : code_par (cpair t u) z ->
  exists t' u', z = cpair t' u' /\ code_par t t' /\ code_par u u'.
Proof. inversion 1; subst; eauto 7 with code. Qed.

Local Lemma par_pair_args t u t' u' : code_par (cpair t u) (cpair t' u') ->
  code_par t t' /\ code_par u u'.
Proof. inversion 1; eauto with code. Qed.

Local Lemma par_inj_shape b t z : code_par (cinj b t) z ->
  exists u, z = cinj b u /\ code_par t u.
Proof. inversion 1; subst; eauto with code. Qed.

Local Lemma par_inj_arg b t u : code_par (cinj b t) (cinj b u) -> code_par t u.
Proof. inversion 1; eauto with code. Qed.

Local Lemma par_bit_shape b z : code_par (cbit b) z -> z = cbit b.
Proof. inversion 1; reflexivity. Qed.

Local Lemma code_develop_refl t : code_par t (develop_code t).
Proof.
  induction t; cbn; try solve [eauto with code].
  - unfold from_option. destruct (globals a) eqn:He; eauto with code.
  - destruct t1; cbn in *; try solve [eauto with code].
    econstructor; eauto using par_lam_body.
  - destruct t; cbn in *; try solve [eauto with code].
    apply par_pair_args in IHt as []. now constructor.
  - destruct t1; cbn in *; try solve [eauto with code].
    apply CPCaseInj; eauto using par_inj_arg.
  - destruct t1; cbn in *; eauto with code.
Qed.

Local Lemma code_triangle t t' : code_par t t' -> code_par t' (develop_code t).
Proof.
  intros H; induction H; cbn in *;
    try solve [eauto using code_develop_refl with code].
  - rewrite H. constructor.
  - destruct t; cbn in *; try solve [eauto with code].
    destruct (par_lam_shape _ _ H) as [v [-> _]].
    econstructor; eauto using par_lam_body.
  - eapply par_inst; eauto. intros [|i]; cbn; eauto with code.
  - destruct t; cbn in *; try solve [eauto with code].
    destruct (par_pair_shape _ _ _ H) as [a [c [-> _]]].
    apply par_pair_args in IHcode_par as []. now constructor.
  - destruct b; eauto with code.
  - destruct t; cbn in *; try solve [eauto with code].
    destruct (par_inj_shape _ _ _ H) as [a [-> _]].
    apply CPCaseInj; eauto using par_inj_arg.
  - destruct b; eauto with code.
  - destruct t; cbn in *; try solve [eauto with code].
    apply par_bit_shape in H as ->. now constructor.
  - destruct b; eauto with code.
Qed.

End CodeReduction.
Local Hint Constructors code_par : code.

Section CodeConversion.
Context (globals : atom -> option code_expr).
Context (globals_closed : forall x t, globals x = Some t -> code_closed 0 t).
Local Notation reductions := (rtc (code_par globals)).

Local Definition code_conv (t u : code_expr) : Prop :=
  exists v, reductions t v /\ reductions u v.

Local Lemma par_strip x y z : code_par globals x y -> reductions x z ->
  exists w, reductions y w /\ code_par globals z w.
Proof.
  intros Hxy Hxz. revert y Hxy.
  induction Hxz; intros v Hv.
  - exists v; split; [constructor|assumption].
  - specialize (IHHxz _ (code_triangle _ globals_closed _ _ H)).
    destruct IHHxz as [w [Hw Hz]]. exists w; split; [|assumption].
    eapply rtc_l; [eapply code_triangle; eauto |exact Hw].
Qed.

Local Lemma code_church_rosser x y z : reductions x y -> reductions x z -> code_conv y z.
Proof.
  intros H. revert z. induction H as [x|x y z Hxy Hyz IH]; intros z0 Hrun.
  - exists z0; split; [assumption|constructor].
  - destruct (par_strip _ _ _ Hxy Hrun) as [w [Hw Hw']].
    destruct (IH _ Hw) as [v [Hv Hv']].
    exists v; split; [assumption|eapply rtc_l; eassumption].
Qed.

Local Lemma code_conv_refl t : code_conv t t.
Proof. exists t; split; constructor. Qed.

Local Lemma code_conv_sym t u : code_conv t u -> code_conv u t.
Proof. intros [v [H1 H2]]. exists v; auto. Qed.

Local Lemma code_conv_trans t u v : code_conv t u -> code_conv u v -> code_conv t v.
Proof.
  intros [p [Htp Hup]] [q [Huq Hvq]]. destruct (code_church_rosser _ _ _ Hup Huq) as [r [Hpr Hqr]].
  exists r; split; eapply rtc_trans; eassumption.
Qed.

Local Lemma code_conv_par t u : code_par globals t u -> code_conv t u.
Proof. intro H; exists u; split; [eapply rtc_l; [exact H|]|]; constructor. Qed.

Local Lemma code_rtc_map (f : code_expr -> code_expr) :
  (forall p q, code_par globals p q -> code_par globals (f p) (f q)) ->
  forall t u, reductions t u -> reductions (f t) (f u).
Proof. intros H t u Hrun. induction Hrun; econstructor; eauto. Qed.

Local Lemma code_conv_map (f : code_expr -> code_expr) :
  (forall p q, code_par globals p q -> code_par globals (f p) (f q)) ->
  forall t u, code_conv t u -> code_conv (f t) (f u).
Proof. intros H t u [v [H1 H2]]. exists (f v); split; now apply code_rtc_map. Qed.

Local Hint Resolve code_conv_refl code_conv_par : code.

Local Lemma code_conv_clam t u : code_conv t u -> code_conv (clam t) (clam u).
Proof. apply code_conv_map; intros; now constructor. Qed.

Local Lemma code_conv_binary (f : code_expr -> code_expr -> code_expr)
  (H : forall a a' b b', code_par globals a a' -> code_par globals b b' -> code_par globals (f a b) (f a' b')) :
  forall a a' b b', code_conv a a' -> code_conv b b' -> code_conv (f a b) (f a' b').
Proof.
  intros; eapply code_conv_trans with (u := f a' b).
  - eapply code_conv_map with (f := fun t => f t b); [intros; apply H; eauto with code | assumption].
  - eapply code_conv_map with (f := f a'); [intros; apply H; eauto with code | assumption].
Qed.

Local Lemma code_conv_ternary (f : code_expr -> code_expr -> code_expr -> code_expr)
  (H : forall a a' b b' c c', code_par globals a a' -> code_par globals b b' -> code_par globals c c' -> code_par globals (f a b c) (f a' b' c')) :
  forall a a' b b' c c', code_conv a a' -> code_conv b b' -> code_conv c c' ->
    code_conv (f a b c) (f a' b' c').
Proof.
  intros. eapply code_conv_trans with (u := f a' b c).
  - eapply code_conv_map with (f := fun t => f t b c); [intros; apply H; eauto with code | assumption].
  - eapply code_conv_binary with (f := f a'); [intros; apply H; eauto with code | assumption | assumption].
Qed.

Local Lemma code_conv_inst t u σ ρ :
  code_conv t u -> (forall i, code_conv (σ i) (ρ i)) -> code_conv (inst σ t) (inst ρ u).
Proof.
  intros Htu Hσ.
  eapply code_conv_trans with (u := inst σ u).
  - eapply code_conv_map with (f := inst σ); eauto using par_inst with code.
  - (* Simultaneous substitution can be restricted to variables in the term. *)
    clear Htu t. induction u in σ, ρ, Hσ |- *; cbn;
      eauto 8 using code_conv_clam, code_conv_map, code_conv_binary, code_conv_ternary with code.
    apply code_conv_clam, IHu. intros [|i]; cbn; [apply code_conv_refl|].
    eapply code_conv_map with (f := rename S); eauto using par_rename.
Qed.
End CodeConversion.

Local Definition bind_code (env : atom -> code_expr) (x z : atom) :=
  if String.eqb z x then cvar 0 else rename S (env z).

Local Definition ty_unit := ctag 0.
Local Definition ty_bool (b : bool) := ctag (if b then 1 else 2).
Local Definition ty_prod (p q : code_expr) := capp (capp (ctag 3) p) q.
Local Definition ty_sum (b : bool) (p q : code_expr) := capp (capp (ctag (if b then 4 else 5)) p) q.
Local Definition ty_pi (b : bool) (p q : code_expr) := capp (capp (ctag (if b then 6 else 7)) p) (clam q).

Fixpoint encode (env : atom -> code_expr) (t : expr) : code_expr :=
  match t with
  | EFVar x => env x
  | EGVar x => cglobal x
  | EUnitT => ty_unit
  | EBool b => ty_bool b
  | EProd p q => ty_prod (encode env p) (encode env q)
  | ESum b p q => ty_sum b (encode env p) (encode env q)
  | EPi x b p q => ty_pi b (encode env p) (encode (bind_code env x) q)
  | EUnitV => ctag 8
  | ELit b => cbit b
  | EAbs x _ _ e => clam (encode (bind_code env x) e)
  | EApp e f => capp (encode env e) (encode env f)
  | ELet x e f => capp (clam (encode (bind_code env x) f)) (encode env e)
  | EIte _ e f g => cif (encode env e) (encode env f) (encode env g)
  | EPair e f => cpair (encode env e) (encode env f)
  | EProj b e => cproj b (encode env e)
  | EInj _ b _ e => cinj b (encode env e)
  | ECase x y _ e f g => ccase (encode env e) (clam (encode (bind_code env x) f)) (clam (encode (bind_code env y) g))
  | EFold _ e | EUnfold _ e | ESec e | ETape e => encode env e
  | EMux e f g => cif (encode env e) (encode env f) (encode env g)
  | EBoxedLit b => cbit b
  | EBoxedInj b _ e => cinj b (encode cfree e)
  end.

Local Lemma encode_mono t env env' m :
  max_name t <= m ->
  (forall x, String.length x <= m -> env x = env' x) -> encode env t = encode env' t.
Proof.
  revert env env'. induction t; intros env env' Ht H; cbn in *;
    unfold ty_pi, ty_prod, ty_sum; try reflexivity.
  all: repeat rewrite Nat.max_lub_iff in Ht.
  all: try solve [apply H; lia].
  all: assert (forall x z, String.length z <= m -> bind_code env x z = bind_code env' x z) as Hbind
    by (intros; unfold bind_code; destruct (String.eqb _ _); try reflexivity; f_equal; auto).
  all: try rewrite (IHt env env') by (first [tauto | assumption]).
  all: try rewrite (IHt1 env env') by (first [tauto | assumption]).
  all: try rewrite (IHt2 env env') by (first [tauto | assumption]).
  all: try rewrite (IHt3 env env') by (first [tauto | assumption]).
  all: try rewrite (IHt2 (bind_code env x) (bind_code env' x)) by (first [tauto | apply Hbind]).
  all: try rewrite (IHt3 (bind_code env y) (bind_code env' y)) by (first [tauto | apply Hbind]).
  all: reflexivity.
Qed.

Local Lemma rename_closing t k r : code_closed k t ->
  (forall i, i < k -> r i < S k) -> code_closed (S k) (rename r t).
Proof.
  induction t in k, r |- *; cbn; intros H1 H2; intuition eauto.
  apply IHt; [assumption|]. intros [|i] Hi; cbn; [lia|]. specialize (H2 i ltac:(lia)); lia.
Qed.

Local Lemma bind_closing env x k :
  (forall z, code_closed k (env z)) -> forall z, code_closed (S k) (bind_code env x z).
Proof.
  intros H z. unfold bind_code. destruct (String.eqb z x); cbn; [lia|].
  eapply rename_closing; [apply H|lia].
Qed.

Local Lemma encode_closing t env k :
  (forall x, code_closed k (env x)) -> code_closed k (encode env t).
Proof.
  induction t in env, k |- *; cbn [encode ty_unit ty_bool ty_pi ty_prod ty_sum code_closed];
    intros H; try solve [intuition eauto using bind_closing].
  apply IHt2. intros; constructor.
Qed.

Local Lemma bind_rename env x r z :
  rename (up_ren r) (bind_code env x z) = bind_code (fun z => rename r (env z)) x z.
Proof. unfold bind_code. destruct (String.eqb z x); cbn; now rewrite ?rename_rename. Qed.

Local Lemma bind_inst env x σ z :
  inst (up_sub σ) (bind_code env x z) = bind_code (fun z => inst σ (env z)) x z.
Proof. unfold bind_code. destruct (String.eqb z x); cbn; now rewrite ?inst_rename, ?rename_inst. Qed.

Local Lemma encode_rename t env r :
  rename r (encode env t) = encode (fun z => rename r (env z)) t.
Proof.
  induction t in env, r |- *; cbn [encode rename ty_unit ty_bool ty_pi ty_prod ty_sum];
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try rewrite (encode_mono t2 _ (bind_code (fun z => rename r (env z)) x) (max_name t2))
    by (apply Nat.le_refl || (intros; apply bind_rename)).
  all: try rewrite (encode_mono t3 _ (bind_code (fun z => rename r (env z)) y) (max_name t3))
    by (apply Nat.le_refl || (intros; apply bind_rename)).
  all: reflexivity.
Qed.

Local Lemma encode_inst t env σ :
  inst σ (encode env t) = encode (fun z => inst σ (env z)) t.
Proof.
  induction t in env, σ |- *; cbn [encode inst ty_unit ty_bool ty_pi ty_prod ty_sum];
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try rewrite (encode_mono t2 _ (bind_code (fun z => inst σ (env z)) x) (max_name t2))
    by (apply Nat.le_refl || (intros; apply bind_inst)).
  all: try rewrite (encode_mono t3 _ (bind_code (fun z => inst σ (env z)) y) (max_name t3))
    by (apply Nat.le_refl || (intros; apply bind_inst)).
  all: reflexivity.
Qed.

Local Lemma fresh_length n : String.length (fresh n) = n.
Proof. induction n; simpl; congruence. Qed.

Local Lemma swap_inj a b : Inj eq eq (swap a b).
Proof.
  intros x y. unfold swap.
  destruct (String.eqb x a) eqn:Exa, (String.eqb y a) eqn:Eya;
    try destruct (String.eqb x b) eqn:Exb;
    try destruct (String.eqb y b) eqn:Eyb;
    repeat match goal with
    | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H
    | H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H
    end; congruence.
Qed.

Local Lemma swap_bound p x n m :
  (forall z, String.length z <= m -> String.length (p z) < n) ->
  forall z, String.length z <= m ->
   String.length (swap (p x) (fresh n) (p z)) < S n.
Proof.
  intros H z Hz. specialize (H _ Hz). unfold swap.
  assert (p z <> fresh n) as Hz' by (intros E; rewrite E, fresh_length in H; lia).
  rewrite (proj2 (String.eqb_neq _ _) Hz').
  destruct (String.eqb (p z) (p x)); rewrite ?fresh_length; lia.
Qed.

Local Definition subst_code_env (env : atom -> code_expr) x (v : expr) (p : atom -> atom) (z : atom) :=
  if String.eqb (p z) x then encode env v else env (p z).

Local Lemma shift_fresh v env n :
  max_name v < n -> encode (bind_code env (fresh n)) v = rename S (encode env v).
Proof.
  intros H. rewrite encode_rename. eapply encode_mono; [apply Nat.le_refl|].
  intros z Hz. unfold bind_code.
  assert (z <> fresh n) by (intro E; rewrite E, fresh_length in Hz; lia).
  now rewrite (proj2 (String.eqb_neq _ _) H0).
Qed.

Local Lemma subst_code_binder env x v p m n y z :
  Inj eq eq p -> (forall z, String.length z <= m -> String.length (p z) < n) ->
  max_name v < n -> String.length x < n -> String.length z <= m ->
  subst_code_env (bind_code env (fresh n)) x v (fun z : atom => swap (p y) (fresh n) (p z)) z =
  bind_code (subst_code_env env x v p) y z.
Proof.
  intros Hi Hb Hv Hx Hz.
  assert (p z <> fresh n) by (specialize (Hb z Hz); intro E; rewrite E, fresh_length in Hb; lia).
  assert (fresh n <> x) by (intro E; rewrite <- E, fresh_length in Hx; lia).
  unfold subst_code_env, bind_code, swap.
  destruct (String.eqb z y) eqn:E.
  - apply String.eqb_eq in E as ->. rewrite String.eqb_refl, (proj2 (String.eqb_neq _ _) H0).
    now repeat rewrite String.eqb_refl.
  - apply String.eqb_neq in E.
    assert (p z <> p y) by (intro E'; apply E; now apply Hi).
    rewrite (proj2 (String.eqb_neq _ _) H1), (proj2 (String.eqb_neq _ _) H).
    destruct (String.eqb (p z) x); [apply shift_fresh; exact Hv|].
    now rewrite (proj2 (String.eqb_neq _ _) H).
Qed.

Local Lemma encode_descend t env x v p n m :
  max_name t <= m ->
  Inj eq eq p -> (forall z, String.length z <= m -> String.length (p z) < n) ->
  max_name v < n -> String.length x < n ->
  encode env (descend x v p n t) = encode (subst_code_env env x v p) t.
Proof.
  induction t in env, p, n |- *; cbn [encode descend ty_pi ty_prod ty_sum]; intros Ht Hi Hp Hv Hx.
  all: cbn [max_name] in Ht.
  all: try solve [unfold subst_code_env; now destruct (String.eqb (p x0) x)].
  all: try reflexivity.
  all: repeat rewrite Nat.max_lub_iff in Ht.
  all: try rewrite (IHt env p n) by (tauto || assumption).
  all: try rewrite (IHt1 env p n) by (tauto || assumption).
  all: try rewrite (IHt2 env p n) by (tauto || assumption).
  all: try rewrite (IHt3 env p n) by (tauto || assumption).
  all: try reflexivity.
  all: try rewrite (IHt2 (bind_code env (fresh n)) (fun z : atom => swap (p x0) (fresh n) (p z)) (S n))
    by (try assumption; try lia; try tauto; try (apply swap_bound; assumption); intros ? ? E; apply swap_inj in E; now apply Hi).
  all: try rewrite (IHt3 (bind_code env (fresh n)) (fun z : atom => swap (p y) (fresh n) (p z)) (S n))
    by (try assumption; try lia; try tauto; try (apply swap_bound; assumption); intros ? ? E; apply swap_inj in E; now apply Hi).
  all: assert (forall y z, String.length z <= m ->
      subst_code_env (bind_code env (fresh n)) x v (fun z : atom => swap (p y) (fresh n) (p z)) z =
      bind_code (subst_code_env env x v p) y z) as Hbind by (intros; eapply subst_code_binder; eassumption).
  all: try rewrite (encode_mono t2 _ (bind_code (subst_code_env env x v p) x0) m) by (tauto || apply Hbind).
  all: try rewrite (encode_mono t3 _ (bind_code (subst_code_env env x v p) y) m) by (tauto || apply Hbind).
  all: reflexivity.
Qed.

Local Definition update_code (env : atom -> code_expr) (x : atom) (v : code_expr) (z : atom) := if String.eqb z x then v else env z.
Local Lemma encode_subst t env x v :
  encode env (subst x v t) = encode (update_code env x (encode env v)) t.
Proof.
  unfold subst, update_code. eapply encode_descend with (m := max_name t);
    try (intros ? ? E; exact E); cbv beta; intros; lia.
Qed.

Local Lemma beta_encode t v x env :
  inst (head_sub (encode env v)) (encode (bind_code env x) t) = encode env (subst x v t).
Proof.
  rewrite encode_inst, encode_subst. eapply encode_mono; [apply Nat.le_refl |].
  intros z _. unfold bind_code, update_code.
  destruct (String.eqb z x); cbn; [reflexivity|].
  now rewrite inst_rename, inst_id.
Qed.

Local Definition open_code env y := update_code (fun z => rename S (env z)) y (cvar 0).

Local Lemma encode_open env x y t : String.length y > max_name t ->
  encode (open_code env y) (subst x (EFVar y) t) = encode (bind_code env x) t.
Proof.
  intros Hy. rewrite encode_subst. cbn [encode]. unfold open_code.
  eapply encode_mono; [apply Nat.le_refl |].
  intros z Hz. unfold update_code, bind_code.
  assert (z <> y) by (intro E; rewrite E in Hz; lia).
  destruct (String.eqb z x); rewrite ?String.eqb_refl, ?(proj2 (String.eqb_neq _ _) H); reflexivity.
Qed.

Local Lemma fresh_outside (L : aset) m :
  exists x : atom, x ∉ L /\ m < String.length x.
Proof.
  assert (forall l : list atom, exists k, forall x, x ∈ l -> String.length x <= k) as H.
  { induction l as [|a l [k H]]; [exists 0; intros x Hin; inversion Hin|].
    exists (Nat.max (String.length a) k). intros x Hin. apply elem_of_cons in Hin as [<- | Hin]; [lia|specialize (H x Hin); lia]. }
  destruct (H (elements L)) as [k Hk]. exists (fresh (S (Nat.max m k))).
  rewrite fresh_length. split; [|lia].
  intros Hin. apply elem_of_elements in Hin.
  apply Hk in Hin. rewrite fresh_length in Hin. lia.
Qed.

Local Lemma bound_codes pa pb env env' x y n m1 m2 :
  Inj eq eq pa -> Inj eq eq pb ->
  (forall z, String.length z <= m1 -> String.length (pa z) < n) ->
  (forall z, String.length z <= m2 -> String.length (pb z) < n) ->
  (forall z w, String.length z <= m1 -> String.length w <= m2 -> pa z = pb w -> env z = env' w) ->
  forall z w, String.length z <= m1 -> String.length w <= m2 ->
  swap (pa x) (fresh n) (pa z) = swap (pb y) (fresh n) (pb w) ->
  bind_code env x z = bind_code env' y w.
Proof.
  intros Ia Ib Ba Bb H z w Hz Hw. unfold swap, bind_code.
  assert (pa z <> fresh n) as H1 by (specialize (Ba _ Hz); intro E; rewrite E, fresh_length in Ba; lia).
  assert (pb w <> fresh n) as H2 by (specialize (Bb _ Hw); intro E; rewrite E, fresh_length in Bb; lia).
  rewrite (proj2 (String.eqb_neq _ _) H1), (proj2 (String.eqb_neq _ _) H2).
  destruct (String.eqb (pa z) (pa x)) eqn:Ex, (String.eqb (pb w) (pb y)) eqn:Ey;
    repeat match goal with
    | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H
    | H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H
    end;
    try apply Ia in Ex; try apply Ib in Ey; intro E; try congruence.
  - subst. now repeat rewrite String.eqb_refl.
  - assert (z <> x) as X by congruence. assert (w <> y) as Y by congruence.
    rewrite (proj2 (String.eqb_neq _ _) X), (proj2 (String.eqb_neq _ _) Y).
    f_equal; auto.
Qed.

Local Lemma alpha_encode_core a b pa pb env env' m1 m2 n :
  max_name a <= m1 -> max_name b <= m2 -> m1 < n -> m2 < n ->
  Inj eq eq pa -> Inj eq eq pb ->
  (forall z, String.length z <= m1 -> String.length (pa z) < n) ->
  (forall z, String.length z <= m2 -> String.length (pb z) < n) ->
  (forall z w, String.length z <= m1 -> String.length w <= m2 -> pa z = pb w -> env z = env' w) ->
  compare_raw false pa pb n a b = true -> encode env a = encode env' b.
Proof.
  revert b pa pb env env' m1 m2 n.
  induction a; intros rhs; destruct rhs; intros pa pb env env' m1 m2 n A B N1 N2 IP IQ BP BQ Henv Hcmp;
    cbn in *; try discriminate; try reflexivity.
  all: repeat rewrite Nat.max_lub_iff in A, B.
  all: repeat rewrite andb_true_iff in Hcmp.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat match goal with
  | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
  end.
  all: try solve [eapply Henv; eauto; lia].
  all: try (subst; reflexivity).
  all: try solve [eapply IHa; eauto; lia].
  all: try assert (forall x y, forall z w, String.length z <= m1 -> String.length w <= m2 ->
      swap (pa x) (fresh n) (pa z) = swap (pb y) (fresh n) (pb w) ->
      bind_code env x z = bind_code env' y w) as HB by (intros b1 b2; eapply (bound_codes pa pb env env' b1 b2 n m1 m2); assumption).
  all: try assert (forall x, Inj eq eq (fun z : atom => swap (pa x) (fresh n) (pa z))) as Ha
    by (intros ? ? ? E; apply IP; eapply swap_inj; exact E).
  all: try assert (forall y, Inj eq eq (fun z : atom => swap (pb y) (fresh n) (pb z))) as Hb
    by (intros ? ? ? E; apply IQ; eapply swap_inj; exact E).
  all: try assert (forall x z, String.length z <= m1 -> String.length (swap (pa x) (fresh n) (pa z)) < S n) as Hpa by (intros z0; now apply swap_bound).
  all: try assert (forall y z, String.length z <= m2 -> String.length (swap (pb y) (fresh n) (pb z)) < S n) as Hpb by (intros z0; now apply swap_bound).
  all: try rewrite (IHa rhs pa pb env env' m1 m2 n) by (eauto; lia).
  all: try rewrite (IHa1 rhs1 pa pb env env' m1 m2 n) by (eauto; lia).
  all: try rewrite (IHa2 rhs2 pa pb env env' m1 m2 n) by (eauto; lia).
  all: try rewrite (IHa3 rhs3 pa pb env env' m1 m2 n) by (eauto; lia).
  all: try pose proof (IHa2 rhs2 (fun z : atom => swap (pa x) (fresh n) (pa z)) (fun z : atom => swap (pb x0) (fresh n) (pb z)) (bind_code env x) (bind_code env' x0) m1 m2 (S n)
      ltac:(tauto) ltac:(tauto) ltac:(lia) ltac:(lia) (Ha x) (Hb x0) (Hpa x) (Hpb x0) (HB x x0) ltac:(assumption)) as Hleft.
  all: try pose proof (IHa3 rhs3 (fun z : atom => swap (pa y) (fresh n) (pa z)) (fun z : atom => swap (pb y0) (fresh n) (pb z)) (bind_code env y) (bind_code env' y0) m1 m2 (S n)
      ltac:(tauto) ltac:(tauto) ltac:(lia) ltac:(lia) (Ha y) (Hb y0) (Hpa y) (Hpb y0) (HB y y0) ltac:(assumption)) as Hright.
  all: try rewrite Hleft; try rewrite Hright.
  all: subst; try reflexivity.
  match goal with |- cinj ?bb _ = cinj ?bb _ => apply (f_equal (cinj bb)) end.
  eapply (IHa2 rhs2 (fun z : atom => z) (fun z : atom => z) cfree cfree m1 m2 n);
    try assumption; try (unfold Inj; intros ? ? E; exact E); cbv beta; intros; try assumption; try congruence; lia.
Qed.

Local Lemma alpha_encode a b env : alpha a b -> encode env a = encode env b.
Proof.
  unfold alpha. eapply alpha_encode_core with (m1 := max_name a) (m2 := max_name b);
    try (unfold Inj; intros ? ? E; exact E); cbv beta; intros; try (lia || congruence).
Qed.

Local Definition code_support (Γ : tctx) (t : expr) :=
  forall env env',
    (forall x, is_Some (Γ !! x) -> env x = env' x) -> encode env t = encode env' t.

Local Lemma support_open Γ (L : aset) x τ t :
  (forall y, y ∉ L -> code_support (<[y:=τ]>Γ) (subst x (EFVar y) t)) ->
  forall env env', (forall z, is_Some (Γ !! z) -> env z = env' z) ->
    encode (bind_code env x) t = encode (bind_code env' x) t.
Proof.
  intros H env env' He.
  destruct (fresh_outside L (max_name t)) as [y [HyL Hy]].
  rewrite <- (encode_open _ _ y t Hy), <- (encode_open env' _ y t Hy).
  apply (H y HyL). intros z Hz. unfold open_code, update_code.
  destruct (String.eqb z y) eqn:E; [reflexivity|]. f_equal; apply He.
  apply String.eqb_neq in E. now rewrite lookup_insert_ne in Hz by congruence.
Qed.

Scheme typing_support_ind := Induction for typing Sort Prop
  with kinding_support_ind := Induction for kinding Sort Prop.
Combined Scheme source_support_ind from typing_support_ind, kinding_support_ind.

Local Lemma source_support Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> code_support Γ e) /\
  (forall Γ τ k, kinding Σ Γ τ k -> code_support Γ τ).
Proof.
  apply source_support_ind; intros; unfold code_support in *; intros env env' Heq; cbn;
    try solve [reflexivity | eauto].
  all: repeat match goal with
  | H : forall (r r' : atom -> code_expr), _ -> encode r ?t = encode r' ?t |- _ =>
    progress rewrite (H env env' Heq)
  | H : forall x : atom, x ∉ ?L -> forall (r r' : atom -> code_expr),
      (forall k, is_Some (<[x:=?T]> ?G !! k) -> r k = r' k) ->
      encode r (subst ?z (EFVar x) ?t) = encode r' (subst ?z (EFVar x) ?t) |- _ =>
    progress rewrite (support_open G L z T t H env env' Heq)
  end.
  all: reflexivity.
Qed.

Local Definition coded_globals (Σ : gctx) (x : atom) : option code_expr :=
  match Σ !! x with
  | Some (DFun _ e) => Some (encode cfree e)
  | Some (DOADT z _ e) => Some (clam (encode (bind_code cfree z) e))
  | _ => None
  end.

Local Lemma globals_closing Σ x t : coded_globals Σ x = Some t -> code_closed 0 t.
Proof.
  unfold coded_globals. destruct (Σ !! x) as [[τ|T e|z τ e]|]; intro H; inversion H; subst; cbn;
    apply encode_closing; intros; try constructor; apply bind_closing; intros; constructor.
Qed.

Local Lemma function_code_invariant Σ x T e env : gctx_typing Σ ->
  Σ !! x = Some (DFun T e) -> encode env e = encode cfree e.
Proof.
  intros Hg Hx. specialize (Hg _ _ Hx). inversion Hg; subst.
  eapply (proj1 (source_support Σ)); [eassumption |].
  intros z H. rewrite lookup_empty in H. destruct H; discriminate.
Qed.

Local Lemma oadt_code_invariant Σ x z τ e env : gctx_typing Σ ->
  Σ !! x = Some (DOADT z τ e) ->
  encode (bind_code env z) e = encode (bind_code cfree z) e.
Proof.
  intros Hg Hx. specialize (Hg _ _ Hx). inversion Hg; subst.
  eapply (support_open ∅); [|].
  - intros y Hy. eapply (proj2 (source_support Σ)). eauto.
  - intros y H. rewrite lookup_empty in H. destruct H; discriminate.
Qed.

Section ParedEncoding.
Context (Σ : gctx) (HΣ : gctx_typing Σ).
Local Notation conv := (code_conv (coded_globals Σ)).
Local Infix "~~" := conv (at level 60).

Local Lemma cv_trans a b c : a ~~ b -> b ~~ c -> a ~~ c.
Proof. apply code_conv_trans, globals_closing. Qed.

Local Lemma cv_app a a' b b' : a ~~ a' -> b ~~ b' -> capp a b ~~ capp a' b'.
Proof. apply code_conv_binary; [apply globals_closing|intros; now constructor]. Qed.

Local Lemma cv_pair a a' b b' : a ~~ a' -> b ~~ b' -> cpair a b ~~ cpair a' b'.
Proof. apply code_conv_binary; [apply globals_closing|intros; now constructor]. Qed.

Local Lemma cv_case a a' b b' c c' : a ~~ a' -> b ~~ b' -> c ~~ c' -> ccase a b c ~~ ccase a' b' c'.
Proof. apply code_conv_ternary; [apply globals_closing|intros; now constructor]. Qed.

Local Lemma cv_if a a' b b' c c' : a ~~ a' -> b ~~ b' -> c ~~ c' -> cif a b c ~~ cif a' b' c'.
Proof. apply code_conv_ternary; [apply globals_closing|intros; now constructor]. Qed.

Local Lemma cv_proj b a a' : a ~~ a' -> cproj b a ~~ cproj b a'.
Proof. apply code_conv_map; intros; now constructor. Qed.

Local Lemma cv_inj b a a' : a ~~ a' -> cinj b a ~~ cinj b a'.
Proof. apply code_conv_map; intros; now constructor. Qed.

Local Hint Resolve code_conv_refl code_conv_par code_conv_clam cv_app cv_pair cv_case cv_if cv_proj cv_inj : conv.

Local Lemma cv_beta a a' b b' : a ~~ a' -> b ~~ b' ->
  capp (clam a) b ~~ inst (head_sub b') a'.
Proof.
  intros. eapply cv_trans with (b := inst (head_sub b) a).
  - apply code_conv_par. constructor; constructor.
  - apply code_conv_inst; [apply globals_closing | assumption |].
    intros [|i]; cbn; eauto with conv.
Qed.

Local Lemma cv_beta_nominal env x y a a' b b' :
  encode (bind_code env x) a ~~ encode (bind_code env y) a' ->
  encode env b ~~ encode env b' ->
  capp (clam (encode (bind_code env x) a)) (encode env b) ~~ encode env (subst y b' a').
Proof. rewrite <- beta_encode. apply cv_beta. Qed.

Local Lemma cv_bind env x y (L : aset) a b :
  (forall z, z ∉ L -> forall e, encode e (subst x (EFVar z) a) ~~ encode e (subst y (EFVar z) b)) ->
  encode (bind_code env x) a ~~ encode (bind_code env y) b.
Proof.
  intros H. destruct (fresh_outside L (Nat.max (max_name a) (max_name b))) as [z [Hz Hlen]].
  rewrite <- (encode_open _ _ z a), <- (encode_open _ _ z b) by lia.
  eauto.
Qed.

Local Lemma encode_oval v : oval v -> forall env env', encode env v = encode env' v.
Proof. induction 1 as [|b|a b Ha IHa Hb IHb|b t v Ht Hv IH]; cbn; intros; try reflexivity. now rewrite (IHa env env'), (IHb env env'). Qed.

Local Lemma cv_if_bit b t u : cif (cbit b) t u ~~ (if b then t else u).
Proof. apply code_conv_par. constructor; constructor. Qed.

Local Lemma cv_case_inj b t u v : ccase (cinj b t) u v ~~ capp (if b then u else v) t.
Proof. apply code_conv_par. constructor; constructor. Qed.

Local Lemma cv_proj_pair b t u : cproj b (cpair t u) ~~ (if b then t else u).
Proof. apply code_conv_par. constructor; constructor. Qed.

Local Hint Resolve cv_if_bit cv_case_inj cv_proj_pair cv_bind cv_beta_nominal : conv.

Local Lemma pared_encode a b : pared Σ a b -> forall env, encode env a ~~ encode env b.
Proof.
  induction 1; intro env; cbn;
    try solve [eauto 8 with conv].
  - rewrite (function_code_invariant _ _ _ _ env HΣ H). apply code_conv_par.
    apply CPGlobal. unfold coded_globals. now rewrite H.
  - eapply cv_trans with (b := capp (clam (encode (bind_code env z) τ)) (encode env e)).
    + apply cv_app; eauto with conv. apply code_conv_par. apply CPGlobal.
      unfold coded_globals. rewrite H, (oadt_code_invariant _ _ _ _ _ env HΣ H). reflexivity.
    + apply cv_beta_nominal; eauto with conv.
  - eapply cv_trans; [apply cv_proj_pair|]. destruct b; eauto with conv.
  - eapply cv_trans; [apply cv_if_bit|]. destruct b; eauto with conv.
  - eapply cv_trans; [apply cv_case_inj|]. destruct b; eauto 10 with conv.
  - eapply cv_trans; [apply cv_if_bit|]. destruct b; eauto with conv.
  - rewrite (encode_oval _ H0 env cfree). apply code_conv_refl.
  - eapply cv_trans; [apply cv_if_bit|]. destruct b; eauto with conv.
  - eapply cv_trans; [apply cv_case_inj|].
    apply code_conv_sym. eapply cv_trans; [apply cv_if_bit|].
    destruct b; cbn; apply code_conv_sym;
      rewrite <- (encode_oval _ H env cfree); eauto 12 with conv.
  - apply cv_trans with (b := capp (if b then encode env e1 else encode env e2) (encode env e)).
    + eauto with conv.
    + apply code_conv_sym. eapply cv_trans; [apply cv_if_bit|]. destruct b; apply code_conv_sym; eauto with conv.
  - apply cv_trans with (b := cif (if b then encode env e1 else encode env e2) (encode env e3) (encode env e4)).
    + eauto with conv.
    + apply code_conv_sym. eapply cv_trans; [apply cv_if_bit|]. destruct b; apply code_conv_sym; eauto with conv.
  - apply cv_trans with (b := cproj b' (if b then encode env e1 else encode env e2)).
    + eauto with conv.
    + apply code_conv_sym. eapply cv_trans; [apply cv_if_bit|]. destruct b; apply code_conv_sym; eauto with conv.
  - apply cv_trans with (b := ccase (if b then encode env e1 else encode env e2)
      (clam (encode (bind_code env z) e3)) (clam (encode (bind_code env u) e4))).
    + eauto with conv.
    + apply code_conv_sym. eapply cv_trans; [apply cv_if_bit|]. destruct b; apply code_conv_sym; eauto 10 with conv.
  - unfold ty_pi. eauto 10 with conv.
  - unfold ty_prod. eauto 10 with conv.
  - unfold ty_sum. eauto 10 with conv.
Qed.

Lemma source_conversion a b : pared_equiv Σ a b -> forall env, encode env a ~~ encode env b.
Proof.
  induction 1; intros env.
  - rewrite (alpha_encode _ _ env H). apply code_conv_refl.
  - eapply cv_trans; eauto using pared_encode.
  - apply code_conv_sym. eapply cv_trans; eauto using pared_encode, code_conv_sym.
Qed.
End ParedEncoding.

Section ObliviousCode.
Context (Σ : gctx).
Local Notation par := (code_par (coded_globals Σ)).
Local Notation red := (rtc par).
Local Notation conv := (code_conv (coded_globals Σ)).
Inductive obliv_code : code_expr -> Prop :=
| OCUnit : obliv_code ty_unit
| OCBool : obliv_code (ty_bool true)
| OCProd a b : obliv_code a -> obliv_code b -> obliv_code (ty_prod a b)
| OCSum a b : obliv_code a -> obliv_code b -> obliv_code (ty_sum true a b)
| OCIf e a b : obliv_code a -> obliv_code b -> obliv_code (cif e a b)
| OCCase e a b : obliv_code a -> obliv_code b -> obliv_code (ccase e (clam a) (clam b))
| OCBeta e a : obliv_code a -> obliv_code (capp (clam a) e)
| OCGlobal X z τ e a : Σ !! X = Some (DOADT z τ e) -> obliv_code (capp (cglobal X) a).

Local Hint Constructors obliv_code : obl.

Local Lemma obliv_inst t σ : obliv_code t -> obliv_code (inst σ t).
Proof. induction 1 in σ |- *; cbn; eauto with obl. all: first [apply OCProd | apply OCSum]; auto. Qed.

Local Lemma kind_obliv_code Γ τ k : kinding Σ Γ τ k ->
  k = KAny \/ k = KObliv -> forall env, obliv_code (encode env τ).
Proof.
  induction 1; intros Hk env; cbn; try solve [destruct Hk; discriminate]; eauto with obl.
  - destruct l; [constructor|cbn in Hk; destruct Hk; discriminate].
  - destruct κ; cbn in *; destruct Hk; discriminate.
  - apply OCCase.
    + destruct (fresh_outside L1 (max_name τ1)) as [x [Hx Hn]].
      rewrite <- (encode_open _ _ x τ1 Hn). eauto with obl.
    + destruct (fresh_outside L2 (max_name τ2)) as [x [Hx Hn]].
      rewrite <- (encode_open _ _ x τ2 Hn). eauto with obl.
  - apply OCBeta. destruct (fresh_outside L (max_name τ)) as [x [Hx Hn]].
    rewrite <- (encode_open _ _ x τ Hn). eauto with obl.
  - apply IHkinding. destruct κ, κ'; cbn in *; intuition discriminate.
Qed.

Local Lemma atom_tag_par k t : par (ctag k) t -> t = ctag k.
Proof. inversion 1; reflexivity. Qed.

Local Lemma tag_one_par k a t : par (capp (ctag k) a) t ->
  exists a', t = capp (ctag k) a' /\ par a a'.
Proof.
  inversion 1; subst; [eauto with code |].
  match goal with H : par (ctag _) _ |- _ => apply atom_tag_par in H as -> end.
  eauto.
Qed.

Local Lemma tag_two_par k a b t : par (capp (capp (ctag k) a) b) t ->
  exists a' b', t = capp (capp (ctag k) a') b' /\ par a a' /\ par b b'.
Proof.
  inversion 1; subst; [eauto 6 with code|].
  match goal with H : par (capp (ctag _) _) _ |- _ => destruct (tag_one_par _ _ _ H) as [? [-> ?]] end.
  eauto 6.
Qed.

Local Lemma tag_two_red k a b t : red (capp (capp (ctag k) a) b) t ->
  exists a' b', t = capp (capp (ctag k) a') b' /\ red a a' /\ red b b'.
Proof.
  intros H. remember (capp (capp (ctag k) a) b) as u eqn:E in H. revert a b E.
  induction H; intros p q ->.
  - exists p, q; eauto using rtc_refl.
  - destruct (tag_two_par _ _ _ _ H) as [a' [b' [-> [Ha Hb]]]].
    destruct (IHrtc a' b' eq_refl) as [a'' [b'' [-> [Ha' Hb']]]].
    exists a'', b''. split; [reflexivity|split; eapply rtc_l; eassumption].
Qed.

Local Lemma obs_tag_congr k a b a' b' :
  conv a a' -> conv b b' -> conv (capp (capp (ctag k) a) b) (capp (capp (ctag k) a') b').
Proof. intros; apply cv_app; [apply cv_app; [apply code_conv_refl|assumption]|assumption]. Qed.

Local Lemma global_one_par x t : par (cglobal x) t ->
  t = cglobal x \/ coded_globals Σ x = Some t.
Proof. inversion 1; subst; eauto. Qed.

Local Lemma oadt_obliv_body : gctx_typing Σ -> forall X z τ e,
  Σ !! X = Some (DOADT z τ e) -> obliv_code (encode (bind_code cfree z) e).
Proof.
  intros HΣ X z τ e HX. specialize (HΣ _ _ HX). inversion HΣ; subst.
  destruct (fresh_outside L (max_name e)) as [x [Hx Hn]].
  rewrite <- (encode_open _ _ x e Hn). eapply kind_obliv_code; [eauto | now right].
Qed.

Local Lemma obliv_par : gctx_typing Σ -> forall t u, obliv_code t -> par t u -> obliv_code u.
Proof.
  intros HΣ t u Ht. revert u. induction Ht; intros u Hstep.
  - now apply atom_tag_par in Hstep as ->; constructor.
  - now apply atom_tag_par in Hstep as ->; constructor.
  - destruct (tag_two_par _ _ _ _ Hstep) as [a' [b' [-> [? ?]]]]. apply OCProd; auto.
  - destruct (tag_two_par _ _ _ _ Hstep) as [a' [b' [-> [? ?]]]]. apply OCSum; auto.
  - inversion Hstep; subst; eauto with obl. destruct b0; eauto.
  - inversion Hstep; subst; eauto with obl.
    + match goal with H : par (clam a) _ |- _ => destruct (par_lam_shape _ _ _ H) as [a' [-> ?]] end.
      match goal with H : par (clam b) _ |- _ => destruct (par_lam_shape _ _ _ H) as [b' [-> ?]] end.
      eauto with obl.
    + match goal with H : par (clam a) _ |- _ => destruct (par_lam_shape _ _ _ H) as [a' [-> ?]] end.
      match goal with H : par (clam b) _ |- _ => destruct (par_lam_shape _ _ _ H) as [b' [-> ?]] end.
      destruct b0; eauto with obl.
  - inversion Hstep; subst; eauto with obl.
    + match goal with H : par (clam a) _ |- _ => destruct (par_lam_shape _ _ _ H) as [a' [-> ?]] end.
      eauto with obl.
    + eauto using obliv_inst.
  - inversion Hstep; subst; eauto with obl.
    match goal with Hglobal : par (cglobal _) _ |- _ =>
      destruct (global_one_par _ _ Hglobal) as [->|Hlookup]; [eauto with obl|];
      unfold coded_globals in Hlookup; rewrite H in Hlookup; injection Hlookup as <-;
      eauto using oadt_obliv_body with obl
    end.
Qed.

Local Lemma obliv_red (HΣ : gctx_typing Σ) t u : obliv_code t -> red t u -> obliv_code u.
Proof. intros H Hred. induction Hred; eauto using obliv_par. Qed.

Local Definition obliv_convert t := exists u, obliv_code u /\ conv t u.

Local Lemma obliv_convert_trans t u : conv t u -> obliv_convert u -> obliv_convert t.
Proof.
  intros H [a [Ha H']]. exists a; split; [assumption|].
  eapply cv_trans; eassumption.
Qed.

Local Lemma obliv_convert_prod (HΣ : gctx_typing Σ) a b : obliv_convert (ty_prod a b) -> obliv_convert a /\ obliv_convert b.
Proof.
  intros [c [Hc [d [H1 H2]]]].
  destruct (tag_two_red _ _ _ _ H1) as [a' [b' [-> [Ha Hb]]]].
  apply (obliv_red HΣ _ _ Hc) in H2. inversion H2; subst.
  split; [exists a'|exists b']; split; eauto; eexists; eauto using rtc_refl.
Qed.

Local Lemma no_obliv_tag_two (HΣ : gctx_typing Σ) k a b : k <> 3 -> k <> 4 ->
  ~ obliv_convert (capp (capp (ctag k) a) b).
Proof.
  intros K3 K4 [c [Hc [d [H1 H2]]]].
  destruct (tag_two_red _ _ _ _ H1) as [a' [b' [-> _]]].
  apply (obliv_red HΣ _ _ Hc) in H2. inversion H2; subst; congruence.
Qed.

Local Lemma no_obliv_tag (HΣ : gctx_typing Σ) k : k <> 0 -> k <> 1 -> ~ obliv_convert (ctag k).
Proof.
  intros K0 K1 [c [Hc [d [H1 H2]]]].
  assert (d = ctag k) as ->.
  { clear H2. remember (ctag k) as t eqn:E in H1. induction H1; [exact E|subst x; apply IHrtc; now apply atom_tag_par in H]. }
  apply (obliv_red HΣ _ _ Hc) in H2. inversion H2; subst; congruence.
Qed.

Local Lemma no_obliv_global (HΣ : gctx_typing Σ) X τ : Σ !! X = Some (DADT τ) -> ~ obliv_convert (cglobal X).
Proof.
  intros HX [c [Hc [d [H1 H2]]]].
  assert (d = cglobal X) as ->.
  { clear H2. remember (cglobal X) as t eqn:E in H1. induction H1; [exact E|subst x].
    apply global_one_par in H as [He|He]; [auto|].
    unfold coded_globals in He. now rewrite HX in He. }
  apply (obliv_red HΣ _ _ Hc) in H2. inversion H2.
Qed.
End ObliviousCode.

Local Lemma ovalty_shape v ω : ovalty v ω -> oval v /\ otval ω.
Proof.
  intros Hv. induction Hv as [|b|v1 v2 ω1 ω2 Hv1 [V1 W1] Hv2 [V2 W2]|b v ω1 ω2 Hv [V W] W'];
    try destruct b; cbn in *; split; repeat constructor; assumption.
Qed.

Inductive weak_obliv_shape : expr -> expr -> Prop :=
| WOSVal v ω : ovalty v ω -> weak_obliv_shape v ω
| WOSPair a b p q : weak_obliv_shape a p -> weak_obliv_shape b q -> weak_obliv_shape (EPair a b) (EProd p q)
| WOSIf b a c ω : weak_obliv_shape a ω -> weak_obliv_shape c ω ->
    weak_obliv_shape (EIte true (EBoxedLit b) a c) ω.


Section TypedWeakValues.
Context (Σ : gctx) (HΣ : gctx_typing Σ).
Local Notation conv := (code_conv (coded_globals Σ)).
Local Notation par := (code_par (coded_globals Σ)).
Local Notation red := (rtc par).

Local Lemma otval_par ω u : otval ω -> par (encode cfree ω) u -> u = encode cfree ω.
Proof.
  induction 1 in u |- *; cbn; intro Hr.
  - now apply atom_tag_par in Hr.
  - now apply atom_tag_par in Hr.
  - destruct (tag_two_par _ _ _ _ _ Hr) as [a [b [-> [Ha Hb]]]]. now rewrite (IHotval1 _ Ha), (IHotval2 _ Hb).
  - destruct (tag_two_par _ _ _ _ _ Hr) as [a [b [-> [Ha Hb]]]]. now rewrite (IHotval1 _ Ha), (IHotval2 _ Hb).
Qed.

Local Lemma otval_red ω u : otval ω -> red (encode cfree ω) u -> u = encode cfree ω.
Proof.
  intros Hω H. remember (encode cfree ω) as t eqn:E in H. induction H; [exact E|subst x; apply IHrtc; eauto using otval_par].
Qed.

Local Lemma otval_encode_inj ω ω' : otval ω -> otval ω' -> encode cfree ω = encode cfree ω' -> ω = ω'.
Proof.
  induction 1 in ω' |- *; inversion 1; subst; cbn; unfold ty_unit, ty_bool, ty_sum, ty_prod;
    try discriminate; try reflexivity; intros E; inversion E; subst; f_equal; eauto.
Qed.

Local Lemma otval_conv_inj ω ω' : otval ω -> otval ω' ->
  conv (encode cfree ω) (encode cfree ω') -> ω = ω'.
Proof.
  intros Hω Hω' [r [H1 H2]]. apply otval_encode_inj; try assumption.
  eapply otval_red in H1; eapply otval_red in H2; eauto; congruence.
Qed.

Local Lemma typed_obliv_weak Γ v l τ : typing Σ Γ v l τ -> wval v ->
  obliv_convert Σ (encode cfree τ) ->
  exists ω, otval ω /\ conv (encode cfree τ) (encode cfree ω) /\
    weak_obliv_shape v ω /\ (l = false -> ovalty v ω).
Proof.
  induction 1; intros Hv Htype;
    try match goal with H : wval _ |- _ => solve [inversion H] end.
  - exists EUnitT. repeat split; eauto using code_conv_refl, otval, weak_obliv_shape, ovalty.
  - exfalso. eapply (no_obliv_tag Σ HΣ 2); [lia|lia|exact Htype].
  - exfalso. cbn in Htype. unfold ty_pi in Htype. destruct l2;
      eapply no_obliv_tag_two in Htype; try (lia || eassumption); contradiction.
  - inversion Hv; subst. cbn in Htype.
    apply (obliv_convert_prod Σ HΣ) in Htype as [H1 H2].
    destruct (IHtyping1 ltac:(assumption) H1) as [ω1 [W1 [C1 [HW1 HV1]]]].
    destruct (IHtyping2 ltac:(assumption) H2) as [ω2 [W2 [C2 [HW2 HV2]]]].
    exists (EProd ω1 ω2). repeat split; try solve [econstructor; eassumption].
    + cbn. now apply obs_tag_congr.
    + change (orb l1 l2 = false -> ovalty (EPair e1 e2) (EProd ω1 ω2)).
      destruct l1, l2; cbn; intros; try discriminate. eauto using ovalty.
  - exfalso. cbn in Htype. unfold ty_sum in Htype.
    eapply (no_obliv_tag_two Σ HΣ 5); [lia|lia|exact Htype].
  - exfalso. cbn in Htype. eapply no_obliv_global in Htype; eauto.
  - inversion Hv; subst. 
    destruct (IHtyping2 ltac:(assumption) Htype) as [ω1 [W1 [C1 [HW1 HV1]]]].
    destruct (IHtyping3 ltac:(assumption) Htype) as [ω2 [W2 [C2 [HW2 HV2]]]].
    assert (ω1 = ω2) as <- by (apply otval_conv_inj; try assumption;
      eapply cv_trans; [apply code_conv_sym; exact C1|exact C2]).
    exists ω1. repeat split; try assumption; [now constructor|discriminate].
  - exists (EBool true). repeat split; eauto using code_conv_refl, otval, weak_obliv_shape, ovalty.
  - exists ω. repeat split; eauto using code_conv_refl, weak_obliv_shape.
    eapply ovalty_shape; eassumption.
  - pose proof (source_conversion _ HΣ _ _ H0 cfree) as Hc.
    destruct (IHtyping Hv) as [ω [W [C [HW HV]]]];
      [eapply obliv_convert_trans; eauto|].
    exists ω. repeat split; try assumption.
    + eapply cv_trans; [apply code_conv_sym; exact Hc|exact C].
    + intro E. subst l. apply HV. destruct l'; cbn in *; intuition.
Qed.

Local Lemma typed_oval_of_kind Γ v τ : typing Σ Γ v false τ -> wval v -> kinding Σ Γ τ KObliv ->
  exists ω, ovalty v ω /\ conv (encode cfree τ) (encode cfree ω).
Proof.
  intros Ht Hv Hk. destruct (typed_obliv_weak _ _ _ _ Ht Hv) as [ω [_ [H1 [_ H2]]]].
  - exists (encode cfree τ); split; [eapply kind_obliv_code; eauto | apply code_conv_refl].
  - exists ω; eauto.
Qed.

Lemma typed_mux_payloads Γ v w τ : typing Σ Γ v false τ -> typing Σ Γ w false τ ->
  wval v -> wval w -> kinding Σ Γ τ KObliv -> exists ω, ovalty v ω /\ ovalty w ω.
Proof.
  intros Hv Hw V W Hk. destruct (typed_oval_of_kind _ _ _ Hv V Hk) as [ω [H1 C1]].
  destruct (typed_oval_of_kind _ _ _ Hw W Hk) as [ω' [H2 C2]].
  assert (ω = ω') as <-.
  { apply otval_conv_inj; try (eapply ovalty_shape; eassumption).
    eapply cv_trans; [apply code_conv_sym; exact C1|exact C2]. }
  eauto.
Qed.
End TypedWeakValues.

Section RuntimeEncoding.
Context (Σ : gctx) (HΣ : gctx_typing Σ).
Local Notation conv := (code_conv (coded_globals Σ)).
Local Infix "~~" := conv (at level 60).
Local Hint Resolve code_conv_refl code_conv_clam cv_app cv_pair cv_case cv_if cv_proj cv_inj
  cv_beta_nominal cv_proj_pair cv_if_bit cv_case_inj : runtime_code.

Local Lemma context_code ℇ : ectx ℇ -> forall t u env,
  encode env t ~~ encode env u -> encode env (ℇ t) ~~ encode env (ℇ u).
Proof.
  destruct 1; intros; cbn; try solve [eauto 8 with runtime_code];
    unfold ty_prod, ty_sum; eauto 8 with runtime_code.
Qed.

Local Lemma distribute_bit (f : code_expr -> code_expr) (Hf : forall a b, a ~~ b -> f a ~~ f b)
    b t u : f (cif (cbit b) t u) ~~ cif (cbit b) (f t) (f u).
Proof.
  eapply cv_trans with (b := f (if b then t else u)).
  - apply Hf, cv_if_bit.
  - apply code_conv_sym. destruct b; apply cv_if_bit.
Qed.

Local Lemma lifting_code ℇ : lectx ℇ -> forall b t u env,
  encode env (ℇ (EIte true (EBoxedLit b) t u)) ~~
  encode env (EIte true (EBoxedLit b) (ℇ t) (ℇ u)).
Proof.
  destruct 1; intros b0 t u env; cbn; try solve [apply code_conv_refl].
  - apply distribute_bit with (f := fun x => capp x (encode env v2)); eauto with runtime_code.
  - apply distribute_bit with (f := fun x => cif x (encode env e1) (encode env e2)); eauto with runtime_code.
  - apply distribute_bit with (f := cproj b); eauto with runtime_code.
  - apply distribute_bit with (f := fun q => ccase q (clam (encode (bind_code env x) e1)) (clam (encode (bind_code env y) e2)));
      eauto with runtime_code.
Qed.

Lemma step_code t u : step Σ t u -> forall env, encode env t ~~ encode env u.
Proof.
  induction 1; intro env; cbn; try solve [eauto 8 with runtime_code].
  - eapply cv_trans; [apply cv_if_bit|]. destruct b; apply code_conv_refl.
  - eapply cv_trans; [apply cv_case_inj|]. destruct b; eauto with runtime_code.
  - eapply cv_trans; [apply cv_proj_pair|]. destruct b; apply code_conv_refl.
  - rewrite (function_code_invariant _ _ _ _ env HΣ H). apply code_conv_par.
    apply CPGlobal. unfold coded_globals. now rewrite H.
  - eapply cv_trans with (b := capp (clam (encode (bind_code env x) τ)) (encode env v)).
    + apply cv_app; eauto with runtime_code. apply code_conv_par. apply CPGlobal.
      unfold coded_globals. rewrite H0, (oadt_code_invariant _ _ _ _ _ env HΣ H0). reflexivity.
    + eauto with runtime_code.
  - rewrite (encode_oval _ H0 env cfree). apply code_conv_refl.
  - eapply cv_trans; [apply cv_if_bit|]. destruct b; apply code_conv_refl.
  - eapply cv_trans; [apply cv_case_inj|].
    apply code_conv_sym. eapply cv_trans; [apply cv_if_bit|].
    destruct b; cbn; apply code_conv_sym;
      rewrite <- (encode_oval _ H env cfree); eauto with runtime_code.
  - eapply lifting_code; eassumption.
  - eapply context_code; eauto.
Qed.
End RuntimeEncoding.


Local Lemma stable_weak_value Σ v u : wval v -> step Σ v u -> False.
Proof.
  intros V H. induction H; try solve [inversion V].
  - destruct H; inversion V.
  - destruct H; inversion V; subst; eauto using wval.
Qed.

Local Lemma ready_mux_outcome Σ b v w u : wval v -> wval w ->
  step Σ (EMux (EBoxedLit b) v w) u -> u = (if b then v else w).
Proof.
  intros V W H. inversion H; subst; try reflexivity.
  - match goal with C : lectx _ |- _ => destruct C; discriminate end.
  - match goal with C : ectx _ |- _ => destruct C end; simpl in *; try discriminate; simplify_eq;
      exfalso; match goal with
      | Hs : step _ (EBoxedLit ?bit) _ |- _ => exact (stable_weak_value _ _ _ (WBoxedLit bit) Hs)
      | Hs : step _ ?a _, Ha : wval ?a |- _ => exact (stable_weak_value _ _ _ Ha Hs)
      end.
Qed.

Local Lemma typed_mux_inv Σ Γ b v w l τ : typing Σ Γ (EMux (EBoxedLit b) v w) l τ ->
  exists τ', typing Σ Γ v false τ' /\ typing Σ Γ w false τ' /\ kinding Σ Γ τ' KObliv.
Proof.
  remember (EMux (EBoxedLit b) v w) as e eqn:E. intros H. induction H; inversion E; subst; eauto 8.
Qed.

Local Lemma compare_obliv_type a b : otval a -> otval b ->
  forall secret pa pb n, compare_raw secret pa pb n a b = true <-> a = b.
Proof.
  intros Ha. revert b. induction Ha; intros rhs Hb s pa pb n; inversion Hb; subst; cbn;
    try (split; [discriminate|congruence]); try tauto.
  all: rewrite Bool.andb_true_iff, IHHa1, IHHa2 by assumption; intuition congruence.
Qed.

Local Lemma compare_obliv_payload a b p q : ovalty a p -> ovalty b q ->
  forall pa pb n, compare_raw true pa pb n a b = true -> p = q.
Proof.
  intros Ha. revert b q. induction Ha; intros rhs q Hr pa pb n Hobs;
    inversion Hr; subst; cbn in Hobs; try discriminate; try reflexivity.
  - apply Bool.andb_true_iff in Hobs as [H1 H2]. f_equal; eauto.
  - pose proof (proj2 (ovalty_shape _ _ Hr)) as Hq.
    assert (otval (ESum true ω1 ω2)) as Hp.
    { destruct b; constructor; cbn in *; try assumption; eapply ovalty_shape; eassumption. }
    apply (proj1 (compare_obliv_type _ _ Hp Hq false (fun z => z) (fun z => z) n)). exact Hobs.
Qed.

Local Lemma compare_equal_obliv_payload a b p : ovalty a p -> ovalty b p ->
  forall pa pb n, compare_raw true pa pb n a b = true.
Proof.
  intros Ha. revert b. induction Ha; intros rhs Hr pa pb n; inversion Hr; subst; cbn; try reflexivity.
  - apply Bool.andb_true_iff. split; eauto.
  - exact (proj2 (compare_obliv_type _ _ (proj2 (ovalty_shape _ _ Hr)) (proj2 (ovalty_shape _ _ Hr)) false (fun z => z) (fun z => z) n) eq_refl).
Qed.

Lemma ready_mux_traces Σ b c v w v' w' τ τ' :
  program_typing Σ (EMux (EBoxedLit b) v w) τ ->
  program_typing Σ (EMux (EBoxedLit c) v' w') τ' ->
  indistinguishable (EMux (EBoxedLit b) v w) (EMux (EBoxedLit c) v' w') ->
  wval v -> wval w -> wval v' -> wval w' ->
  forall n out,
    nsteps (step Σ) n (EMux (EBoxedLit b) v w) out ->
    (exists out', nsteps (step Σ) n (EMux (EBoxedLit c) v' w') out') /\
    (forall out', nsteps (step Σ) n (EMux (EBoxedLit c) v' w') out' -> indistinguishable out out').
Proof.
  intros [GS HS] [_ HT] HI V W V' W' n out Hrun.
  destruct (typed_mux_inv _ _ _ _ _ _ _ HS) as [p [P1 [P2 P]]].
  destruct (typed_mux_inv _ _ _ _ _ _ _ HT) as [q [Q1 [Q2 Q]]].
  destruct (typed_mux_payloads _ GS _ _ _ _ P1 P2 V W P) as [p0 [H1 H2]].
  destruct (typed_mux_payloads _ GS _ _ _ _ Q1 Q2 V' W' Q) as [q0 [H1' H2']].
  assert (p0 = q0) as <-.
  { pose proof HI as Hcmp. unfold indistinguishable in Hcmp. cbn in Hcmp.
    repeat rewrite Bool.andb_true_iff in Hcmp. destruct Hcmp as [Hcmp _].
    exact (compare_obliv_payload v v' p0 q0 H1 H1' _ _ _ Hcmp). }
  inversion Hrun as [|n0 a y z Hs Hrest]; subst.
  - split; [eexists; constructor|]. intros out' R. inversion R; subst; assumption.
  - pose proof (ready_mux_outcome _ _ _ _ _ V W Hs) as ->.
    assert (wval (if b then v else w)) as W1 by (destruct b; assumption).
    inversion Hrest; subst.
    + split.
      * exists (if c then v' else w'). econstructor; [now constructor | constructor].
      * intros out' R. inversion R as [|n' a' y' z' Hs' Hrest']; subst.
        pose proof (ready_mux_outcome _ _ _ _ _ V' W' Hs') as ->.
        inversion Hrest'; subst. unfold indistinguishable.
        destruct b, c; apply compare_equal_obliv_payload with p0; assumption.
    + exfalso. eapply stable_weak_value; eassumption.
Qed.


Local Definition same_traces Σ a b := forall n a',
  nsteps (step Σ) n a a' ->
  (exists b', nsteps (step Σ) n b b') /\
  (forall b', nsteps (step Σ) n b b' -> indistinguishable a' b').

Lemma trace_from_lockstep Σ (valid : expr -> Prop)
  (preserve : forall a a', valid a -> step Σ a a' -> valid a')
  (lockstep : forall a b a', valid a -> valid b -> indistinguishable a b -> step Σ a a' ->
    (exists b', step Σ b b') /\ (forall b', step Σ b b' -> indistinguishable a' b'))
  a b : valid a -> valid b -> indistinguishable a b -> same_traces Σ a b.
Proof.
  intros Ha Hb Hab n a' Hrun. revert b Ha Hb Hab.
  induction Hrun as [a|n a next a' Hone Hrest IH]; intros b Ha Hb Hab.
  - split; [eexists; constructor|].
    intros b' Hzero; inversion Hzero; subst; assumption.
  - destruct (lockstep a b next Ha Hb Hab Hone) as [[nextB Hnext] Hall].
    assert (valid next) by eauto.
    split.
    + destruct (IH nextB H (preserve _ _ Hb Hnext) (Hall _ Hnext)) as [[b' Hb'] _].
      exists b'. eapply nsteps_l; eassumption.
    + intros b' HrunB. inversion HrunB as [|n' b0 nextB' b0' Hnext' Hrest']; subst.
      destruct (IH nextB' H (preserve _ _ Hb Hnext') (Hall _ Hnext')) as [_ Hlast].
      now apply Hlast.
Qed.
(* Lexical variables in the runtime representation use de Bruijn indices.
   The applied constants retain all the annotations used by execution. *)
Local Definition rnode1 k a := capp (ctag k) a.
Local Definition rnode2 k a b := capp (rnode1 k a) b.
Local Definition rnode3 k a b c := capp (rnode2 k a b) c.
Local Definition rabs (l : bool) a b := rnode2 (if l then 10 else 11) a (clam b).
Local Definition rif (l : bool) a b c := rnode3 (if l then 12 else 13) a b c.
Local Definition rinj (l b : bool) a e := rnode2 (if l then if b then 14 else 15 else if b then 16 else 17) a e.
Local Definition rcase (l : bool) a b c := rnode3 (if l then 18 else 19) a (clam b) (clam c).
Local Definition rfold x e := rnode2 20 (cfree x) e.
Local Definition runfold x e := rnode2 21 (cfree x) e.
Local Definition rsec := rnode1 22.
Local Definition rtape := rnode1 23.
Local Definition rmux := rnode3 24.
Local Definition rblit (b : bool) := ctag (if b then 25 else 26).
Local Definition rbinj (b : bool) a e := rnode2 (if b then 27 else 28) a e.
Local Definition runit := ctag 8.
Local Definition rapp := rnode2 29.
Local Definition rlet a b := rnode2 30 a (clam b).

Local Fixpoint quote (env : atom -> code_expr) (e : expr) : code_expr :=
  match e with
  | EFVar x => env x
  | EGVar x => cglobal x
  | EUnitT => ty_unit
  | EBool b => ty_bool b
  | EProd a b => ty_prod (quote env a) (quote env b)
  | ESum l a b => ty_sum l (quote env a) (quote env b)
  | EPi x l a b => ty_pi l (quote env a) (quote (bind_code env x) b)
  | EUnitV => runit
  | ELit b => cbit b
  | EAbs x l a e => rabs l (quote env a) (quote (bind_code env x) e)
  | EApp a b => rapp (quote env a) (quote env b)
  | ELet x a b => rlet (quote env a) (quote (bind_code env x) b)
  | EIte l a b c => rif l (quote env a) (quote env b) (quote env c)
  | EPair a b => cpair (quote env a) (quote env b)
  | EProj b a => cproj b (quote env a)
  | EInj l b a e => rinj l b (quote env a) (quote env e)
  | ECase x y l a b c => rcase l (quote env a) (quote (bind_code env x) b) (quote (bind_code env y) c)
  | EFold x e => rfold x (quote env e)
  | EUnfold x e => runfold x (quote env e)
  | ESec e => rsec (quote env e)
  | ETape e => rtape (quote env e)
  | EMux a b c => rmux (quote env a) (quote env b) (quote env c)
  | EBoxedLit b => rblit b
  | EBoxedInj b a e => rbinj b (quote cfree a) (quote cfree e)
  end.

Local Ltac quote_simpl :=
  cbn [quote ty_unit ty_bool ty_pi ty_prod ty_sum rabs rapp rlet rif rinj rcase rfold runfold
       rsec rtape rmux rblit rbinj rnode1 rnode2 rnode3 runit rename inst code_closed].
Local Lemma quote_mono t env env' m :
  max_name t <= m ->
  (forall x, String.length x <= m -> env x = env' x) -> quote env t = quote env' t.
Proof.
  revert env env'. induction t; intros env env' Ht H; quote_simpl; try reflexivity.
  all: cbn [max_name] in Ht.
  all: repeat rewrite Nat.max_lub_iff in Ht.
  all: try solve [apply H; lia].
  all: assert (forall x z, String.length z <= m -> bind_code env x z = bind_code env' x z) as Hbind
    by (intros; unfold bind_code; destruct (String.eqb _ _); try reflexivity; f_equal; auto).
  all: try rewrite (IHt env env') by (first [tauto | assumption]).
  all: try rewrite (IHt1 env env') by (first [tauto | assumption]).
  all: try rewrite (IHt2 env env') by (first [tauto | assumption]).
  all: try rewrite (IHt3 env env') by (first [tauto | assumption]).
  all: try rewrite (IHt2 (bind_code env x) (bind_code env' x)) by (first [tauto | apply Hbind]).
  all: try rewrite (IHt3 (bind_code env y) (bind_code env' y)) by (first [tauto | apply Hbind]).
  all: reflexivity.
Qed.

Local Lemma quote_closing t env k :
  (forall x, code_closed k (env x)) -> code_closed k (quote env t).
Proof.
  induction t in env, k |- *; quote_simpl;
    intros H; try solve [intuition eauto using bind_closing].
  repeat split; try (apply IHt1 || apply IHt2); intros; constructor.
Qed.

Local Lemma quote_rename t env r :
  rename r (quote env t) = quote (fun z => rename r (env z)) t.
Proof.
  induction t in env, r |- *; quote_simpl;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try rewrite (quote_mono t2 _ (bind_code (fun z => rename r (env z)) x) (max_name t2))
    by (apply Nat.le_refl || (intros; apply bind_rename)).
  all: try rewrite (quote_mono t3 _ (bind_code (fun z => rename r (env z)) y) (max_name t3))
    by (apply Nat.le_refl || (intros; apply bind_rename)).
  all: reflexivity.
Qed.

Local Lemma quote_inst t env σ :
  inst σ (quote env t) = quote (fun z => inst σ (env z)) t.
Proof.
  induction t in env, σ |- *; quote_simpl;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3; try reflexivity.
  all: try rewrite (quote_mono t2 _ (bind_code (fun z => inst σ (env z)) x) (max_name t2))
    by (apply Nat.le_refl || (intros; apply bind_inst)).
  all: try rewrite (quote_mono t3 _ (bind_code (fun z => inst σ (env z)) y) (max_name t3))
    by (apply Nat.le_refl || (intros; apply bind_inst)).
  all: reflexivity.
Qed.

Local Definition subst_quote_env (env : atom -> code_expr) x (v : expr) (p : atom -> atom) (z : atom) :=
  if String.eqb (p z) x then quote env v else env (p z).

Local Lemma quote_shift_fresh v env n :
  max_name v < n -> quote (bind_code env (fresh n)) v = rename S (quote env v).
Proof.
  intros H. rewrite quote_rename. eapply quote_mono; [apply Nat.le_refl|].
  intros z Hz. unfold bind_code.
  assert (z <> fresh n) by (intro E; rewrite E, fresh_length in Hz; lia).
  now rewrite (proj2 (String.eqb_neq _ _) H0).
Qed.

Local Lemma subst_quote_binder env x v p m n y z :
  Inj eq eq p -> (forall z, String.length z <= m -> String.length (p z) < n) ->
  max_name v < n -> String.length x < n -> String.length z <= m ->
  subst_quote_env (bind_code env (fresh n)) x v (fun z : atom => swap (p y) (fresh n) (p z)) z =
  bind_code (subst_quote_env env x v p) y z.
Proof.
  intros Hi Hb Hv Hx Hz.
  assert (p z <> fresh n) by (specialize (Hb z Hz); intro E; rewrite E, fresh_length in Hb; lia).
  assert (fresh n <> x) by (intro E; rewrite <- E, fresh_length in Hx; lia).
  unfold subst_quote_env, bind_code, swap.
  destruct (String.eqb z y) eqn:E.
  - apply String.eqb_eq in E as ->. rewrite String.eqb_refl, (proj2 (String.eqb_neq _ _) H0).
    now repeat rewrite String.eqb_refl.
  - apply String.eqb_neq in E.
    assert (p z <> p y) by (intro E'; apply E; now apply Hi).
    rewrite (proj2 (String.eqb_neq _ _) H1), (proj2 (String.eqb_neq _ _) H).
    destruct (String.eqb (p z) x); [apply quote_shift_fresh; exact Hv|].
    now rewrite (proj2 (String.eqb_neq _ _) H).
Qed.

Local Lemma quote_descend t env x v p n m :
  max_name t <= m ->
  Inj eq eq p -> (forall z, String.length z <= m -> String.length (p z) < n) ->
  max_name v < n -> String.length x < n ->
  quote env (descend x v p n t) = quote (subst_quote_env env x v p) t.
Proof.
  induction t in env, p, n |- *; cbn [quote descend ty_pi ty_prod ty_sum]; intros Ht Hi Hp Hv Hx; quote_simpl.
  all: cbn [max_name] in Ht.
  all: try solve [unfold subst_quote_env; now destruct (String.eqb (p x0) x)].
  all: try reflexivity.
  all: cbn [max_name] in Ht.
  all: repeat rewrite Nat.max_lub_iff in Ht.
  all: try rewrite (IHt env p n) by (tauto || assumption).
  all: try rewrite (IHt1 env p n) by (tauto || assumption).
  all: try rewrite (IHt2 env p n) by (tauto || assumption).
  all: try rewrite (IHt3 env p n) by (tauto || assumption).
  all: try reflexivity.
  all: try rewrite (IHt2 (bind_code env (fresh n)) (fun z : atom => swap (p x0) (fresh n) (p z)) (S n))
    by (try assumption; try lia; try tauto; try (apply swap_bound; assumption); intros ? ? E; apply swap_inj in E; now apply Hi).
  all: try rewrite (IHt3 (bind_code env (fresh n)) (fun z : atom => swap (p y) (fresh n) (p z)) (S n))
    by (try assumption; try lia; try tauto; try (apply swap_bound; assumption); intros ? ? E; apply swap_inj in E; now apply Hi).
  all: assert (forall y z, String.length z <= m ->
      subst_quote_env (bind_code env (fresh n)) x v (fun z : atom => swap (p y) (fresh n) (p z)) z =
      bind_code (subst_quote_env env x v p) y z) as Hbind by (intros; eapply subst_quote_binder; eassumption).
  all: try rewrite (quote_mono t2 _ (bind_code (subst_quote_env env x v p) x0) m) by (tauto || apply Hbind).
  all: try rewrite (quote_mono t3 _ (bind_code (subst_quote_env env x v p) y) m) by (tauto || apply Hbind).
  all: reflexivity.
Qed.

Local Lemma quote_subst t env x v :
  quote env (subst x v t) = quote (update_code env x (quote env v)) t.
Proof.
  unfold subst, update_code. eapply quote_descend with (m := max_name t);
    try (intros ? ? E; exact E); cbv beta; intros; lia.
Qed.

Local Lemma beta_quote t v x env :
  inst (head_sub (quote env v)) (quote (bind_code env x) t) = quote env (subst x v t).
Proof.
  rewrite quote_inst, quote_subst. eapply quote_mono; [apply Nat.le_refl |].
  intros z _. unfold bind_code, update_code.
  destruct (String.eqb z x); cbn; [reflexivity|].
  now rewrite inst_rename, inst_id.
Qed.

Local Lemma quote_open env x y t : String.length y > max_name t ->
  quote (open_code env y) (subst x (EFVar y) t) = quote (bind_code env x) t.
Proof.
  intros Hy. rewrite quote_subst. cbn [quote]. unfold open_code.
  eapply quote_mono; [apply Nat.le_refl |].
  intros z Hz. unfold update_code, bind_code.
  assert (z <> y) by (intro E; rewrite E in Hz; lia).
  destruct (String.eqb z x); rewrite ?String.eqb_refl, ?(proj2 (String.eqb_neq _ _) H); reflexivity.
Qed.

Local Definition quote_support (Γ : tctx) (t : expr) :=
  forall env env',
    (forall x, is_Some (Γ !! x) -> env x = env' x) -> quote env t = quote env' t.

Local Lemma quote_support_open Γ (L : aset) x τ t :
  (forall y, y ∉ L -> quote_support (<[y:=τ]>Γ) (subst x (EFVar y) t)) ->
  forall env env', (forall z, is_Some (Γ !! z) -> env z = env' z) ->
    quote (bind_code env x) t = quote (bind_code env' x) t.
Proof.
  intros H env env' He.
  destruct (fresh_outside L (max_name t)) as [y [HyL Hy]].
  rewrite <- (quote_open _ _ y t Hy), <- (quote_open env' _ y t Hy).
  apply (H y HyL). intros z Hz. unfold open_code, update_code.
  destruct (String.eqb z y) eqn:E; [reflexivity|]. f_equal; apply He.
  apply String.eqb_neq in E. now rewrite lookup_insert_ne in Hz by congruence.
Qed.

Scheme typing_quote_support_ind := Induction for typing Sort Prop
  with kinding_quote_support_ind := Induction for kinding Sort Prop.
Combined Scheme source_quote_support_ind from typing_quote_support_ind, kinding_quote_support_ind.

Local Lemma source_quote_support Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> quote_support Γ e) /\
  (forall Γ τ k, kinding Σ Γ τ k -> quote_support Γ τ).
Proof.
  apply source_quote_support_ind; intros; unfold quote_support in *; intros env env' Heq; cbn;
    try solve [reflexivity | eauto].
  all: repeat match goal with
  | H : forall (r r' : atom -> code_expr), _ -> quote r ?t = quote r' ?t |- _ =>
    progress rewrite (H env env' Heq)
  | H : forall x : atom, x ∉ ?L -> forall (r r' : atom -> code_expr),
      (forall k, is_Some (<[x:=?T]> ?G !! k) -> r k = r' k) ->
      quote r (subst ?z (EFVar x) ?t) = quote r' (subst ?z (EFVar x) ?t) |- _ =>
    progress rewrite (quote_support_open G L z T t H env env' Heq)
  end.
  all: try reflexivity.
  all: match goal with |- rinj ?l ?b _ ?v = rinj ?l ?b _ ?v =>
    apply (f_equal (fun a => rinj l b a v)); apply (H0 env env' Heq)
  end.
Qed.


(* Executable interpretation of the annotations retained by [quote]. *)
Local Fixpoint forget (e : code_expr) : code_expr :=
  match e with
  | ctag 25 => cbit true
  | ctag 26 => cbit false
  | capp (ctag 22) e | capp (ctag 23) e => forget e
  | capp (capp (ctag 10) _) e | capp (capp (ctag 11) _) e => forget e
  | capp (capp (ctag 14) _) e | capp (capp (ctag 16) _) e | capp (capp (ctag 27) _) e => cinj true (forget e)
  | capp (capp (ctag 15) _) e | capp (capp (ctag 17) _) e | capp (capp (ctag 28) _) e => cinj false (forget e)
  | capp (capp (ctag 20) _) e | capp (capp (ctag 21) _) e => forget e
  | capp (capp (capp (ctag 12) a) b) c | capp (capp (capp (ctag 13) a) b) c
  | capp (capp (capp (ctag 24) a) b) c => cif (forget a) (forget b) (forget c)
  | capp (capp (capp (ctag 18) a) b) c | capp (capp (capp (ctag 19) a) b) c => ccase (forget a) (forget b) (forget c)
  | capp (capp (ctag 29) a) b => capp (forget a) (forget b)
  | capp (capp (ctag 30) a) b => capp (forget b) (forget a)
  | capp a b => capp (forget a) (forget b)
  | clam a => clam (forget a)
  | cpair a b => cpair (forget a) (forget b)
  | cproj b a => cproj b (forget a)
  | cinj b a => cinj b (forget a)
  | ccase a b c => ccase (forget a) (forget b) (forget c)
  | cif a b c => cif (forget a) (forget b) (forget c)
  | e => e
  end.

Local Definition lexical_env (env : atom -> code_expr) :=
  forall x, (exists i, env x = cvar i) \/ (exists y, env x = cfree y).

Local Lemma lexical_free : lexical_env cfree.
Proof. intros x. right. eauto. Qed.

Local Lemma lexical_bind env x : lexical_env env -> lexical_env (bind_code env x).
Proof.
  intros H z. unfold bind_code. destruct (String.eqb z x); [left; eauto|].
  destruct (H z) as [[i ->]|[y ->]]; cbn; eauto.
Qed.

Local Lemma lexical_open env x : lexical_env env -> lexical_env (open_code env x).
Proof.
  intros H z. unfold open_code, update_code. destruct (String.eqb z x); [left; eauto|].
  destruct (H z) as [[i ->]|[y ->]]; cbn; eauto.
Qed.

Local Lemma forget_ty_unit  : forget (ty_unit ) = ty_unit.
Proof. reflexivity. Qed.
Local Lemma forget_ty_bool (l : bool) : forget (ty_bool l) = ty_bool l.
Proof. destruct l; reflexivity. Qed.
Local Lemma forget_runit  : forget (runit ) = runit.
Proof. reflexivity. Qed.
Local Lemma forget_ctag_8  : forget (ctag 8 ) = ctag 8.
Proof. reflexivity. Qed.
Local Lemma forget_ty_prod a b : forget (ty_prod a b) = ty_prod (forget a) (forget b).
Proof. reflexivity. Qed.
Local Lemma forget_ty_sum (l : bool) a b : forget (ty_sum l a b) = ty_sum l (forget a) (forget b).
Proof. destruct l; reflexivity. Qed.
Local Lemma forget_ty_pi (l : bool) a b : forget (ty_pi l a b) = ty_pi l (forget a) (forget b).
Proof. destruct l; reflexivity. Qed.
Local Lemma forget_rabs (l : bool) a b : forget (rabs l a b) = clam (forget b).
Proof. destruct l; reflexivity. Qed.
Local Lemma forget_rapp a b : forget (rapp a b) = capp (forget a) (forget b).
Proof. reflexivity. Qed.
Local Lemma forget_rlet a b : forget (rlet a b) = capp (clam (forget b)) (forget a).
Proof. reflexivity. Qed.
Local Lemma forget_rif (l : bool) a b c : forget (rif l a b c) = cif (forget a) (forget b) (forget c).
Proof. destruct l; reflexivity. Qed.
Local Lemma forget_rinj (l b : bool) a e : forget (rinj l b a e) = cinj b (forget e).
Proof. destruct l, b; reflexivity. Qed.
Local Lemma forget_rcase (l : bool) a b c : forget (rcase l a b c) = ccase (forget a) (clam (forget b)) (clam (forget c)).
Proof. destruct l; reflexivity. Qed.
Local Lemma forget_rfold x e : forget (rfold x e) = forget e.
Proof. reflexivity. Qed.
Local Lemma forget_runfold x e : forget (runfold x e) = forget e.
Proof. reflexivity. Qed.
Local Lemma forget_rsec e : forget (rsec e) = forget e.
Proof. reflexivity. Qed.
Local Lemma forget_rtape e : forget (rtape e) = forget e.
Proof. reflexivity. Qed.
Local Lemma forget_rmux a b c : forget (rmux a b c) = cif (forget a) (forget b) (forget c).
Proof. reflexivity. Qed.
Local Lemma forget_rblit (b : bool) : forget (rblit b) = cbit b.
Proof. destruct b; reflexivity. Qed.
Local Lemma forget_rbinj (b : bool) a e : forget (rbinj b a e) = cinj b (forget e).
Proof. destruct b; reflexivity. Qed.
Local Lemma forget_cproj (b : bool) a : forget (cproj b a) = cproj b (forget a).
Proof. destruct b; reflexivity. Qed.
Local Lemma forget_cpair a b : forget (cpair a b) = cpair (forget a) (forget b).
Proof. reflexivity. Qed.
Local Hint Rewrite forget_ty_unit forget_ty_bool forget_runit forget_ctag_8 forget_ty_prod forget_ty_sum forget_ty_pi forget_rabs forget_rapp forget_rlet forget_rif forget_rinj forget_rcase forget_rfold forget_runfold forget_rsec forget_rtape forget_rmux forget_rblit forget_rbinj forget_cproj forget_cpair : qforget.

Local Lemma forget_quote t env : lexical_env env -> forget (quote env t) = encode env t.
Proof.
  induction t in env |- *; intro H; cbn [quote encode]; autorewrite with qforget;
    try rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3 by (eauto using lexical_bind, lexical_free);
    try reflexivity.
  destruct (H x) as [[i ->]|[y ->]]; reflexivity.
Qed.

Local Definition qterm := (code_expr * code_expr)%type.
Local Definition qraw (q : qterm) := fst q.
Local Definition qcode (q : qterm) := snd q.
Local Definition coherent (q : qterm) := forget (qraw q) = qcode q.
Local Definition qenclose (env : atom -> code_expr) (t : expr) : qterm :=
  (quote env t, encode env t).
Local Definition qrename r (q : qterm) : qterm := (rename r (qraw q), rename r (qcode q)).
Local Definition qinst (σ : nat -> qterm) (q : qterm) : qterm :=
  (inst (fun x => qraw (σ x)) (qraw q), inst (fun x => qcode (σ x)) (qcode q)).
Local Definition qvar n : qterm := (cvar n, cvar n).
Local Definition qfree x : qterm := (cfree x, cfree x).
Local Definition qglobal x : qterm := (cglobal x, cglobal x).
Local Definition qhead (q : qterm) (i : nat) := match i with 0 => q | S i => qvar i end.
Local Definition qup (σ : nat -> qterm) (i : nat) := match i with 0 => qvar 0 | S i => qrename S (σ i) end.
Local Definition qbeta a b := qinst (qhead b) a.
Local Definition qapp (a b : qterm) : qterm := (rapp (qraw a) (qraw b), capp (qcode a) (qcode b)).
Local Definition qpunit : qterm := (ty_unit, ty_unit).
Local Definition qpbool b : qterm := (ty_bool b, ty_bool b).
Local Definition qprod (a b : qterm) : qterm := (ty_prod (qraw a) (qraw b), ty_prod (qcode a) (qcode b)).
Local Definition qsum l (a b : qterm) : qterm := (ty_sum l (qraw a) (qraw b), ty_sum l (qcode a) (qcode b)).
Local Definition qpi l (a b : qterm) : qterm := (ty_pi l (qraw a) (qraw b), ty_pi l (qcode a) (qcode b)).
Local Definition qunit : qterm := (runit, runit).
Local Definition qlit b : qterm := (cbit b, cbit b).
Local Definition qabs l a (b : qterm) : qterm := (rabs l a (qraw b), clam (qcode b)).
Local Definition qlet (a b : qterm) : qterm := (rlet (qraw a) (qraw b), capp (clam (qcode b)) (qcode a)).
Local Definition qif l (a b c : qterm) : qterm := (rif l (qraw a) (qraw b) (qraw c), cif (qcode a) (qcode b) (qcode c)).
Local Definition qpair (a b : qterm) : qterm := (cpair (qraw a) (qraw b), cpair (qcode a) (qcode b)).
Local Definition qproj b (a : qterm) : qterm := (cproj b (qraw a), cproj b (qcode a)).
Local Definition qinj l b a (e : qterm) : qterm := (rinj l b a (qraw e), cinj b (qcode e)).
Local Definition qcase l (a b c : qterm) : qterm :=
  (rcase l (qraw a) (qraw b) (qraw c), ccase (qcode a) (clam (qcode b)) (clam (qcode c))).
Local Definition qfold x (e : qterm) : qterm := (rfold x (qraw e), qcode e).
Local Definition qunfold x (e : qterm) : qterm := (runfold x (qraw e), qcode e).
Local Definition qsec (e : qterm) : qterm := (rsec (qraw e), qcode e).
Local Definition qtape (e : qterm) : qterm := (rtape (qraw e), qcode e).
Local Definition qmux (a b c : qterm) : qterm := (rmux (qraw a) (qraw b) (qraw c), cif (qcode a) (qcode b) (qcode c)).
Local Definition qblit b : qterm := (rblit b, cbit b).
Local Definition qbinj b a (e : qterm) : qterm := (rbinj b a (qraw e), cinj b (qcode e)).
Local Definition qchoice b (a c : qterm) := qif true (qblit b) a c.

Local Lemma coherent_enclose env e : lexical_env env -> coherent (qenclose env e).
Proof. apply forget_quote. Qed.

Local Lemma coherence_inj a b : coherent a -> coherent b -> qraw a = qraw b -> a = b.
Proof. unfold coherent. destruct a as [ar ac], b as [br bc]. cbn. congruence. Qed.

Local Lemma qhead_projections a :
  (forall i, qraw (qhead a i) = head_sub (qraw a) i) /\
  (forall i, qcode (qhead a i) = head_sub (qcode a) i).
Proof. split; now intros [|i]. Qed.

Local Lemma qenclose_beta env x t v :
  qbeta (qenclose (bind_code env x) t) (qenclose env v) = qenclose env (subst x v t).
Proof.
  unfold qbeta, qinst, qenclose. cbn [qraw qcode fst snd].
  f_equal.
  - rewrite <- beta_quote. apply inst_ext. now intros [|i].
  - rewrite <- beta_encode. apply inst_ext. now intros [|i].
Qed.

Local Lemma qenclose_open env x y t : String.length y > max_name t ->
  qenclose (open_code env y) (subst x (EFVar y) t) = qenclose (bind_code env x) t.
Proof. intros Hy. unfold qenclose. f_equal; [now apply quote_open|now apply encode_open]. Qed.

Local Lemma coherent_qvar i : coherent (qvar i).
Proof. reflexivity. Qed.

Local Definition qctx := nat -> option (bool * code_expr).
Local Definition empty_qctx : qctx := fun _ => None.
Local Definition push_qctx (Γ : qctx) l A : qctx :=
  fun i => match i with
  | 0 => Some (l, rename S A)
  | S i => option_map (fun '(l, T) => (l, rename S T)) (Γ i)
  end.
Local Definition weak_label l l' := implb l l' = true.

Inductive qotval : code_expr -> Prop :=
| QOTUnit : qotval ty_unit
| QOTBool : qotval (ty_bool true)
| QOTProd a b : qotval a -> qotval b -> qotval (ty_prod a b)
| QOTSum a b : qotval a -> qotval b -> qotval (ty_sum true a b).

Inductive qovalty : qterm -> code_expr -> Prop :=
| QOVUnit : qovalty qunit ty_unit
| QOVBool b : qovalty (qblit b) (ty_bool true)
| QOVProd a b A B : qovalty a A -> qovalty b B -> qovalty (qpair a b) (ty_prod A B)
| QOVSum (b : bool) e A B : qovalty e (if b then A else B) -> qotval (if b then B else A) ->
    qovalty (qbinj b (ty_sum true A B) e) (ty_sum true A B).

Local Definition feed B v := inst (head_sub v) B.
Local Definition left_branch (b : bool) (B : code_expr) :=
  inst (fun i => match i with 0 => cinj b (cvar 0) | S i => cvar (S i) end) B.

Section QuotedTyping.
Context (Σ : gctx).
Local Notation conv := (code_conv (coded_globals Σ)).

Inductive qtyping : qctx -> qterm -> bool -> code_expr -> Prop :=
| QTVar Γ i l A : Γ i = Some (l, A) -> qtyping Γ (qvar i) l A
| QTUnit Γ : qtyping Γ qunit false ty_unit
| QTLit Γ b : qtyping Γ (qlit b) false (ty_bool false)
| QTFun Γ x l τ e : Σ !! x = Some (DFun (l, τ) e) -> qtyping Γ (qglobal x) l (encode cfree τ)
| QTAbs Γ a e l m A B :
    qtyping (push_qctx Γ m A) e l B -> qtyping Γ (qabs m a e) l (ty_pi m A B)
| QTLet Γ a e l m A B :
    qtyping Γ a l A -> qtyping (push_qctx Γ l A) e m B ->
    qtyping Γ (qlet a e) (orb l m) (feed B (qcode a))
| QTApp Γ e a l m A B :
    qtyping Γ e l (ty_pi m A B) -> qtyping Γ a m A ->
    qtyping Γ (qapp e a) l (feed B (qcode a))
| QTPair Γ a b l m A B :
    qtyping Γ a l A -> qtyping Γ b m B -> qtyping Γ (qpair a b) (orb l m) (ty_prod A B)
| QTProj Γ b a l A B :
    qtyping Γ a l (ty_prod A B) -> qtyping Γ (qproj b a) l (if b then A else B)
| QTPubInj Γ (b : bool) ann v l A B :
    qtyping Γ v l (if b then A else B) -> qtyping Γ (qinj false b ann v) l (ty_sum false A B)
| QTIfDep Γ c a b l m B :
    qtyping Γ c false (ty_bool false) -> qtyping Γ a l (feed B (cbit true)) ->
    qtyping Γ b m (feed B (cbit false)) -> qtyping Γ (qif false c a b) (orb l m) (feed B (qcode c))
| QTIf Γ c a b n l m B :
    qtyping Γ c n (ty_bool false) -> qtyping Γ a l B -> qtyping Γ b m B ->
    qtyping Γ (qif false c a b) (orb (orb n l) m) B
| QTCaseDep Γ c a b l m A B R :
    qtyping Γ c false (ty_sum false A B) ->
    qtyping (push_qctx Γ false A) a l (left_branch true R) ->
    qtyping (push_qctx Γ false B) b m (left_branch false R) ->
    qtyping Γ (qcase false c a b) (orb l m) (feed R (qcode c))
| QTCase Γ c a b n l m A B R :
    qtyping Γ c n (ty_sum false A B) ->
    qtyping (push_qctx Γ n A) a l (rename S R) -> qtyping (push_qctx Γ n B) b m (rename S R) ->
    qtyping Γ (qcase false c a b) (orb (orb n l) m) R
| QTFold Γ x e l τ : Σ !! x = Some (DADT τ) ->
    qtyping Γ e l (encode cfree τ) -> qtyping Γ (qfold x e) l (cglobal x)
| QTUnfold Γ x e l τ : Σ !! x = Some (DADT τ) ->
    qtyping Γ e l (cglobal x) -> qtyping Γ (qunfold x e) l (encode cfree τ)
| QTSec Γ e l : qtyping Γ e l (ty_bool false) -> qtyping Γ (qsec e) l (ty_bool true)
| QTMux Γ c a b A :
    qtyping Γ c false (ty_bool true) -> qtyping Γ a false A -> qtyping Γ b false A ->
    obliv_convert Σ A -> qtyping Γ (qmux c a b) false A
| QTOInj Γ (b : bool) ann v A B :
    qkinding Γ ann -> conv (qcode ann) (ty_sum true A B) -> qtyping Γ v false (if b then A else B) ->
    qtyping Γ (qinj true b (qraw ann) v) false (ty_sum true A B)
| QTOIf Γ c a b l m A :
    qtyping Γ c false (ty_bool true) -> qtyping Γ a l A -> qtyping Γ b m A ->
    qtyping Γ (qif true c a b) true A
| QTOCase Γ c a b l m A B R :
    qtyping Γ c false (ty_sum true A B) ->
    qtyping (push_qctx Γ false A) a l (rename S R) -> qtyping (push_qctx Γ false B) b m (rename S R) ->
    qtyping Γ (qcase true c a b) true R
| QTTape Γ e l A : qtyping Γ e l A -> obliv_convert Σ A -> qtyping Γ (qtape e) false A
| QTBoxLit Γ b : qtyping Γ (qblit b) false (ty_bool true)
| QTBoxInj Γ b a v : qovalty (qbinj b a v) a -> qtyping Γ (qbinj b a v) false a
| QTCast Γ e l m A B : qtyping Γ e l A -> conv A B -> weak_label l m -> qtyping Γ e m B

with qkinding : qctx -> qterm -> Prop :=
| QKUnit Γ : qkinding Γ qpunit
| QKBool Γ : qkinding Γ (qpbool true)
| QKProd Γ a b : qkinding Γ a -> qkinding Γ b -> qkinding Γ (qprod a b)
| QKSum Γ a b : qkinding Γ a -> qkinding Γ b -> qkinding Γ (qsum true a b)
| QKGlobal Γ X z τ body arg : Σ !! X = Some (DOADT z τ body) -> qtyping Γ arg false (encode cfree τ) ->
    qkinding Γ (qapp (qglobal X) arg)
| QKIf Γ c a b : qtyping Γ c false (ty_bool false) -> qkinding Γ a -> qkinding Γ b -> qkinding Γ (qif false c a b)
| QKCase Γ c a b A B : qtyping Γ c false (ty_sum false A B) ->
    qkinding (push_qctx Γ false A) a -> qkinding (push_qctx Γ false B) b -> qkinding Γ (qcase false c a b)
| QKLet Γ a b A : qtyping Γ a false A -> qkinding (push_qctx Γ false A) b -> qkinding Γ (qlet a b).

Scheme qtyping_mut := Induction for qtyping Sort Prop
  with qkinding_mut := Induction for qkinding Sort Prop.
Combined Scheme qtyping_both from qtyping_mut, qkinding_mut.

Local Hint Constructors qtyping qkinding qovalty qotval : qt.

Local Lemma qkind_type Γ t : qkinding Γ t -> obliv_code Σ (qcode t).
Proof. induction 1; cbn; eauto using obliv_code. Qed.

Local Lemma qkind_convert Γ t : qkinding Γ t -> obliv_convert Σ (qcode t).
Proof. intros; exists (qcode t); eauto using qkind_type, code_conv_refl. Qed.

Local Lemma forget_clam b : forget (clam b) = clam (forget b).
Proof. reflexivity. Qed.
Local Hint Rewrite forget_clam : qforget.

Local Ltac qnodes :=
  cbn [qraw qcode fst snd qvar qfree qglobal qapp qpunit qpbool qprod qsum qpi qunit qlit qabs
       qlet qif qpair qproj qinj qcase qfold qunfold qsec qtape qmux qblit qbinj qchoice].

Local Lemma qovalty_coherent e A : qovalty e A -> coherent e.
Proof.
  induction 1; unfold coherent in *; qnodes; autorewrite with qforget; congruence.
Qed.

Local Lemma qtyping_coherent :
  (forall Γ e l A, qtyping Γ e l A -> coherent e) /\
  (forall Γ a, qkinding Γ a -> coherent a).
Proof.
  apply qtyping_both; intros; try solve [eapply qovalty_coherent; eassumption];
    unfold coherent in *; qnodes; autorewrite with qforget;
    try reflexivity;
    repeat match goal with H : forget (qraw _) = qcode _ |- _ => rewrite H end;
    try reflexivity.
Qed.
End QuotedTyping.
Local Hint Constructors qtyping qkinding qovalty qotval : qt.

(* Renaming and substitution act on the runtime and computational components together. *)
Local Lemma qrename_app r a b : qrename r (qapp a b) = qapp (qrename r a) (qrename r b).
Proof. reflexivity. Qed.
Local Lemma qrename_prod r a b : qrename r (qprod a b) = qprod (qrename r a) (qrename r b).
Proof. reflexivity. Qed.
Local Lemma qrename_sum r l a b : qrename r (qsum l a b) = qsum l (qrename r a) (qrename r b).
Proof. reflexivity. Qed.
Local Lemma qrename_pi r l a b : qrename r (qpi l a b) = qpi l (qrename r a) (qrename (up_ren r) b).
Proof. reflexivity. Qed.
Local Lemma qrename_abs r l a b : qrename r (qabs l a b) = qabs l (rename r a) (qrename (up_ren r) b).
Proof. reflexivity. Qed.
Local Lemma qrename_let r a b : qrename r (qlet a b) = qlet (qrename r a) (qrename (up_ren r) b).
Proof. reflexivity. Qed.
Local Lemma qrename_if r l a b c : qrename r (qif l a b c) = qif l (qrename r a) (qrename r b) (qrename r c).
Proof. reflexivity. Qed.
Local Lemma qrename_pair r a b : qrename r (qpair a b) = qpair (qrename r a) (qrename r b).
Proof. reflexivity. Qed.
Local Lemma qrename_proj r l a : qrename r (qproj l a) = qproj l (qrename r a).
Proof. reflexivity. Qed.
Local Lemma qrename_inj r l k a b : qrename r (qinj l k a b) = qinj l k (rename r a) (qrename r b).
Proof. reflexivity. Qed.
Local Lemma qrename_case r l a b c : qrename r (qcase l a b c) = qcase l (qrename r a) (qrename (up_ren r) b) (qrename (up_ren r) c).
Proof. reflexivity. Qed.
Local Lemma qrename_fold r x a : qrename r (qfold x a) = qfold x (qrename r a).
Proof. reflexivity. Qed.
Local Lemma qrename_unfold r x a : qrename r (qunfold x a) = qunfold x (qrename r a).
Proof. reflexivity. Qed.
Local Lemma qrename_sec r a : qrename r (qsec a) = qsec (qrename r a).
Proof. reflexivity. Qed.
Local Lemma qrename_tape r a : qrename r (qtape a) = qtape (qrename r a).
Proof. reflexivity. Qed.
Local Lemma qrename_mux r a b c : qrename r (qmux a b c) = qmux (qrename r a) (qrename r b) (qrename r c).
Proof. reflexivity. Qed.
Local Lemma qrename_binj r l a b : qrename r (qbinj l a b) = qbinj l (rename r a) (qrename r b).
Proof. reflexivity. Qed.
Local Hint Rewrite qrename_app qrename_prod qrename_sum qrename_pi qrename_abs qrename_let qrename_if qrename_pair qrename_proj qrename_inj qrename_case qrename_fold qrename_unfold qrename_sec qrename_tape qrename_mux qrename_binj : qrename.

Local Lemma qinst_under σ e : qinst (qup σ) e =
  (inst (up_sub (fun i => qraw (σ i))) (qraw e), inst (up_sub (fun i => qcode (σ i))) (qcode e)).
Proof. unfold qinst. f_equal; apply inst_ext; now intros [|i]. Qed.

Local Lemma qinst_app r a b : qinst r (qapp a b) = qapp (qinst r a) (qinst r b).
Proof. reflexivity. Qed.
Local Lemma qinst_prod r a b : qinst r (qprod a b) = qprod (qinst r a) (qinst r b).
Proof. reflexivity. Qed.
Local Lemma qinst_sum r l a b : qinst r (qsum l a b) = qsum l (qinst r a) (qinst r b).
Proof. reflexivity. Qed.
Local Lemma qinst_pi r l a b : qinst r (qpi l a b) = qpi l (qinst r a) (qinst (qup r) b).
Proof. now rewrite !qinst_under. Qed.
Local Lemma qinst_abs r l a b : qinst r (qabs l a b) = qabs l (inst (fun i => qraw (r i)) a) (qinst (qup r) b).
Proof. now rewrite !qinst_under. Qed.
Local Lemma qinst_let r a b : qinst r (qlet a b) = qlet (qinst r a) (qinst (qup r) b).
Proof. now rewrite !qinst_under. Qed.
Local Lemma qinst_if r l a b c : qinst r (qif l a b c) = qif l (qinst r a) (qinst r b) (qinst r c).
Proof. reflexivity. Qed.
Local Lemma qinst_pair r a b : qinst r (qpair a b) = qpair (qinst r a) (qinst r b).
Proof. reflexivity. Qed.
Local Lemma qinst_proj r l a : qinst r (qproj l a) = qproj l (qinst r a).
Proof. reflexivity. Qed.
Local Lemma qinst_inj r l k a b : qinst r (qinj l k a b) = qinj l k (inst (fun i => qraw (r i)) a) (qinst r b).
Proof. reflexivity. Qed.
Local Lemma qinst_case r l a b c : qinst r (qcase l a b c) = qcase l (qinst r a) (qinst (qup r) b) (qinst (qup r) c).
Proof. now rewrite !qinst_under. Qed.
Local Lemma qinst_fold r x a : qinst r (qfold x a) = qfold x (qinst r a).
Proof. reflexivity. Qed.
Local Lemma qinst_unfold r x a : qinst r (qunfold x a) = qunfold x (qinst r a).
Proof. reflexivity. Qed.
Local Lemma qinst_sec r a : qinst r (qsec a) = qsec (qinst r a).
Proof. reflexivity. Qed.
Local Lemma qinst_tape r a : qinst r (qtape a) = qtape (qinst r a).
Proof. reflexivity. Qed.
Local Lemma qinst_mux r a b c : qinst r (qmux a b c) = qmux (qinst r a) (qinst r b) (qinst r c).
Proof. reflexivity. Qed.
Local Lemma qinst_binj r l a b : qinst r (qbinj l a b) = qbinj l (inst (fun i => qraw (r i)) a) (qinst r b).
Proof. reflexivity. Qed.
Local Hint Rewrite qinst_app qinst_prod qinst_sum qinst_pi qinst_abs qinst_let qinst_if qinst_pair qinst_proj qinst_inj qinst_case qinst_fold qinst_unfold qinst_sec qinst_tape qinst_mux qinst_binj : qinst.

Local Lemma closed_qotval A : qotval A -> code_closed 0 A.
Proof. induction 1; cbn; tauto. Qed.

Local Lemma closed_qovalty q A : qovalty q A ->
  qotval A /\ code_closed 0 (qraw q) /\ code_closed 0 (qcode q).
Proof.
  induction 1; cbn; try (repeat split; constructor).
  - intuition eauto with qt.
  - destruct b; cbn in *; destruct IHqovalty as [H1 [H2 H3]];
      pose proof (closed_qotval _ H0); repeat split; eauto using closed_qotval with qt.
Qed.

Local Lemma qovalty_rename r q A : qovalty q A -> qrename r q = q /\ rename r A = A.
Proof.
  intros H. apply closed_qovalty in H as [H0 [H1 H2]].
  split.
  - unfold qrename. destruct q; cbn in *; f_equal; apply (rename_closed 0); eauto; lia.
  - apply (rename_closed 0); eauto using closed_qotval; lia.
Qed.

Local Lemma qovalty_inst σ q A : qovalty q A -> qinst σ q = q /\ inst (fun i => qcode (σ i)) A = A.
Proof.
  intros H. apply closed_qovalty in H as [H0 [H1 H2]].
  split.
  - unfold qinst. destruct q; cbn in *; f_equal; apply (inst_closed 0); eauto; lia.
  - apply (inst_closed 0); eauto using closed_qotval; lia.
Qed.

Local Lemma qrename_var r i : qrename r (qvar i) = qvar (r i).
Proof. reflexivity. Qed.
Local Lemma qinst_var σ i : qinst σ (qvar i) = σ i.
Proof. change ((fst (σ i), snd (σ i)) = σ i). destruct (σ i); reflexivity. Qed.
Local Hint Rewrite qrename_var : qrename.
Local Hint Rewrite qinst_var : qinst.

Local Lemma rename_as_inst r t : rename r t = inst (fun i => cvar (r i)) t.
Proof.
  induction t in r |- *; cbn; f_equal; auto.
  rewrite IHt. apply inst_ext. now intros [|i].
Qed.

Local Lemma obliv_convert_inst Σ A σ : obliv_convert Σ A -> obliv_convert Σ (inst σ A).
Proof.
  intros [C [Hc HC]]. exists (inst σ C); split; [now apply obliv_inst|].
  apply code_conv_map with (f := inst σ); [|assumption].
  intros; apply par_inst; eauto using globals_closing, code_par.
Qed.

Local Lemma obliv_convert_rename Σ A r : obliv_convert Σ A -> obliv_convert Σ (rename r A).
Proof. rewrite rename_as_inst. apply obliv_convert_inst. Qed.

Local Lemma rename_feed r B v : rename r (feed B v) = feed (rename (up_ren r) B) (rename r v).
Proof. apply rename_beta. Qed.
Local Lemma inst_feed σ B v : inst σ (feed B v) = feed (inst (up_sub σ) B) (inst σ v).
Proof. apply inst_beta. Qed.

Local Lemma shift_shift r t : rename (up_ren r) (rename S t) = rename S (rename r t).
Proof. now repeat rewrite rename_rename. Qed.

Local Lemma shift_subst σ t : inst (up_sub σ) (rename S t) = rename S (inst σ t).
Proof. now rewrite inst_rename, rename_inst. Qed.

Local Lemma rename_left_branch r b t :
  rename (up_ren r) (left_branch b t) = left_branch b (rename (up_ren r) t).
Proof.
  unfold left_branch. rewrite rename_inst, inst_rename. apply inst_ext. now intros [|i].
Qed.

Local Lemma inst_left_branch σ b t :
  inst (up_sub σ) (left_branch b t) = left_branch b (inst (up_sub σ) t).
Proof.
  unfold left_branch. rewrite !inst_inst. apply inst_ext. intros [|i]; cbn; [reflexivity|].
  now rewrite inst_rename, <- rename_as_inst.
Qed.

Local Lemma feed_shift σ v : feed (rename S σ) v = σ.
Proof. unfold feed. now rewrite inst_rename, inst_id. Qed.

Local Lemma feed_case b R v : feed (left_branch b R) v = feed R (cinj b v).
Proof. unfold feed, left_branch. rewrite inst_inst. apply inst_ext. now intros [|i]. Qed.

Local Lemma rename_ty_unit σ  : rename σ (ty_unit ) = ty_unit.
Proof. reflexivity. Qed.
Local Lemma rename_ty_bool σ b : rename σ (ty_bool b) = ty_bool b.
Proof. reflexivity. Qed.
Local Lemma rename_ty_pi σ l A B : rename σ (ty_pi l A B) = ty_pi l (rename σ A) (rename (up_ren σ) B).
Proof. reflexivity. Qed.
Local Lemma rename_ty_sum σ l A B : rename σ (ty_sum l A B) = ty_sum l (rename σ A) (rename σ B).
Proof. reflexivity. Qed.
Local Lemma rename_ty_prod σ A B : rename σ (ty_prod A B) = ty_prod (rename σ A) (rename σ B).
Proof. reflexivity. Qed.
Local Lemma qrename_qglobal σ x : qrename σ (qglobal x) = qglobal x.
Proof. reflexivity. Qed.
Local Lemma qrename_qlit σ b : qrename σ (qlit b) = qlit b.
Proof. reflexivity. Qed.
Local Lemma qrename_qblit σ b : qrename σ (qblit b) = qblit b.
Proof. reflexivity. Qed.
Local Lemma qrename_qunit σ  : qrename σ (qunit ) = qunit .
Proof. reflexivity. Qed.
Local Lemma qrename_qpunit σ  : qrename σ (qpunit ) = qpunit .
Proof. reflexivity. Qed.
Local Lemma qrename_qpbool σ b : qrename σ (qpbool b) = qpbool b.
Proof. reflexivity. Qed.
Local Hint Rewrite rename_ty_unit rename_ty_bool rename_ty_pi rename_ty_sum rename_ty_prod qrename_qglobal qrename_qlit qrename_qblit qrename_qunit qrename_qpunit qrename_qpbool rename_feed rename_left_branch : qrename.
Local Lemma inst_ty_unit σ  : inst σ (ty_unit ) = ty_unit.
Proof. reflexivity. Qed.
Local Lemma inst_ty_bool σ b : inst σ (ty_bool b) = ty_bool b.
Proof. reflexivity. Qed.
Local Lemma inst_ty_pi σ l A B : inst σ (ty_pi l A B) = ty_pi l (inst σ A) (inst (up_sub σ) B).
Proof. reflexivity. Qed.
Local Lemma inst_ty_sum σ l A B : inst σ (ty_sum l A B) = ty_sum l (inst σ A) (inst σ B).
Proof. reflexivity. Qed.
Local Lemma inst_ty_prod σ A B : inst σ (ty_prod A B) = ty_prod (inst σ A) (inst σ B).
Proof. reflexivity. Qed.
Local Lemma qinst_qglobal σ x : qinst σ (qglobal x) = qglobal x.
Proof. reflexivity. Qed.
Local Lemma qinst_qlit σ b : qinst σ (qlit b) = qlit b.
Proof. reflexivity. Qed.
Local Lemma qinst_qblit σ b : qinst σ (qblit b) = qblit b.
Proof. reflexivity. Qed.
Local Lemma qinst_qunit σ  : qinst σ (qunit ) = qunit .
Proof. reflexivity. Qed.
Local Lemma qinst_qpunit σ  : qinst σ (qpunit ) = qpunit .
Proof. reflexivity. Qed.
Local Lemma qinst_qpbool σ b : qinst σ (qpbool b) = qpbool b.
Proof. reflexivity. Qed.
Local Hint Rewrite inst_ty_unit inst_ty_bool inst_ty_pi inst_ty_sum inst_ty_prod qinst_qglobal qinst_qlit qinst_qblit qinst_qunit qinst_qpunit qinst_qpbool inst_feed inst_left_branch : qinst.

Local Lemma conv_reindex Σ r a b : code_conv (coded_globals Σ) a b ->
  code_conv (coded_globals Σ) (rename r a) (rename r b).
Proof. apply code_conv_map. intros; eauto using par_rename, globals_closing. Qed.

Local Lemma conv_substitution Σ σ a b : code_conv (coded_globals Σ) a b ->
  code_conv (coded_globals Σ) (inst σ a) (inst σ b).
Proof. apply code_conv_map. intros; eauto using par_inst, globals_closing, code_par. Qed.

Local Definition ren_qctx (Γ Δ : qctx) r :=
  forall i l A, Γ i = Some (l, A) -> Δ (r i) = Some (l, rename r A).

Local Lemma ren_push_qctx Γ Δ r l A : ren_qctx Γ Δ r ->
  ren_qctx (push_qctx Γ l A) (push_qctx Δ l (rename r A)) (up_ren r).
Proof.
  intros H [|i] m B Hr; cbn [push_qctx up_ren] in *.
  - injection Hr as <- <-. now rewrite shift_shift.
  - destruct (Γ i) as [[n T]|] eqn:E; [|discriminate].
    injection Hr as <- <-. rewrite (H _ _ _ E). cbn. now rewrite shift_shift.
Qed.

Section QuotedSubstitution.
Context (Σ : gctx).
Local Notation conv := (code_conv (coded_globals Σ)).

Local Lemma qt_rename :
  (forall Γ e l A, qtyping Σ Γ e l A -> forall Δ r, ren_qctx Γ Δ r -> qtyping Σ Δ (qrename r e) l (rename r A)) /\
  (forall Γ e, qkinding Σ Γ e -> forall Δ r, ren_qctx Γ Δ r -> qkinding Σ Δ (qrename r e)).
Proof.
  apply (qtyping_both Σ); intros.
  all: repeat match goal with
  | HR : ren_qctx ?G ?D ?s, H : forall G' r, ren_qctx ?G G' r -> _ |- _ =>
    let HH := fresh in pose proof (H D s HR) as HH; clear H
  | HR : ren_qctx ?G ?D ?s, H : forall G' r, ren_qctx (push_qctx ?G ?l ?A) G' r -> _ |- _ =>
    let HH := fresh in pose proof (H (push_qctx D l (rename s A)) (up_ren s) (ren_push_qctx _ _ _ _ _ HR)) as HH; clear H
  end.
  all: autorewrite with qrename in *; try rewrite shift_shift in *.
  all: try match goal with H : context [rename ?r (encode cfree ?τ)] |- _ =>
    rewrite (rename_closed 0 (encode cfree τ) r) in * by (try lia; apply encode_closing; intros; constructor)
  end.
  all: try match goal with |- context [rename ?r (encode cfree ?τ)] =>
    rewrite (rename_closed 0 (encode cfree τ) r) in * by (try lia; apply encode_closing; intros; constructor)
  end.
  all: try match goal with |- context [rename ?r (cglobal ?x)] => change (rename r (cglobal x)) with (cglobal x) in * end.
  all: try solve [eauto 6 using ren_push_qctx, obliv_convert_rename, conv_reindex with qt].
  all: try solve [eapply QTApp; eassumption].
  all: try solve [destruct b; [eapply (QTProj Σ Δ true (qrename r a) l (rename r A) (rename r B)) | eapply (QTProj Σ Δ false (qrename r a) l (rename r A) (rename r B))]; eassumption].
  all: try solve [eapply QTIfDep; eassumption].
  all: try solve [eapply QTCaseDep; eassumption].
  all: try solve [eapply QTCase; eassumption].
  all: try solve [eapply QTOCase; eassumption].
  all: try solve [eapply QKCase; eassumption].
  all: try solve [destruct b; eauto 6 using ren_push_qctx, obliv_convert_rename, conv_reindex with qt].
  all: try solve [eapply QTOInj with (ann := qrename r ann); try eassumption;
    try solve [change (code_conv (coded_globals Σ) (rename r (qcode ann)) (rename r (ty_sum true A B))); eapply conv_reindex; eassumption]; destruct b; eassumption].
  all: try match goal with H : qovalty _ _ |- _ =>
    destruct (qovalty_rename r _ _ H) as [E E']; rewrite <- qrename_binj; rewrite E, E'; eauto with qt end.
  all: try solve [eapply QTCast; [eassumption|eapply conv_reindex; eassumption|assumption]].
Qed.

Local Definition sub_qctx (Γ Δ : qctx) (σ : nat -> qterm) :=
  forall i l A, Γ i = Some (l, A) -> qtyping Σ Δ (σ i) l (inst (fun j => qcode (σ j)) A).

Local Lemma qcode_up_inst σ T : inst (fun i => qcode (qup σ i)) T =
  inst (up_sub (fun i => qcode (σ i))) T.
Proof. apply inst_ext. now intros [|i]. Qed.

Local Lemma sub_push_qctx Γ Δ σ l A : sub_qctx Γ Δ σ ->
  sub_qctx (push_qctx Γ l A) (push_qctx Δ l (inst (fun j => qcode (σ j)) A)) (qup σ).
Proof.
  intros H [|i] m B Hr.
  - cbn [push_qctx] in Hr. injection Hr as <- <-.
    change (qtyping Σ (push_qctx Δ l (inst (fun j => qcode (σ j)) A)) (qvar 0) l
      (inst (fun j => qcode (qup σ j)) (rename S A))).
    rewrite qcode_up_inst, shift_subst. now constructor.
  - cbn [push_qctx] in Hr. destruct (Γ i) as [[n T]|] eqn:E; [|discriminate].
    injection Hr as <- <-.
    change (qtyping Σ (push_qctx Δ l (inst (fun j => qcode (σ j)) A)) (qrename S (σ i)) n
      (inst (fun j => qcode (qup σ j)) (rename S T))).
    rewrite qcode_up_inst, shift_subst. apply (proj1 qt_rename Δ _ _ _ (H _ _ _ E)).
    intros j lab τ Hj. cbn. now rewrite Hj.
Qed.

Local Lemma qt_subst :
  (forall Γ e l A, qtyping Σ Γ e l A -> forall Δ σ, sub_qctx Γ Δ σ -> qtyping Σ Δ (qinst σ e) l (inst (fun j => qcode (σ j)) A)) /\
  (forall Γ e, qkinding Σ Γ e -> forall Δ σ, sub_qctx Γ Δ σ -> qkinding Σ Δ (qinst σ e)).
Proof.
  apply (qtyping_both Σ); intros.
  all: repeat match goal with
  | HR : sub_qctx ?G ?D ?s, H : forall G' r, sub_qctx ?G G' r -> _ |- _ =>
    let HH := fresh in pose proof (H D s HR) as HH; clear H
  | HR : sub_qctx ?G ?D ?s, H : forall G' r, sub_qctx (push_qctx ?G ?l ?A) G' r -> _ |- _ =>
    let HH := fresh in pose proof (H (push_qctx D l (inst (fun j => qcode (s j)) A)) (qup s) (sub_push_qctx _ _ _ _ _ HR)) as HH; clear H
  end.
  all: autorewrite with qinst in *; rewrite ?qcode_up_inst, ?inst_left_branch, ?shift_subst in *.
  all: try match goal with H : sub_qctx _ _ _ |- _ => solve [eapply H; eassumption] end.
  all: try match goal with H : context [inst ?σ (encode cfree ?τ)] |- _ =>
    rewrite (inst_closed 0 (encode cfree τ) σ) in * by (try lia; apply encode_closing; intros; constructor)
  end.
  all: try match goal with |- context [inst ?σ (encode cfree ?τ)] =>
    rewrite (inst_closed 0 (encode cfree τ) σ) in * by (try lia; apply encode_closing; intros; constructor)
  end.
  all: try match goal with |- context [inst ?σ (cglobal ?x)] => change (inst σ (cglobal x)) with (cglobal x) in * end.
  all: try solve [eauto 6 using sub_push_qctx, obliv_convert_inst, conv_substitution with qt].
  all: try solve [eapply QTApp; eassumption].
  all: try solve [destruct b; [eapply (QTProj Σ Δ true (qinst σ a) l (inst (fun i => qcode (σ i)) A) (inst (fun i => qcode (σ i)) B)) | eapply (QTProj Σ Δ false (qinst σ a) l (inst (fun i => qcode (σ i)) A) (inst (fun i => qcode (σ i)) B))]; eassumption].
  all: try solve [eapply QTIfDep; eassumption].
  all: try solve [eapply QTCaseDep; eassumption].
  all: try solve [eapply QTCase; eassumption].
  all: try solve [eapply QTOCase; eassumption].
  all: try solve [eapply QKCase; eassumption].
  all: try solve [destruct b; eauto 6 using sub_push_qctx, obliv_convert_inst, conv_substitution with qt].
  all: try solve [eapply QTOInj with (ann := qinst σ ann); try eassumption;
    try solve [change (code_conv (coded_globals Σ) (inst (fun i => qcode (σ i)) (qcode ann)) (inst (fun i => qcode (σ i)) (ty_sum true A B))); eapply conv_substitution; eassumption]; destruct b; eassumption].
  all: try match goal with H : qovalty _ _ |- _ =>
    destruct (qovalty_inst σ _ _ H) as [E E']; rewrite <- qinst_binj; rewrite E, E'; eauto with qt end.
  all: try solve [eapply QTCast; [eassumption|eapply conv_substitution; eassumption|assumption]].
Qed.

Local Lemma qcode_head_inst a B : inst (fun j => qcode (qhead a j)) B = feed B (qcode a).
Proof. apply inst_ext. now intros [|i]. Qed.

Local Lemma qt_beta Γ body a l m A B :
  qtyping Σ (push_qctx Γ m A) body l B -> qtyping Σ Γ a m A ->
  qtyping Σ Γ (qbeta body a) l (feed B (qcode a)).
Proof.
  intros H Harg. unfold qbeta, feed.
  replace (inst (head_sub (qcode a)) B) with (inst (fun j => qcode (qhead a j)) B)
    by (apply inst_ext; now intros [|j]).
  apply (proj1 qt_subst _ _ _ _ H).
  intros [|i] n T Hlookup; cbn [push_qctx] in Hlookup.
  - injection Hlookup as <- <-. cbn [qhead].
    rewrite qcode_head_inst.
    now rewrite feed_shift.
  - destruct (Γ i) as [[lab R]|] eqn:E; [|discriminate].
    injection Hlookup as <- <-. cbn [qhead].
    rewrite qcode_head_inst.
    rewrite feed_shift. now constructor.
Qed.

Local Lemma qk_beta Γ body a A :
  qkinding Σ (push_qctx Γ false A) body -> qtyping Σ Γ a false A ->
  qkinding Σ Γ (qbeta body a).
Proof.
  intros H Ha. unfold qbeta. apply (proj2 qt_subst _ _ H).
  intros [|i] n T Hlookup; cbn [push_qctx] in Hlookup.
  - injection Hlookup as <- <-.
    rewrite qcode_head_inst. now rewrite feed_shift.
  - destruct (Γ i) as [[lab R]|] eqn:E; [|discriminate].
    injection Hlookup as <- <-.
    rewrite qcode_head_inst. rewrite feed_shift. now constructor.
Qed.
End QuotedSubstitution.

(* The name relation is updated separately for the two branches of a case. *)
Local Definition bind_observation (R : atom -> atom -> Prop) (x y z w : atom) :=
  (z = x /\ w = y) \/ (z <> x /\ w <> y /\ R z w).

Local Fixpoint observes (secret : bool) (R : atom -> atom -> Prop) (a b : expr) {struct a} : Prop :=
  match a, b with
  | EFVar x, EFVar y => R x y
  | EGVar x, EGVar y => x = y
  | EUnitT, EUnitT => True
  | EBool l, EBool l' => l = l'
  | EProd a1 a2, EProd b1 b2 => observes secret R a1 b1 /\ observes secret R a2 b2
  | ESum l a1 a2, ESum l' b1 b2 => l = l' /\ observes secret R a1 b1 /\ observes secret R a2 b2
  | EPi x l a1 a2, EPi y l' b1 b2 => l = l' /\ observes secret R a1 b1 /\ observes secret (bind_observation R x y) a2 b2
  | EUnitV, EUnitV => True
  | ELit v, ELit w => v = w
  | EAbs x l a1 a2, EAbs y l' b1 b2 => l = l' /\ observes secret R a1 b1 /\ observes secret (bind_observation R x y) a2 b2
  | EApp a1 a2, EApp b1 b2 => observes secret R a1 b1 /\ observes secret R a2 b2
  | ELet x a1 a2, ELet y b1 b2 => observes secret R a1 b1 /\ observes secret (bind_observation R x y) a2 b2
  | EIte l a0 a1 a2, EIte l' b0 b1 b2 => l = l' /\ observes secret R a0 b0 /\ observes secret R a1 b1 /\ observes secret R a2 b2
  | EPair a1 a2, EPair b1 b2 => observes secret R a1 b1 /\ observes secret R a2 b2
  | EProj l a1, EProj l' b1 => l = l' /\ observes secret R a1 b1
  | EInj l v a1 a2, EInj l' w b1 b2 => l = l' /\ v = w /\ observes secret R a1 b1 /\ observes secret R a2 b2
  | ECase x z l a0 a1 a2, ECase y w l' b0 b1 b2 => l = l' /\ observes secret R a0 b0 /\ observes secret (bind_observation R x y) a1 b1 /\ observes secret (bind_observation R z w) a2 b2
  | EFold x a1, EFold y b1 => x = y /\ observes secret R a1 b1
  | EUnfold x a1, EUnfold y b1 => x = y /\ observes secret R a1 b1
  | ESec a1, ESec b1 => observes secret R a1 b1
  | ETape a1, ETape b1 => observes secret R a1 b1
  | EMux a0 a1 a2, EMux b0 b1 b2 => observes secret R a0 b0 /\ observes secret R a1 b1 /\ observes secret R a2 b2
  | EBoxedLit v, EBoxedLit w => if secret then True else v = w
  | EBoxedInj v a1 a2, EBoxedInj w b1 b2 => if secret then observes false eq a1 b1 else v = w /\ observes false eq a1 b1 /\ observes false eq a2 b2
  | _, _ => False
  end.

Local Lemma swap_observation pa pb r x y n m1 m2 :
  Inj eq eq pa -> Inj eq eq pb ->
  (forall z, String.length z <= m1 -> String.length (pa z) < n) ->
  (forall z, String.length z <= m2 -> String.length (pb z) < n) ->
  (forall z w, String.length z <= m1 -> String.length w <= m2 -> (pa z = pb w <-> r z w)) ->
  forall z w, String.length z <= m1 -> String.length w <= m2 ->
   (swap (pa x) (fresh n) (pa z) = swap (pb y) (fresh n) (pb w) <-> bind_observation r x y z w).
Proof.
  intros IP IQ BP BQ HR z w HZ HW.
  specialize (BP _ HZ). specialize (BQ _ HW).
  assert (pa z <> fresh n) by (intros E; rewrite E, fresh_length in BP; lia).
  assert (pb w <> fresh n) by (intros E; rewrite E, fresh_length in BQ; lia).
  unfold swap, bind_observation.
  rewrite (proj2 (String.eqb_neq _ _) H), (proj2 (String.eqb_neq _ _) H0).
  destruct (String.eqb (pa z) (pa x)) eqn:E, (String.eqb (pb w) (pb y)) eqn:E';
    repeat match goal with
    | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H
    | H : String.eqb _ _ = false |- _ => apply String.eqb_neq in H
    end;
    try apply IP in E; try apply IQ in E';
    try assert (z <> x) by congruence; try assert (w <> y) by congruence;
    try rewrite HR by assumption; intuition congruence.
Qed.

Local Lemma observes_compare secret a b pa pb r m1 m2 n :
  max_name a <= m1 -> max_name b <= m2 -> m1 < n -> m2 < n ->
  Inj eq eq pa -> Inj eq eq pb ->
  (forall z, String.length z <= m1 -> String.length (pa z) < n) ->
  (forall z, String.length z <= m2 -> String.length (pb z) < n) ->
  (forall z w, String.length z <= m1 -> String.length w <= m2 -> (pa z = pb w <-> r z w)) ->
  (compare_raw secret pa pb n a b = true <-> observes secret r a b).
Proof.
  revert secret b pa pb r m1 m2 n.
  induction a; intros secret rhs; destruct rhs; intros pa pb r m1 m2 n A B N1 N2 IP IQ BP BQ HR;
    cbn in *; try solve [tauto | split; [discriminate|contradiction]].
  all: repeat rewrite Nat.max_lub_iff in *.
  all: repeat rewrite andb_true_iff.
  all: try rewrite String.eqb_eq; repeat rewrite eqb_true_iff.
  all: try solve [eapply HR; tauto].
  all: repeat match goal with
    | IH : forall (_ : bool) (_ : expr), _ |- context [compare_raw ?s ?p ?q ?k ?a ?b = true] =>
      let rel := lazymatch goal with |- context [observes s ?rel a b] => rel end in
      progress rewrite (IH s b p q rel m1 m2 k) by
        (try assumption; cbn in *; try lia; try tauto;
          try (eapply swap_observation; assumption);
          try (apply swap_bound; assumption);
          try (intros ? ? E; apply swap_inj in E; auto);
          try (intros; reflexivity))
    end.
  all: try tauto.
  all: destruct secret; cbn; repeat rewrite andb_true_iff; repeat rewrite eqb_true_iff; try tauto.
  all: rewrite (IHa1 false rhs1 (fun x : atom => x) (fun x : atom => x) eq m1 m2 n)
    by (cbv beta in *; try assumption; try tauto; try (intros; lia); intros ? ? E; exact E).
  all: try rewrite (IHa2 false rhs2 (fun x : atom => x) (fun x : atom => x) eq m1 m2 n)
    by (cbv beta in *; try assumption; try tauto; try (intros; lia); intros ? ? E; exact E).
  all: tauto.
Qed.

Lemma indistinguishable_observes a b : indistinguishable a b <-> observes true eq a b.
Proof.
  unfold indistinguishable.
  apply (observes_compare true a b _ _ _ (max_name a) (max_name b));
    try reflexivity; try (intros ? ? E; exact E); cbv beta; intros; lia.
Qed.

Local Lemma observes_mono secret a b r q :
  (forall x y, String.length x <= max_name a -> String.length y <= max_name b -> r x y -> q x y) ->
  observes secret r a b -> observes secret q a b.
Proof.
  revert secret b r q.
  induction a; intros secret rhs; destruct rhs; intros r q Hrel Hob;
    cbn in *; try contradiction; try exact Hob.
  all: repeat rewrite Nat.max_lub_iff in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat split; try assumption.
  all: try solve [eapply Hrel; eauto; lia].
  all: match goal with
  | IH : forall (_ : bool) (_ : expr), _ |- observes ?s ?R ?a ?rhs =>
    eapply IH; [|eassumption]; intros ? ? ? ? ?;
      first [ solve [eapply Hrel; eauto; lia] |
        unfold bind_observation in *;
        match goal with H : (_ /\ _) \/ (_ /\ _) |- _ =>
          destruct H as [[? ?]|[? [? ?]]]; [now left | right; repeat split; try assumption; eapply Hrel; eauto; lia]
        end ]
  end.
Qed.

Local Lemma observes_refl secret a : observes secret eq a a.
Proof.
  induction a in secret |- *; cbn; try tauto.
  all: try (solve [destruct secret; cbn; intuition eauto]).
  all: repeat split; try reflexivity; try auto.
  all: eapply observes_mono; [|eauto];
    intros ? ? _ _ <-; match goal with
    | |- bind_observation _ ?binder ?binder ?z ?z => destruct (decide (z = binder)); unfold bind_observation; tauto
    end.
Qed.

Local Definition image_var (x : atom) (arg : expr) (p : atom -> atom) (z : atom) :=
  if String.eqb (p z) x then arg else EFVar (p z).

Local Lemma bound_image_var s r q x1 x2 a1 a2 p1 p2 n1 n2 m1 m2 binder1 binder2 :
  Inj eq eq p1 -> Inj eq eq p2 ->
  (forall z, String.length z <= m1 -> String.length (p1 z) < n1) ->
  (forall z, String.length z <= m2 -> String.length (p2 z) < n2) ->
  max_name a1 < n1 -> max_name a2 < n2 ->
  String.length x1 < n1 -> String.length x2 < n2 ->
  (forall z w, String.length z <= m1 -> String.length w <= m2 -> r z w ->
    observes s q (image_var x1 a1 p1 z) (image_var x2 a2 p2 w)) ->
  forall z w, String.length z <= m1 -> String.length w <= m2 ->
    bind_observation r binder1 binder2 z w ->
    observes s (bind_observation q (fresh n1) (fresh n2))
      (image_var x1 a1 (fun u => swap (p1 binder1) (fresh n1) (p1 u)) z)
      (image_var x2 a2 (fun u => swap (p2 binder2) (fresh n2) (p2 u)) w).
Proof.
  intros IP IQ BP BQ A B X Y Hrel z w Z W Hzw.
  assert (fresh n1 <> x1) as Hx by (intro E; rewrite <- E, fresh_length in X; lia).
  assert (fresh n2 <> x2) as Hy by (intro E; rewrite <- E, fresh_length in Y; lia).
  assert (p1 z <> fresh n1) as Hpz by (specialize (BP _ Z); intro E; rewrite E, fresh_length in BP; lia).
  assert (p2 w <> fresh n2) as Hpw by (specialize (BQ _ W); intro E; rewrite E, fresh_length in BQ; lia).
  unfold image_var, swap in *.
  rewrite (proj2 (String.eqb_neq _ _) Hpz), (proj2 (String.eqb_neq _ _) Hpw).
  destruct Hzw as [[-> ->]|[Nz [Nw Hzw]]].
  - repeat rewrite String.eqb_refl.
    rewrite (proj2 (String.eqb_neq _ _) Hx), (proj2 (String.eqb_neq _ _) Hy).
    cbn; now left.
  - assert (p1 z <> p1 binder1) as H1 by (intro E; apply Nz; now apply IP).
    assert (p2 w <> p2 binder2) as H2 by (intro E; apply Nw; now apply IQ).
    rewrite (proj2 (String.eqb_neq _ _) H1), (proj2 (String.eqb_neq _ _) H2).
    specialize (Hrel _ _ Z W Hzw).
    eapply observes_mono; [|exact Hrel].
    unfold bind_observation. right.
    destruct (String.eqb (p1 z) x1), (String.eqb (p2 w) x2);
      cbn in *; simpl in *; pose proof (BP _ Z); pose proof (BQ _ W).
    all: split; [intro E; subst; rewrite fresh_length in *; lia | split; [intro E; subst; rewrite fresh_length in *; lia | assumption]].
Qed.

Local Lemma observes_descend s a b r q x1 x2 a1 a2 p1 p2 n1 n2 m1 m2 :
  max_name a <= m1 -> max_name b <= m2 ->
  Inj eq eq p1 -> Inj eq eq p2 ->
  (forall z, String.length z <= m1 -> String.length (p1 z) < n1) ->
  (forall z, String.length z <= m2 -> String.length (p2 z) < n2) ->
  max_name a1 < n1 -> max_name a2 < n2 ->
  String.length x1 < n1 -> String.length x2 < n2 ->
  (forall z w, String.length z <= m1 -> String.length w <= m2 -> r z w ->
    observes s q (image_var x1 a1 p1 z) (image_var x2 a2 p2 w)) ->
  observes s r a b ->
  observes s q (descend x1 a1 p1 n1 a) (descend x2 a2 p2 n2 b).
Proof.
  revert s b r q x1 x2 a1 a2 p1 p2 n1 n2 m1 m2.
  induction a; intros s rhs; destruct rhs;
    intros r q x1 x2 arg1 arg2 p1 p2 n1 n2 m1 m2 HA HB IP IQ BP BQ M1 M2 HX HY HR Hobs;
    cbn in *; try contradiction; try exact Hobs.
  all: repeat rewrite Nat.max_lub_iff in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat split; try assumption.
  all: try solve [eapply HR; tauto].
  all: match goal with
  | IH : forall (_ : bool) (_ : expr), _ |- observes ?s ?Q (descend ?x ?v ?p ?n ?a) (descend ?y ?w ?p' ?n' ?b) =>
    let R := lazymatch goal with H : observes s ?R a b |- _ => R end in
    eapply (IH s b R Q x y v w p p' n n' m1 m2);
      try assumption; try lia; try tauto;
      try (intros ? ? E; apply swap_inj in E; auto);
      try (apply swap_bound; assumption);
      try (apply bound_image_var; assumption)
  end.
Qed.

Lemma observes_subst s x y a b v w :
  observes s (bind_observation eq x y) a b -> observes s eq v w ->
  observes s eq (subst x v a) (subst y w b).
Proof.
  intros Hobs Hv. unfold subst.
  eapply (observes_descend s a b (bind_observation eq x y) eq x y v w _ _ _ _ (max_name a) (max_name b));
    try assumption; try reflexivity; try (intros ? ? E; exact E);
    try (cbv beta; intros; lia).
  intros z u _ _ [[-> ->]|[Nz [Nu ->]]]; unfold image_var; cbv beta.
  - now repeat rewrite String.eqb_refl.
  - rewrite (proj2 (String.eqb_neq _ _) Nz), (proj2 (String.eqb_neq _ _) Nu).
    reflexivity.
Qed.

Local Lemma reflexive_under_binder s e x : observes s (bind_observation eq x x) e e.
Proof.
  eapply observes_mono; [|apply observes_refl]. intros z _ _ _ <-.
  unfold bind_observation. destruct (decide (z = x)); tauto.
Qed.

Local Lemma bind_observation_trans R S T x y z :
  (forall a b c, R a b -> S b c -> T a c) ->
  forall a b c, bind_observation R x y a b -> bind_observation S y z b c -> bind_observation T x z a c.
Proof.
  unfold bind_observation.
  intros H a b c [[A B]|[A [B C]]] [[A' B']|[A' [B' C']]];
    firstorder congruence.
Qed.

Local Lemma observes_trans_gen s a b c R S T :
  (forall x y z, R x y -> S y z -> T x z) ->
  observes s R a b -> observes s S b c -> observes s T a c.
Proof.
  revert s b c R S T. induction a; intros s u v; destruct u; destruct v;
    intros R S T HR H1 H2; cbn in *; try contradiction; try exact I.
  all: try destruct s; cbn in *.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat split; try congruence; try assumption; try solve [eapply HR; eassumption].
  all: match goal with
  | IH : forall (_ : bool) (_ : expr) (_ : expr), _, HA : observes ?s ?R ?p ?q,
      HB : observes ?s ?S ?q ?r |- observes ?s ?T ?p ?r =>
      eapply (IH s q r R S T); [|exact HA|exact HB];
        try assumption; try (apply bind_observation_trans; assumption); intros; congruence
  end.
Qed.

Local Lemma observes_trans s a b c : observes s eq a b -> observes s eq b c -> observes s eq a c.
Proof. eapply observes_trans_gen. intros; congruence. Qed.

(* Conditions needed at evaluation positions for the one-step argument. *)
Local Fixpoint step_ready (e : expr) : Prop :=
  match e with
  | EProd a b | ESum true a b | EApp a b | EPair a b => step_ready a /\ step_ready b
  | ELet _ a _ | EIte false a _ _ | ECase _ _ _ a _ _ | EProj _ a
  | EFold _ a | EUnfold _ a | ESec a | ETape a | EInj false _ _ a => step_ready a
  | EInj true _ a b => step_ready a /\ step_ready b
  | EIte true a b c => step_ready a /\ step_ready b /\ step_ready c
  | EMux a b c => step_ready a /\ step_ready b /\ step_ready c /\
      (wval b -> wval c -> exists ω, ovalty b ω /\ ovalty c ω)
  | EBoxedInj b a v => ovalty (EBoxedInj b a v) a
  | _ => True
  end.

Local Lemma ready_context F : ectx F -> forall a, step_ready (F a) -> step_ready a.
Proof. destruct 1; cbn; tauto. Qed.

Local Lemma recognized_type s a b : otval a -> observes s eq a b -> a = b.
Proof.
  induction 1 in b |- *; destruct b; cbn; intros; try contradiction; try reflexivity;
    try solve [intuition congruence]; f_equal; intuition eauto.
Qed.

Local Ltac split_and_subst :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end; subst.

Local Lemma recognizes_wval a b : wval a -> observes true eq a b -> step_ready b -> wval b.
Proof.
  induction 1 in b |- *; intros Hobs Hready;
    match type of Hobs with observes _ _ _ ?t => destruct t end;
    try match type of Hobs with observes _ _ (EIte true (EBoxedLit _) _ _) (EIte _ ?g _ _) => destruct g end;
    cbn in *; try contradiction; split_and_subst; cbn in *;
    try solve [intuition eauto using wval].
  - apply ovalty_shape in Hready as [Hoval Htype]. inversion Hoval. now constructor.
Qed.

Local Lemma recognizes_oval a b : oval a -> observes true eq a b -> step_ready b -> oval b.
Proof.
  induction 1 in b |- *; intros Hobs Hready;
    match type of Hobs with observes _ _ _ ?t => destruct t end;
    try match type of Hobs with observes _ _ (EIte true (EBoxedLit _) _ _) (EIte _ ?g _ _) => destruct g end;
    cbn in *; try contradiction; split_and_subst; cbn in *;
    try solve [intuition eauto using oval].
  apply ovalty_shape in Hready. tauto.
Qed.

Local Lemma recognizes_woval a b : woval a -> observes true eq a b -> step_ready b -> woval b.
Proof.
  induction 1 in b |- *; intros Hobs Hready;
    match type of Hobs with observes _ _ _ ?t => destruct t end;
    try match type of Hobs with observes _ _ (EIte true (EBoxedLit _) _ _) (EIte _ ?g _ _) => destruct g end;
    cbn in *; try contradiction; split_and_subst; cbn in *;
    try solve [intuition eauto using woval].
  - apply ovalty_shape in Hready as [Hoval Htype]. inversion Hoval. now constructor.
Qed.

Local Lemma default_oval ω : otval ω -> exists v, ovalty v ω.
Proof.
  induction 1 as [| |a b Ha [va Hva] Hb [vb Hvb]|a b Ha [va Hva] Hb [vb Hvb]].
  - exists EUnitV; constructor.
  - exists (EBoxedLit false); constructor.
  - exists (EPair va vb); now constructor.
  - exists (EBoxedInj true (ESum true a b) va); now constructor.
Qed.

Local Lemma ovalty_observes a b ω : ovalty a ω -> ovalty b ω -> observes true eq a b.
Proof.
  intros H H'. apply indistinguishable_observes. unfold indistinguishable.
  eapply compare_equal_obliv_payload; eassumption.
Qed.

Local Lemma observes_oval_type a b p q : ovalty a p -> ovalty b q -> observes true eq a b -> p = q.
Proof.
  intros H H' Hobs. apply indistinguishable_observes in Hobs. unfold indistinguishable in Hobs.
  eapply compare_obliv_payload; eassumption.
Qed.

Local Lemma quote_oval_wval v : oval v -> wval v.
Proof. induction 1; eauto using wval. Qed.

Local Ltac split_observation H := lazymatch type of H with
  | _ /\ _ => let H1 := fresh in let H2 := fresh in
      destruct H as [H1 H2]; split_observation H1; split_observation H2
  | _ => idtac
  end.

Local Ltac reject_observation Hobs := try solve [exfalso; exact Hobs | exfalso; cbn in Hobs; tauto].

Local Ltac destruct_observed Hobs :=
  match type of Hobs with observes true eq _ ?t => destruct t end;
  reject_observation Hobs.

Local Ltac destruct_first_observed Hobs :=
  lazymatch type of Hobs with
  | observes true eq _ (EApp ?t _) => destruct t
  | observes true eq _ (EProj _ ?t) => destruct t
  | observes true eq _ (EUnfold _ ?t) => destruct t
  | observes true eq _ (ECase _ _ _ ?t _ _) => destruct t
  | observes true eq _ (EIte _ ?t _ _) => destruct t
  | observes true eq _ (ESec ?t) => destruct t
  | observes true eq _ (ETape ?t) => destruct t
  | observes true eq _ (EMux ?t _ _) => destruct t
  end; reject_observation Hobs.

Local Ltac destruct_obliv_guard Hobs :=
  lazymatch type of Hobs with
  | observes true eq _ (EApp (EIte _ ?t _ _) _) => destruct t
  | observes true eq _ (EProj _ (EIte _ ?t _ _)) => destruct t
  | observes true eq _ (EUnfold _ (EIte _ ?t _ _)) => destruct t
  | observes true eq _ (ECase _ _ _ (EIte _ ?t _ _) _ _) => destruct t
  | observes true eq _ (EIte _ (EIte _ ?t _ _) _ _) => destruct t
  | observes true eq _ (ESec (EIte _ ?t _ _)) => destruct t
  | observes true eq _ (ETape (EIte _ ?t _ _)) => destruct t
  end; reject_observation Hobs.

Local Ltac parse_observed Hobs Ha Hb :=
  cbn [observes] in Hobs; split_observation Hobs; subst;
  cbn [step_ready] in Ha, Hb; try contradiction.

Local Ltac get_observed_head Hobs Ha Hb := destruct_observed Hobs; parse_observed Hobs Ha Hb.

Local Ltac get_observed_child Hobs Ha Hb := destruct_observed Hobs; destruct_first_observed Hobs; parse_observed Hobs Ha Hb.

Local Ltac get_observed_guard Hobs Ha Hb := destruct_observed Hobs; destruct_first_observed Hobs; destruct_obliv_guard Hobs; parse_observed Hobs Ha Hb.

Local Lemma observes_otval a b : otval a -> observes true eq a b -> otval b.
Proof. intros A H. now rewrite <- (recognized_type _ _ _ A H). Qed.

Local Hint Resolve recognizes_wval recognizes_oval recognizes_woval observes_otval recognized_type
  observes_refl reflexive_under_binder observes_subst ovalty_observes : sim.


Local Ltac finish_leaky_branch S b v w F :=
  exists (EIte true (EBoxedLit b) (F v) (F w)); split;
    [apply (SOIf S b v w F); [constructor; intuition (eauto 6 with sim)|intuition (eauto 6 with sim)|intuition (eauto 6 with sim)] | cbn; tauto].

Local Ltac match_leaky_branch :=
  match goal with |- exists e', step ?S ?src e' /\ _ =>
    lazymatch src with
    | EApp (EIte true (EBoxedLit ?b) ?u ?w) ?v => finish_leaky_branch S b u w (fun e => EApp e v)
    | ESec (EIte true (EBoxedLit ?b) ?u ?w) => finish_leaky_branch S b u w ESec
    | EIte false (EIte true (EBoxedLit ?b) ?u ?w) ?a1 ?a2 => finish_leaky_branch S b u w (fun e => EIte false e a1 a2)
    | EProj ?p (EIte true (EBoxedLit ?b) ?u ?w) => finish_leaky_branch S b u w (EProj p)
    | ECase ?x ?y false (EIte true (EBoxedLit ?b) ?u ?w) ?a1 ?a2 => finish_leaky_branch S b u w (fun e => ECase x y false e a1 a2)
    | EUnfold ?x (EIte true (EBoxedLit ?b) ?u ?w) => finish_leaky_branch S b u w (EUnfold x)
    end
  end.

Lemma simulation_exists Σ a a' : step Σ a a' -> forall b,
  step_ready a -> step_ready b -> observes true eq a b ->
  exists b', step Σ b b' /\ observes true eq a' b'.
Proof.
  induction 1; intros rhs Ha Hb Hobs.
  - get_observed_child Hobs Ha Hb.
    eexists; split; [apply SApp; intuition (eauto 6 with sim)|intuition (eauto 6 with sim)].
  - get_observed_head Hobs Ha Hb.
    eexists; split; [apply SLet; intuition (eauto 6 with sim)|intuition (eauto 6 with sim)].
  - get_observed_child Hobs Ha Hb.
    eexists; split; [apply SIf|match goal with |- observes _ _ (if ?bit then _ else _) _ => destruct bit end; assumption].
  - get_observed_child Hobs Ha Hb.
    eexists; split; [apply SCase; intuition (eauto 6 with sim)|match goal with |- observes _ _ (if ?bit then _ else _) _ => destruct bit end; intuition (eauto 6 with sim)].
  - get_observed_child Hobs Ha Hb.
    eexists; split; [apply SProj; intuition (eauto 6 with sim)|match goal with |- observes _ _ (if ?bit then _ else _) _ => destruct bit end; assumption].
  - get_observed_child Hobs Ha Hb.
    eexists; split; [apply SUnfold; intuition (eauto 6 with sim)|assumption].
  - get_observed_head Hobs Ha Hb. exists e. split; [eapply SFun; eassumption|apply observes_refl].
  - get_observed_child Hobs Ha Hb.
    eexists; split; [eapply SOADT with (x := x) (τ' := τ') (τ := τ); intuition (eauto 6 with sim)|intuition (eauto 6 with sim)].
  - get_observed_child Hobs Ha Hb.
    eexists; split; [apply SSec|exact I].
  - get_observed_head Hobs Ha Hb.
    assert (ω = rhs1) as <- by (eapply recognized_type; eassumption).
    eexists; split; [apply SOInj; intuition (eauto 6 with sim)|cbn; apply observes_refl].
  - get_observed_child Hobs Ha Hb.
    destruct Ha as [_ [_ [_ ShapeA]]]. destruct Hb as [_ [Hb1 [Hb2 ShapeB]]].
    assert (wval rhs2) as V by intuition (eauto 6 with sim).
    assert (wval rhs3) as W by intuition (eauto 6 with sim).
    destruct (ShapeA H H0) as [p [P1 P2]]. destruct (ShapeB V W) as [q [Q1 Q2]].
    assert (p = q) as <- by (eapply observes_oval_type; eassumption).
    eexists; split; [apply SMux; assumption|destruct b, b0; intuition (eauto 6 with sim)].
  - get_observed_child Hobs Ha Hb.
    pose proof (proj2 (ovalty_shape _ _ H0)) as T1. pose proof (proj2 (ovalty_shape _ _ H1)) as T2.
    assert (ESum true ω1 ω2 = rhs1_1) as <-.
    { eapply recognized_type; [now constructor|eassumption]. }
    cbn in Ha, Hb. inversion Ha; subst. inversion Hb; subst.
    eexists; split.
    + eapply SOCase with (v1 := v1) (v2 := v2); try assumption.
      eapply ovalty_shape; eassumption.
    + cbn. repeat split; try exact I;
        destruct b, b0; cbn in *; apply observes_subst; try assumption;
        eapply ovalty_observes; eassumption.
  - get_observed_guard Hobs Ha Hb.
    eexists; split; [apply STapeOIf; intuition (eauto 6 with sim)|cbn; tauto].
  - get_observed_child Hobs Ha Hb.
    eexists; split; [apply STapePair; intuition (eauto 6 with sim)|cbn; tauto].
  - get_observed_child Hobs Ha Hb. eexists; split; [apply STapeUnitV|exact I].
  - get_observed_child Hobs Ha Hb. eexists; split; [apply STapeBoxedLit|exact I].
  - get_observed_child Hobs Ha Hb.
    eexists; split.
    + cbn in Hb. apply ovalty_shape in Hb as [O T]. inversion O; subst. now constructor.
    + cbn; assumption.
  - destruct H; cbv beta in Hobs; get_observed_guard Hobs Ha Hb;
      match_leaky_branch.
  - destruct H; cbv beta in Hobs; get_observed_head Hobs Ha Hb.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EProd u rhs2). split.
      * apply (SCtx Σ (fun t => EProd t rhs2) rhs1 u); [apply CtxProd1 | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EProd rhs1 u). split.
      * apply (SCtx Σ (fun t => EProd rhs1 t) rhs2 u); [apply CtxProd2; eapply observes_otval; eassumption | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (ESum true u rhs2). split.
      * apply (SCtx Σ (fun t => ESum true t rhs2) rhs1 u); [apply CtxOSum1 | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (ESum true rhs1 u). split.
      * apply (SCtx Σ (fun t => ESum true rhs1 t) rhs2 u); [apply CtxOSum2; eapply observes_otval; eassumption | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EApp u rhs2). split.
      * apply (SCtx Σ (fun t => EApp t rhs2) rhs1 u); [apply CtxApp1; match goal with HV : wval ?v, HO : observes true eq ?v ?r |- wval ?r => apply (recognizes_wval _ _ HV HO); tauto end | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EApp rhs1 u). split.
      * apply (SCtx Σ (fun t => EApp rhs1 t) rhs2 u); [apply CtxApp2 | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (ELet x0 u rhs2). split.
      * apply (SCtx Σ (fun t => ELet x0 t rhs2) rhs1 u); [apply CtxLet | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (ESec u). split.
      * apply (SCtx Σ (fun t => ESec t) rhs u); [apply CtxSec | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EIte false u rhs2 rhs3). split.
      * apply (SCtx Σ (fun t => EIte false t rhs2 rhs3) rhs1 u); [apply CtxIf | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EIte true u rhs2 rhs3). split.
      * apply (SCtx Σ (fun t => EIte true t rhs2 rhs3) rhs1 u); [apply CtxOIf1 | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EIte true rhs1 u rhs3). split.
      * apply (SCtx Σ (fun t => EIte true rhs1 t rhs3) rhs2 u); [apply CtxOIf2; match goal with HV : wval ?v, HO : observes true eq ?v ?r |- wval ?r => apply (recognizes_wval _ _ HV HO); tauto end | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs3 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EIte true rhs1 rhs2 u). split.
      * apply (SCtx Σ (fun t => EIte true rhs1 rhs2 t) rhs3 u); [apply CtxOIf3; match goal with HV : wval ?v, HO : observes true eq ?v ?r |- wval ?r => apply (recognizes_wval _ _ HV HO); tauto end | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EPair u rhs2). split.
      * apply (SCtx Σ (fun t => EPair t rhs2) rhs1 u); [apply CtxPair1 | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EPair rhs1 u). split.
      * apply (SCtx Σ (fun t => EPair rhs1 t) rhs2 u); [apply CtxPair2; match goal with HV : wval ?v, HO : observes true eq ?v ?r |- wval ?r => apply (recognizes_wval _ _ HV HO); tauto end | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EProj b0 u). split.
      * apply (SCtx Σ (fun t => EProj b0 t) rhs u); [apply CtxProj | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EInj false b0 rhs1 u). split.
      * apply (SCtx Σ (fun t => EInj false b0 rhs1 t) rhs2 u); [apply CtxInj | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EInj true b0 u rhs2). split.
      * apply (SCtx Σ (fun t => EInj true b0 t rhs2) rhs1 u); [apply CtxOInj1 | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EInj true b0 rhs1 u). split.
      * apply (SCtx Σ (fun t => EInj true b0 rhs1 t) rhs2 u); [apply CtxOInj2; eapply observes_otval; eassumption | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (ECase x0 y0 false u rhs2 rhs3). split.
      * apply (SCtx Σ (fun t => ECase x0 y0 false t rhs2 rhs3) rhs1 u); [apply CtxCase | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (ECase x0 y0 true u rhs2 rhs3). split.
      * apply (SCtx Σ (fun t => ECase x0 y0 true t rhs2 rhs3) rhs1 u); [apply CtxOCase | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EFold X0 u). split.
      * apply (SCtx Σ (fun t => EFold X0 t) rhs u); [apply CtxFold | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EUnfold X0 u). split.
      * apply (SCtx Σ (fun t => EUnfold X0 t) rhs u); [apply CtxUnfold | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (ETape u). split.
      * apply (SCtx Σ (fun t => ETape t) rhs u); [apply CtxTape | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs1 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EMux u rhs2 rhs3). split.
      * apply (SCtx Σ (fun t => EMux t rhs2 rhs3) rhs1 u); [apply CtxMux1 | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs2 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EMux rhs1 u rhs3). split.
      * apply (SCtx Σ (fun t => EMux rhs1 t rhs3) rhs2 u); [apply CtxMux2; match goal with HV : wval ?v, HO : observes true eq ?v ?r |- wval ?r => apply (recognizes_wval _ _ HV HO); tauto end | exact Hu].
      * cbn; tauto.
    + destruct (IHstep rhs3 ltac:(tauto) ltac:(tauto) ltac:(assumption)) as [u [Hu Ou]].
      exists (EMux rhs1 rhs2 u). split.
      * apply (SCtx Σ (fun t => EMux rhs1 rhs2 t) rhs3 u); [apply CtxMux3; match goal with HV : wval ?v, HO : observes true eq ?v ?r |- wval ?r => apply (recognizes_wval _ _ HV HO); tauto end | exact Hu].
      * cbn; tauto.
Qed.

Local Lemma stable_obliv_type Σ a b : otval a -> step Σ a b -> False.
Proof.
  intros V H. induction H; try solve [inversion V].
  - destruct H; inversion V.
  - destruct H; inversion V; subst; eauto.
Qed.

Local Lemma stable_global_oadt Σ X z τ e v : Σ !! X = Some (DOADT z τ e) ->
  step Σ (EGVar X) v -> False.
Proof.
  intros HD H. inversion H; subst.
  - congruence.
  - match goal with H' : lectx _ |- _ => destruct H'; discriminate end.
  - match goal with H' : ectx _ |- _ => destruct H'; discriminate end.
Qed.

Local Hint Resolve reflexive_under_binder : sim.

Local Lemma woval_is_wval v : woval v -> wval v.
Proof. induction 1; now constructor. Qed.

Local Ltac stable_position :=
  match goal with
  | S : step ?Σ ?a ?b |- _ =>
    solve [exfalso; eapply (stable_weak_value Σ a b); [solve [eauto 4 using wval, otval, quote_oval_wval, woval_is_wval]|exact S] |
           exfalso; eapply (stable_obliv_type Σ a b); [solve [eauto 4 using otval]|exact S]]
  end.

Local Ltac same_step_scope :=
  repeat match goal with
  | C : ectx _ |- _ => destruct C
  | C : lectx _ |- _ => destruct C
  end;
  cbn in *; try discriminate; simplify_eq.

Lemma step_observation_unique Σ a b c : step Σ a b -> step Σ a c -> observes true eq b c.
Proof.
  intros H. revert c. induction H; intros result H2;
    try match goal with C : ectx _ |- _ => destruct C end;
    try match goal with C : lectx _ |- _ => destruct C end;
    inversion H2; subst; clear H2;
    same_step_scope;
    try solve [apply observes_refl | stable_position | exfalso; congruence |
      exfalso; match goal with HD : ?S !! ?X = Some (DOADT ?x ?T ?e), HS : step ?S (EGVar ?X) ?v |- _ => exact (stable_global_oadt S X x T e v HD HS) end];
    try solve [cbn; repeat split; try solve [eauto 6 with sim]; eassumption].
  all: try solve [exfalso; repeat match goal with H : ovalty _ _ |- _ =>
        destruct (ovalty_shape _ _ H) as [? ?]; clear H end; stable_position].
  all: try match goal with
  | |- context [if ?b then subst _ _ _ else subst _ _ _] => destruct b; cbn; repeat split; eauto 8 with sim
  end.
Qed.

Definition ready_along_execution Σ e := forall n e', nsteps (step Σ) n e e' -> step_ready e'.

Lemma traces_of_ready_executions Σ a b :
  ready_along_execution Σ a -> ready_along_execution Σ b ->
  indistinguishable a b -> same_traces Σ a b.
Proof.
  eapply trace_from_lockstep with (valid := ready_along_execution Σ).
  - intros x y H Hs n u R. eapply H. eapply nsteps_l; eassumption.
  - intros x y u Hx Hy Hobs Hs.
    apply indistinguishable_observes in Hobs.
    destruct (simulation_exists _ _ _ Hs y) as [v [Hv Hu]].
    + apply (Hx 0); constructor.
    + apply (Hy 0); constructor.
    + assumption.
    + split; [eauto|]. intros v' Hv'. apply indistinguishable_observes.
      eapply observes_trans; [exact Hu|]. eapply step_observation_unique; eassumption.
Qed.


(* Translate nominal typing into the nameless representation. *)

Local Fixpoint names_bound (l : list expr) : nat :=
  match l with nil => 0 | cons t l => Nat.max (max_name t) (names_bound l) end.

Local Lemma names_bounded t l : t ∈ l -> max_name t <= names_bound l.
Proof.
  induction l as [|a l IH]; intro H; [inversion H|].
  apply elem_of_cons in H as [<-|H]; cbn; [lia|specialize (IH H); lia].
Qed.

Local Definition ctx_bound (Γ : tctx) := names_bound (map (fun p => snd (snd p)) (map_to_list Γ)).
Local Lemma ctx_bounded Γ x l τ : Γ !! x = Some (l, τ) -> max_name τ <= ctx_bound Γ.
Proof.
  intros H. apply names_bounded. apply list_elem_of_fmap.
  exists (x, (l, τ)). split; [reflexivity|now apply elem_of_map_to_list].
Qed.

Local Definition consistent (Γ : tctx) (env : atom -> code_expr) (Δ : qctx) :=
  forall x l τ, Γ !! x = Some (l, τ) -> exists i, env x = cvar i /\ Δ i = Some (l, encode env τ).

Local Lemma open_encode_shift env y τ : String.length y > max_name τ ->
  encode (open_code env y) τ = rename S (encode env τ).
Proof.
  intros Hy. rewrite encode_rename. eapply encode_mono; [apply Nat.le_refl|].
  intros z Hz. unfold open_code, update_code. assert (z <> y) as H by (intros E; subst z; lia).
  now rewrite (proj2 (String.eqb_neq _ _) H).
Qed.

Local Lemma consistent_open Γ env Δ y l τ :
  consistent Γ env Δ -> String.length y > ctx_bound Γ -> String.length y > max_name τ ->
  consistent (<[y:=(l,τ)]>Γ) (open_code env y) (push_qctx Δ l (encode env τ)).
Proof.
  intros H Hy HH x m A HE. destruct (decide (x = y)) as [->|Hn].
  - rewrite lookup_insert in HE. case_decide; [|congruence]. injection HE as <- <-. exists 0.
    split.
    + unfold open_code, update_code. now rewrite String.eqb_refl.
    + change (Some (l, rename S (encode env τ)) = Some (l, encode (open_code env y) τ)).
      now rewrite open_encode_shift.
  - rewrite lookup_insert_ne in HE by congruence.
    destruct (H _ _ _ HE) as [i [Hx Hi]]. exists (S i). split.
    + unfold open_code, update_code. now rewrite (proj2 (String.eqb_neq _ _) Hn), Hx.
    + cbn [push_qctx]. rewrite Hi. cbn. rewrite open_encode_shift; [reflexivity|].
      pose proof (ctx_bounded _ _ _ _ HE). lia.
Qed.

Local Lemma encode_case_open env h y b ann τ : String.length y > max_name τ ->
  encode (open_code env y) (subst h (EInj false b ann (EFVar y)) τ) =
  left_branch b (encode (bind_code env h) τ).
Proof.
  intro Hy. unfold left_branch. rewrite encode_subst, encode_inst. eapply encode_mono; [apply Nat.le_refl|].
  intros z Hz. unfold open_code, bind_code, update_code. cbn [encode].
  assert (z <> y) as Hn by (intro E; subst z; lia).
  destruct (String.eqb z h); rewrite ?String.eqb_refl; try rewrite (proj2 (String.eqb_neq _ _) Hn);
    cbn [inst]; try reflexivity.
  now rewrite inst_rename, <- rename_as_inst.
Qed.

Local Lemma global_function_type Σ x l τ e env : gctx_typing Σ ->
  Σ !! x = Some (DFun (l,τ) e) -> encode env τ = encode cfree τ.
Proof.
  intros HΣ HD. specialize (HΣ _ _ HD). inversion HΣ; subst.
  eapply (proj2 (source_support Σ)); [eassumption|].
  intros z [n H]; rewrite lookup_empty in H; discriminate.
Qed.

Local Lemma global_public_type Σ x τ env : gctx_typing Σ ->
  Σ !! x = Some (DADT τ) -> encode env τ = encode cfree τ.
Proof.
  intros HΣ HD. specialize (HΣ _ _ HD). inversion HΣ; subst.
  eapply (proj2 (source_support Σ)); [eassumption|].
  intros z [n H]; rewrite lookup_empty in H; discriminate.
Qed.

Local Lemma global_obliv_arg_type Σ x z τ e env : gctx_typing Σ ->
  Σ !! x = Some (DOADT z τ e) -> encode env τ = encode cfree τ.
Proof.
  intros HΣ HD. specialize (HΣ _ _ HD). inversion HΣ; subst.
  eapply (proj2 (source_support Σ)); [eassumption|].
  intros w [n H]; rewrite lookup_empty in H; discriminate.
Qed.

Local Lemma quote_obliv_code env ω : otval ω -> quote env ω = encode env ω.
Proof. induction 1; cbn; try reflexivity; now rewrite IHotval1, IHotval2. Qed.

Local Lemma quote_obliv_type env ω : otval ω -> qotval (encode env ω).
Proof. induction 1; cbn; eauto with qt. Qed.

Local Lemma quote_obliv_type_invariant env env' ω : otval ω -> encode env ω = encode env' ω.
Proof. induction 1; cbn; try reflexivity; now rewrite IHotval1, IHotval2. Qed.

Local Lemma quote_obliv_value env env' v : oval v -> quote env v = quote env' v.
Proof. induction 1; cbn; try reflexivity; now rewrite IHoval1, IHoval2. Qed.

Local Lemma quote_obliv_payload env v ω : ovalty v ω -> qovalty (qenclose env v) (encode env ω).
Proof.
  intro Hty. induction Hty as [|b|v1 v2 ω1 ω2 P1 IH1 P2 IH2|b v ω1 ω2 H IH Tother] in env |- *.
  - apply QOVUnit.
  - apply (QOVBool b).
  - apply (QOVProd (qenclose env v1) (qenclose env v2)); auto.
  - assert (otval ω1 /\ otval ω2) as [T1 T2].
    { pose proof (ovalty_shape _ _ H) as [_ T]. destruct b; cbn in *; auto. }
    change (qovalty (qbinj b (ty_sum true (quote cfree ω1) (quote cfree ω2)) (qenclose cfree v))
      (ty_sum true (encode env ω1) (encode env ω2))).
    rewrite (quote_obliv_code cfree _ T1), (quote_obliv_code cfree _ T2).
    rewrite (quote_obliv_type_invariant cfree env _ T1), (quote_obliv_type_invariant cfree env _ T2).
    apply QOVSum.
    + destruct b; cbn in *; rewrite <- (quote_obliv_type_invariant cfree env) by assumption; apply IH.
    + destruct b; cbn in *; eauto using quote_obliv_type.
Qed.

Local Ltac source_fresh L Γ es y HL HG wall :=
  let H := fresh "Hbound" in
  destruct (fresh_outside L (Nat.max (ctx_bound Γ) (names_bound es))) as [y [HL H]];
  assert (String.length y > ctx_bound Γ) as HG by lia;
  assert (forall a, a ∈ es -> String.length y > max_name a) as wall
    by (intros a Ha; apply names_bounded in Ha; lia).

Local Ltac pick_bound H := apply H; repeat rewrite elem_of_cons; solve [auto 8].

Local Lemma translate_typing Σ (HΣ : gctx_typing Σ) :
  (forall Γ e l τ, typing Σ Γ e l τ -> forall env Δ, consistent Γ env Δ ->
    qtyping Σ Δ (qenclose env e) l (encode env τ)) /\
  (forall Γ τ k, kinding Σ Γ τ k -> forall env Δ, consistent Γ env Δ ->
    k = KAny \/ k = KObliv -> qkinding Σ Δ (qenclose env τ)).
Proof.
  apply source_support_ind; intros; try subst l;
    try match goal with H : _ = KAny \/ _ = KObliv |- _ => solve [destruct H; discriminate] end.
  - match goal with HC : consistent ?G ?E ?D, H : ?G !! ?x = Some (?l,?T) |- _ =>
      destruct (HC _ _ _ H) as [i [Hi Ht]]; unfold qenclose; cbn; rewrite Hi; now constructor
    end.
  - apply QTUnit.
  - apply QTLit.
  - match goal with H : Σ !! ?x = Some (DFun (?l,?τ) ?e) |- _ =>
      rewrite (global_function_type _ _ _ _ _ env HΣ H); now apply QTFun with e
    end.
  - source_fresh L Γ [e; τ1; τ2] y HL HG HB.
    change (qtyping Σ Δ (qabs l2 (quote env τ2) (qenclose (bind_code env z) e)) l1
      (ty_pi l2 (encode env τ2) (encode (bind_code env h) τ1))).
    apply QTAbs. rewrite <- (qenclose_open env z y e), <- (encode_open env h y τ1) by pick_bound HB.
    eapply H; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
  - rewrite <- beta_encode.
    change (qtyping Σ Δ (qlet (qenclose env e1) (qenclose (bind_code env z) e2)) (orb l1 l2)
      (feed (encode (bind_code env h) τ2) (qcode (qenclose env e1)))).
    eapply QTLet with (A := encode env τ1); [eauto|].
    source_fresh L Γ [e2; τ2; τ1] y HL HG HB.
    rewrite <- (qenclose_open env z y e2), <- (encode_open env h y τ2) by pick_bound HB.
    eapply H0; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
  - rewrite <- beta_encode.
    change (qtyping Σ Δ (qapp (qenclose env e1) (qenclose env e2)) l1
      (feed (encode (bind_code env h) τ1) (qcode (qenclose env e2)))).
    eapply QTApp with (A := encode env τ2) (m := l2); eauto.
  - change (qtyping Σ Δ (qpair (qenclose env e1) (qenclose env e2)) (orb l1 l2) (ty_prod (encode env τ1) (encode env τ2))).
    apply QTPair; eauto.
  - change (qtyping Σ Δ (qproj b (qenclose env e)) l (encode env (if b then τ1 else τ2))).
    destruct b; [apply (QTProj Σ Δ true (qenclose env e) l (encode env τ1) (encode env τ2))|apply (QTProj Σ Δ false (qenclose env e) l (encode env τ1) (encode env τ2))]; eauto.
  - change (qtyping Σ Δ (qinj false b (quote env (ESum false τ1 τ2)) (qenclose env e)) l (ty_sum false (encode env τ1) (encode env τ2))).
    apply QTPubInj. destruct b; eauto.
  - rewrite <- beta_encode.
    change (qtyping Σ Δ (qif false (qenclose env e0) (qenclose env e1) (qenclose env e2)) (orb l1 l2)
      (feed (encode (bind_code env h) τ) (qcode (qenclose env e0)))).
    apply QTIfDep; try eauto; unfold feed;
      change (cbit true) with (encode env (ELit true)); change (cbit false) with (encode env (ELit false));
      rewrite beta_encode; eauto.
  - change (qtyping Σ Δ (qif false (qenclose env e0) (qenclose env e1) (qenclose env e2)) (orb (orb l0 l1) l2) (encode env τ)).
    eapply QTIf; eauto.
  - rewrite <- beta_encode.
    change (qtyping Σ Δ (qcase false (qenclose env e0) (qenclose (bind_code env z) e1) (qenclose (bind_code env u) e2)) (orb l1 l2)
      (feed (encode (bind_code env h) τ) (qcode (qenclose env e0)))).
    eapply QTCaseDep with (A := encode env τ1) (B := encode env τ2); [eauto| |].
    + source_fresh L1 Γ [e1; τ; τ1] y HL HG HB.
      rewrite <- (qenclose_open env z y e1), <- (encode_case_open env h y true (ESum false τ1 τ2) τ) by pick_bound HB.
      eapply H0; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
    + source_fresh L2 Γ [e2; τ; τ2] y HL HG HB.
      rewrite <- (qenclose_open env u y e2), <- (encode_case_open env h y false (ESum false τ1 τ2) τ) by pick_bound HB.
      eapply H1; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
  - change (qtyping Σ Δ (qcase false (qenclose env e0) (qenclose (bind_code env z) e1) (qenclose (bind_code env u) e2))
      (orb (orb l0 l1) l2) (encode env τ)).
    eapply QTCase with (A := encode env τ1) (B := encode env τ2) (n := l0) (l := l1) (m := l2); [eauto| |].
    + source_fresh L1 Γ [e1; τ; τ1] y HL HG HB.
      rewrite <- (qenclose_open env z y e1), <- (open_encode_shift env y τ) by pick_bound HB.
      eapply H0; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
    + source_fresh L2 Γ [e2; τ; τ2] y HL HG HB.
      rewrite <- (qenclose_open env u y e2), <- (open_encode_shift env y τ) by pick_bound HB.
      eapply H1; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
  - change (qtyping Σ Δ (qfold X (qenclose env e)) l (cglobal X)).
    eapply QTFold; [eassumption|match goal with E : Σ !! X = Some (DADT τ) |- _ => rewrite <- (global_public_type _ _ _ env HΣ E); eauto end].
  - change (qtyping Σ Δ (qunfold X (qenclose env e)) l (encode env τ)).
    match goal with E : Σ !! X = Some (DADT τ) |- _ => rewrite (global_public_type _ _ _ env HΣ E); eapply QTUnfold; eauto end.
  - change (qtyping Σ Δ (qsec (qenclose env e)) l (ty_bool true)). apply QTSec; eauto.
  - change (qtyping Σ Δ (qmux (qenclose env e0) (qenclose env e1) (qenclose env e2)) false (encode env τ)).
    eapply QTMux; eauto. apply (qkind_convert Σ Δ (qenclose env τ)); eauto.
  - change (qtyping Σ Δ (qinj true b (qraw (qsum true (qenclose env τ1) (qenclose env τ2))) (qenclose env e))
      false (ty_sum true (encode env τ1) (encode env τ2))).
    eapply QTOInj with (ann := qenclose env (ESum true τ1 τ2));
      [eapply H0; auto|apply code_conv_refl|destruct b; eauto].
  - change (qtyping Σ Δ (qif true (qenclose env e0) (qenclose env e1) (qenclose env e2)) true (encode env τ)).
    eapply QTOIf; eauto.
  - change (qtyping Σ Δ (qcase true (qenclose env e0) (qenclose (bind_code env z) e1) (qenclose (bind_code env u) e2)) true (encode env τ)).
    eapply QTOCase with (A := encode env τ1) (B := encode env τ2); [eauto| |].
    + source_fresh L1 Γ [e1; τ; τ1] y HL HG HB.
      rewrite <- (qenclose_open env z y e1), <- (open_encode_shift env y τ) by pick_bound HB.
      eapply H0; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
    + source_fresh L2 Γ [e2; τ; τ2] y HL HG HB.
      rewrite <- (qenclose_open env u y e2), <- (open_encode_shift env y τ) by pick_bound HB.
      eapply H1; [exact HL|eapply consistent_open; try eassumption; pick_bound HB].
  - change (qtyping Σ Δ (qtape (qenclose env e)) false (encode env τ)).
    eapply QTTape; eauto. apply (qkind_convert Σ Δ (qenclose env τ)); eauto.
  - apply (QTBoxLit Σ Δ b).
  - lazymatch goal with H : ovalty (EBoxedInj ?b ?ω ?v) ?ω |- _ =>
      pose proof (proj2 (ovalty_shape _ _ H)) as Ot;
      change (qtyping Σ Δ (qbinj b (quote cfree ω) (qenclose cfree v)) false (encode env ω));
      rewrite (quote_obliv_code cfree ω Ot), (quote_obliv_type_invariant env cfree ω Ot);
      apply (QTBoxInj Σ Δ b (encode cfree ω) (qenclose cfree v));
      pose proof (quote_obliv_payload cfree _ _ H) as Payload;
      change (qovalty (qbinj b (quote cfree ω) (qenclose cfree v)) (encode cfree ω)) in Payload;
      now rewrite (quote_obliv_code cfree ω Ot) in Payload
    end.
  - eapply QTCast; [eauto|now apply source_conversion|].
    unfold weak_label. destruct l, l'; cbn in *; intuition.
  - apply QKUnit.
  - destruct l; [apply QKBool|destruct H0; discriminate].
  - change (qkinding Σ Δ (qprod (qenclose env τ1) (qenclose env τ2))).
    apply QKProd; eauto.
  - destruct κ; cbn in *; match goal with D : _ = KAny \/ _ = KObliv |- _ => destruct D; discriminate end.
  - change (qkinding Σ Δ (qsum true (qenclose env τ1) (qenclose env τ2))).
    apply QKSum; eauto.
  - change (qkinding Σ Δ (qapp (qglobal X) (qenclose env e))).
    eapply QKGlobal; [eassumption|match goal with E : Σ !! X = Some (DOADT z τ e') |- _ => rewrite <- (global_obliv_arg_type _ _ _ _ _ env HΣ E); eauto end].
  - change (qkinding Σ Δ (qif false (qenclose env e0) (qenclose env τ1) (qenclose env τ2))).
    apply QKIf; eauto.
  - change (qkinding Σ Δ (qcase false (qenclose env e0) (qenclose (bind_code env z) τ1) (qenclose (bind_code env u) τ2))).
    eapply QKCase with (A := encode env τ1') (B := encode env τ2'); [eauto| |].
    + source_fresh L1 Γ [τ1; τ1'] y HL HG HB. rewrite <- (qenclose_open env z y τ1) by pick_bound HB.
      eapply H0; [exact HL|eapply consistent_open; try eassumption; pick_bound HB|auto].
    + source_fresh L2 Γ [τ2; τ2'] y HL HG HB. rewrite <- (qenclose_open env u y τ2) by pick_bound HB.
      eapply H1; [exact HL|eapply consistent_open; try eassumption; pick_bound HB|auto].
  - change (qkinding Σ Δ (qlet (qenclose env e) (qenclose (bind_code env z) τ))).
    eapply QKLet with (A := encode env τ'); [eauto|]. source_fresh L Γ [τ; τ'] y HL HG HB.
    rewrite <- (qenclose_open env z y τ) by pick_bound HB.
    eapply H0; [exact HL|eapply consistent_open; try eassumption; pick_bound HB|auto].
  - eapply H; [eassumption|]. destruct κ, κ'; cbn in *; intuition discriminate.
Qed.

Local Lemma consistent_empty Δ : consistent ∅ cfree Δ.
Proof. intros x l τ H. rewrite lookup_empty in H. discriminate. Qed.

(* Interpret each source reduction as a quoted reduction. *)

Inductive qwval : qterm -> Prop :=
| QWUnit : qwval qunit
| QWLit b : qwval (qlit b)
| QWPair a b : qwval a -> qwval b -> qwval (qpair a b)
| QWAbs l ann e : qwval (qabs l ann e)
| QWInj b ann v : qwval v -> qwval (qinj false b ann v)
| QWFold x v : qwval v -> qwval (qfold x v)
| QWBoxLit b : qwval (qblit b)
| QWBoxInj b a v : qwval (qbinj b a v)
| QWChoice b a c : qwval a -> qwval c -> qwval (qchoice b a c).

Local Hint Constructors qwval : qw.

Local Lemma quote_wval env v : wval v -> qwval (qenclose env v).
Proof.
  induction 1 as [|b|a b Wa Ia Wb Ib|x l τ e|b τ v Hv Iv|X v Hv Iv|b|b ω v Hω Hv|b a c Ha Ia Hc Ic].
  - apply QWUnit.
  - apply (QWLit b).
  - now apply (QWPair (qenclose env a) (qenclose env b)).
  - apply (QWAbs l (quote env τ) (qenclose (bind_code env x) e)).
  - now apply (QWInj b (quote env τ) (qenclose env v)).
  - now apply (QWFold X (qenclose env v)).
  - apply (QWBoxLit b).
  - apply (QWBoxInj b (quote cfree ω) (qenclose cfree v)).
  - now apply (QWChoice b (qenclose env a) (qenclose env c)).
Qed.

Variant qcontext : (qterm -> qterm) -> Prop :=
| QCProd1 b : qcontext (fun a => qprod a b)
| QCProd2 a : qcontext (fun b => qprod a b)
| QCSum1 b : qcontext (fun a => qsum true a b)
| QCSum2 a : qcontext (fun b => qsum true a b)
| QCApp1 b : qcontext (fun a => qapp a b)
| QCApp2 a : qcontext (fun b => qapp a b)
| QCLet b : qcontext (fun a => qlet a b)
| QCSec : qcontext qsec
| QCIf l a b : qcontext (fun c => qif l c a b)
| QCOIf2 c b : qcontext (fun a => qif true c a b)
| QCOIf3 c a : qcontext (fun b => qif true c a b)
| QCPair1 b : qcontext (fun a => qpair a b)
| QCPair2 a : qcontext (fun b => qpair a b)
| QCProj l : qcontext (qproj l)
| QCInj l b ann : qcontext (qinj l b ann)
| QCOInj b v : qcontext (fun a => qinj true b (qraw a) v)
| QCCase l a b : qcontext (fun c => qcase l c a b)
| QCFold x : qcontext (qfold x)
| QCUnfold x : qcontext (qunfold x)
| QCTape : qcontext qtape
| QCMux1 a b : qcontext (fun c => qmux c a b)
| QCMux2 c b : qcontext (fun a => qmux c a b)
| QCMux3 c a : qcontext (fun b => qmux c a b).

Variant qelim : (qterm -> qterm) -> Prop :=
| QEApp v : qelim (fun e => qapp e v)
| QESec : qelim qsec
| QEIf a b : qelim (fun c => qif false c a b)
| QEProj b : qelim (qproj b)
| QECase a b : qelim (fun c => qcase false c a b)
| QEUnfold x : qelim (qunfold x).

Section QuotedStep.
Context (Σ : gctx).
Local Notation conv := (code_conv (coded_globals Σ)).

Inductive qstep : qterm -> qterm -> Prop :=
| QSApp l ann e v : qstep (qapp (qabs l ann e) v) (qbeta e v)
| QSLet v e : qstep (qlet v e) (qbeta e v)
| QSIf b t u : qstep (qif false (qlit b) t u) (if b then t else u)
| QSCase b ann v a c : qstep (qcase false (qinj false b ann v) a c) (if b then qbeta a v else qbeta c v)
| QSProj b t u : qstep (qproj b (qpair t u)) (if b then t else u)
| QSUnfold x y v : qstep (qunfold x (qfold y v)) v
| QSFun x T e : Σ !! x = Some (DFun T e) -> qstep (qglobal x) (qenclose cfree e)
| QSOADT x y τ e v : Σ !! x = Some (DOADT y τ e) ->
    qstep (qapp (qglobal x) v) (qbeta (qenclose (bind_code cfree y) e) v)
| QSSec b : qstep (qsec (qlit b)) (qblit b)
| QSOInj b ann v : qotval ann -> qwval v -> qstep (qinj true b ann v) (qbinj b ann v)
| QSMux b t u : qstep (qmux (qblit b) t u) (if b then t else u)
| QSOCase b P Q v a c d1 d2 : qovalty d1 P -> qovalty d2 Q ->
    qstep (qcase true (qbinj b (ty_sum true P Q) v) a c)
      (qchoice b (qbeta a (if b then v else d1)) (qbeta c (if b then d2 else v)))
| QSTapeIf b a c : qstep (qtape (qchoice b a c)) (qmux (qblit b) (qtape a) (qtape c))
| QSTapePair a b : qstep (qtape (qpair a b)) (qpair (qtape a) (qtape b))
| QSTapeUnit : qstep (qtape qunit) qunit
| QSTapeBoxLit b : qstep (qtape (qblit b)) (qblit b)
| QSTapeBoxInj b a v : qstep (qtape (qbinj b a v)) (qbinj b a v)
| QSChoice b a c F : qelim F -> qstep (F (qchoice b a c)) (qchoice b (F a) (F c))
| QSCtx F a b : qcontext F -> coherent a -> coherent b -> conv (qcode a) (qcode b) ->
    qstep a b -> qstep (F a) (F b).
End QuotedStep.

Local Ltac qcontext_case F := exists F; split; [constructor|intros; reflexivity].

Local Lemma quote_context F : ectx F ->
  exists G, qcontext G /\ forall t, qenclose cfree (F t) = G (qenclose cfree t).
Proof.
  destruct 1.
  - qcontext_case (fun a => qprod a (qenclose cfree τ2)).
  - qcontext_case (fun b => qprod (qenclose cfree ω1) b).
  - qcontext_case (fun a => qsum true a (qenclose cfree τ2)).
  - qcontext_case (fun b => qsum true (qenclose cfree ω1) b).
  - qcontext_case (fun a => qapp a (qenclose cfree v2)).
  - qcontext_case (fun b => qapp (qenclose cfree e1) b).
  - qcontext_case (fun a => qlet a (qenclose (bind_code cfree x) e2)).
  - qcontext_case qsec.
  - qcontext_case (fun c => qif false c (qenclose cfree e1) (qenclose cfree e2)).
  - qcontext_case (fun c => qif true c (qenclose cfree e1) (qenclose cfree e2)).
  - qcontext_case (fun a => qif true (qenclose cfree v0) a (qenclose cfree e2)).
  - qcontext_case (fun b => qif true (qenclose cfree v0) (qenclose cfree v1) b).
  - qcontext_case (fun a => qpair a (qenclose cfree e2)).
  - qcontext_case (fun b => qpair (qenclose cfree v1) b).
  - qcontext_case (qproj b).
  - qcontext_case (qinj false b (quote cfree τ)).
  - qcontext_case (fun a => qinj true b (qraw a) (qenclose cfree e)).
  - qcontext_case (qinj true b (quote cfree ω)).
  - qcontext_case (fun c => qcase false c (qenclose (bind_code cfree x) e1) (qenclose (bind_code cfree y) e2)).
  - qcontext_case (fun c => qcase true c (qenclose (bind_code cfree x) e1) (qenclose (bind_code cfree y) e2)).
  - qcontext_case (qfold X).
  - qcontext_case (qunfold X).
  - qcontext_case qtape.
  - qcontext_case (fun c => qmux c (qenclose cfree e1) (qenclose cfree e2)).
  - qcontext_case (fun a => qmux (qenclose cfree v0) a (qenclose cfree e2)).
  - qcontext_case (fun b => qmux (qenclose cfree v0) (qenclose cfree v1) b).
Qed.

Local Lemma quote_elim F : lectx F ->
  exists G, qelim G /\ forall t, qenclose cfree (F t) = G (qenclose cfree t).
Proof.
  destruct 1.
  - qcontext_case (fun x => qapp x (qenclose cfree v2)).
  - qcontext_case qsec.
  - qcontext_case (fun c => qif false c (qenclose cfree e1) (qenclose cfree e2)).
  - qcontext_case (qproj b).
  - qcontext_case (fun c => qcase false c (qenclose (bind_code cfree x) e1) (qenclose (bind_code cfree y) e2)).
  - qcontext_case (qunfold X).
Qed.

Local Lemma oval_as_wval v : oval v -> wval v.
Proof. induction 1; eauto using wval. Qed.

Local Lemma lift_source_step Σ a b : gctx_typing Σ -> step Σ a b ->
  qstep Σ (qenclose cfree a) (qenclose cfree b).
Proof.
  intros HG Hs. induction Hs.
  - rewrite <- qenclose_beta. apply (QSApp Σ l (quote cfree τ) (qenclose (bind_code cfree x) e) (qenclose cfree v)).
  - rewrite <- qenclose_beta. apply (QSLet Σ (qenclose cfree v) (qenclose (bind_code cfree x) e)).
  - destruct b; [apply (QSIf Σ true (qenclose cfree e1) (qenclose cfree e2))|apply (QSIf Σ false (qenclose cfree e1) (qenclose cfree e2))].
  - destruct b; rewrite <- qenclose_beta; [apply (QSCase Σ true (quote cfree τ) (qenclose cfree v) (qenclose (bind_code cfree x) e1) (qenclose (bind_code cfree y) e2))|apply (QSCase Σ false (quote cfree τ) (qenclose cfree v) (qenclose (bind_code cfree x) e1) (qenclose (bind_code cfree y) e2))].
  - destruct b; [apply (QSProj Σ true (qenclose cfree v1) (qenclose cfree v2))|apply (QSProj Σ false (qenclose cfree v1) (qenclose cfree v2))].
  - apply (QSUnfold Σ X X' (qenclose cfree v)).
  - now apply (QSFun Σ x T e).
  - rewrite <- qenclose_beta. now apply (QSOADT Σ X x τ' τ (qenclose cfree v)).
  - apply (QSSec Σ b).
  - apply (QSOInj Σ b (quote cfree ω) (qenclose cfree v)).
    + rewrite quote_obliv_code by assumption. now apply quote_obliv_type.
    + now apply quote_wval, oval_as_wval.
  - destruct b; [apply (QSMux Σ true (qenclose cfree v1) (qenclose cfree v2))|apply (QSMux Σ false (qenclose cfree v1) (qenclose cfree v2))].
  - pose proof (proj2 (ovalty_shape _ _ H0)) as W1.
    pose proof (proj2 (ovalty_shape _ _ H1)) as W2.
    change (qstep Σ (qcase true (qbinj b (ty_sum true (quote cfree ω1) (quote cfree ω2)) (qenclose cfree v))
        (qenclose (bind_code cfree x) e1) (qenclose (bind_code cfree y) e2))
      (qchoice b (qenclose cfree (if b then subst x v e1 else subst x v1 e1))
                 (qenclose cfree (if b then subst y v2 e2 else subst y v e2)))).
    rewrite (quote_obliv_code _ _ W1), (quote_obliv_code _ _ W2).
    destruct b; rewrite <- !qenclose_beta;
      [eapply (QSOCase Σ true)|eapply (QSOCase Σ false)]; eauto using quote_obliv_payload.
  - apply (QSTapeIf Σ b (qenclose cfree v1) (qenclose cfree v2)).
  - apply (QSTapePair Σ (qenclose cfree v1) (qenclose cfree v2)).
  - apply QSTapeUnit.
  - apply (QSTapeBoxLit Σ b).
  - apply (QSTapeBoxInj Σ b (quote cfree ω) (qenclose cfree v)).
  - destruct (quote_elim _ H) as [F [HF E]].
    rewrite E. change (qstep Σ (F (qchoice b (qenclose cfree v1) (qenclose cfree v2)))
      (qchoice b (qenclose cfree (ℇ v1)) (qenclose cfree (ℇ v2)))).
    rewrite !E. now apply QSChoice.
  - destruct (quote_context _ H) as [F [HF E]].
    rewrite !E. apply QSCtx; try assumption; try (apply coherent_enclose, lexical_free).
    now apply step_code.
Qed.

(* Inversion of quoted typing and conversion. *)

Section QuotedPreservation.
Context (Σ : gctx) (HG : gctx_typing Σ).
Local Notation conv := (code_conv (coded_globals Σ)).
Local Notation red := (rtc (code_par (coded_globals Σ))).

Inductive qdirect : qctx -> qterm -> bool -> code_expr -> Prop :=
| QDVar Γ i l A : Γ i = Some (l, A) -> qdirect Γ (qvar i) l A
| QDUnit Γ : qdirect Γ qunit false ty_unit
| QDLit Γ b : qdirect Γ (qlit b) false (ty_bool false)
| QDFun Γ x l τ e : Σ !! x = Some (DFun (l, τ) e) -> qdirect Γ (qglobal x) l (encode cfree τ)
| QDAbs Γ a e l m A B :
    qtyping Σ (push_qctx Γ m A) e l B -> qdirect Γ (qabs m a e) l (ty_pi m A B)
| QDLet Γ a e l m A B :
    qtyping Σ Γ a l A -> qtyping Σ (push_qctx Γ l A) e m B ->
    qdirect Γ (qlet a e) (orb l m) (feed B (qcode a))
| QDApp Γ e a l m A B :
    qtyping Σ Γ e l (ty_pi m A B) -> qtyping Σ Γ a m A ->
    qdirect Γ (qapp e a) l (feed B (qcode a))
| QDPair Γ a b l m A B :
    qtyping Σ Γ a l A -> qtyping Σ Γ b m B -> qdirect Γ (qpair a b) (orb l m) (ty_prod A B)
| QDProj Γ b a l A B :
    qtyping Σ Γ a l (ty_prod A B) -> qdirect Γ (qproj b a) l (if b then A else B)
| QDPubInj Γ (b : bool) ann v l A B :
    qtyping Σ Γ v l (if b then A else B) -> qdirect Γ (qinj false b ann v) l (ty_sum false A B)
| QDIfDep Γ c a b l m B :
    qtyping Σ Γ c false (ty_bool false) -> qtyping Σ Γ a l (feed B (cbit true)) ->
    qtyping Σ Γ b m (feed B (cbit false)) -> qdirect Γ (qif false c a b) (orb l m) (feed B (qcode c))
| QDIf Γ c a b n l m B :
    qtyping Σ Γ c n (ty_bool false) -> qtyping Σ Γ a l B -> qtyping Σ Γ b m B ->
    qdirect Γ (qif false c a b) (orb (orb n l) m) B
| QDCaseDep Γ c a b l m A B R :
    qtyping Σ Γ c false (ty_sum false A B) ->
    qtyping Σ (push_qctx Γ false A) a l (left_branch true R) ->
    qtyping Σ (push_qctx Γ false B) b m (left_branch false R) ->
    qdirect Γ (qcase false c a b) (orb l m) (feed R (qcode c))
| QDCase Γ c a b n l m A B R :
    qtyping Σ Γ c n (ty_sum false A B) ->
    qtyping Σ (push_qctx Γ n A) a l (rename S R) -> qtyping Σ (push_qctx Γ n B) b m (rename S R) ->
    qdirect Γ (qcase false c a b) (orb (orb n l) m) R
| QDFold Γ x e l τ : Σ !! x = Some (DADT τ) ->
    qtyping Σ Γ e l (encode cfree τ) -> qdirect Γ (qfold x e) l (cglobal x)
| QDUnfold Γ x e l τ : Σ !! x = Some (DADT τ) ->
    qtyping Σ Γ e l (cglobal x) -> qdirect Γ (qunfold x e) l (encode cfree τ)
| QDSec Γ e l : qtyping Σ Γ e l (ty_bool false) -> qdirect Γ (qsec e) l (ty_bool true)
| QDMux Γ c a b A :
    qtyping Σ Γ c false (ty_bool true) -> qtyping Σ Γ a false A -> qtyping Σ Γ b false A ->
    obliv_convert Σ A -> qdirect Γ (qmux c a b) false A
| QDOInj Γ (b : bool) ann v A B :
    qkinding Σ Γ ann -> conv (qcode ann) (ty_sum true A B) -> qtyping Σ Γ v false (if b then A else B) ->
    qdirect Γ (qinj true b (qraw ann) v) false (ty_sum true A B)
| QDOIf Γ c a b l m A :
    qtyping Σ Γ c false (ty_bool true) -> qtyping Σ Γ a l A -> qtyping Σ Γ b m A ->
    qdirect Γ (qif true c a b) true A
| QDOCase Γ c a b l m A B R :
    qtyping Σ Γ c false (ty_sum true A B) ->
    qtyping Σ (push_qctx Γ false A) a l (rename S R) -> qtyping Σ (push_qctx Γ false B) b m (rename S R) ->
    qdirect Γ (qcase true c a b) true R
| QDTape Γ e l A : qtyping Σ Γ e l A -> obliv_convert Σ A -> qdirect Γ (qtape e) false A
| QDBoxLit Γ b : qdirect Γ (qblit b) false (ty_bool true)
| QDBoxInj Γ b a v : qovalty (qbinj b a v) a -> qdirect Γ (qbinj b a v) false a.

Local Lemma weak_label_refl l : weak_label l l.
Proof. now destruct l. Qed.

Local Lemma weak_label_trans l m n : weak_label l m -> weak_label m n -> weak_label l n.
Proof. destruct l, m, n; compute; intuition congruence. Qed.

Local Lemma qdirect_type Γ e l A : qdirect Γ e l A -> qtyping Σ Γ e l A.
Proof. destruct 1; eauto with qt. Qed.

Local Lemma qtype_direct Γ e l A : qtyping Σ Γ e l A ->
  exists m B, qdirect Γ e m B /\ weak_label m l /\ conv B A.
Proof.
  induction 1; try solve [eexists _, _; split; [econstructor; eassumption|split; [apply weak_label_refl|apply code_conv_refl]]].
  destruct IHqtyping as [l0 [T [Hd [Hl HT]]]].
  exists l0, T. repeat split; eauto using weak_label_trans, cv_trans.
Qed.

Local Lemma qtype_cast Γ e l m A B : qtyping Σ Γ e l A -> weak_label l m -> conv A B -> qtyping Σ Γ e m B.
Proof. intros; eauto with qt. Qed.

Local Lemma qt_convert Γ e l A B : qtyping Σ Γ e l A -> conv A B -> qtyping Σ Γ e l B.
Proof. intros; eapply qtype_cast; eauto using weak_label_refl. Qed.

Local Lemma qt_weak Γ e l m A : qtyping Σ Γ e l A -> weak_label l m -> qtyping Σ Γ e m A.
Proof. intros; eapply qtype_cast; eauto using code_conv_refl. Qed.

Local Lemma tags_compatible k k' a b a' b' :
  conv (rnode2 k a b) (rnode2 k' a' b') -> k = k' /\ conv a a' /\ conv b b'.
Proof.
  intros [t [H H']].
  destruct (tag_two_red _ _ _ _ _ H) as [u [v [-> [R1 R2]]]].
  destruct (tag_two_red _ _ _ _ _ H') as [u' [v' [E [R1' R2']]]].
  inversion E; subst. split; [reflexivity|]. split; [exists u'|exists v']; auto.
Qed.

Local Lemma lam_conv a b : conv (clam a) (clam b) -> conv a b.
Proof.
  enough (forall x t, red (clam x) t -> exists u, t = clam u /\ red x u).
  { intros [u [Ha Hb]]. destruct (H _ _ Ha) as [a' [-> R1]].
    destruct (H _ _ Hb) as [b' [E R2]]. injection E as <-. exists a'; auto. }
  intros x t Hs. remember (clam x) as f eqn:E in Hs. revert x E.
  induction Hs; intros x0 ->.
  - exists x0; eauto using rtc_refl.
  - destruct (par_lam_shape _ _ _ H) as [u [-> Hu]].
    destruct (IHHs _ eq_refl) as [u' [-> Hu']]. exists u'. split; [reflexivity|eapply rtc_l; eassumption].
Qed.

Local Lemma pi_conv l m A B C D :
  conv (ty_pi l A B) (ty_pi m C D) -> l = m /\ conv A C /\ conv B D.
Proof.
  intro H. apply tags_compatible in H as [Hl [HC HD]].
  split; [destruct l, m; congruence|]. split; [assumption|now apply lam_conv].
Qed.

Local Lemma prod_conv A B C D : conv (ty_prod A B) (ty_prod C D) -> conv A C /\ conv B D.
Proof. intro H; apply tags_compatible in H; tauto. Qed.

Local Lemma sum_conv l m A B C D : conv (ty_sum l A B) (ty_sum m C D) -> l = m /\ conv A C /\ conv B D.
Proof. intro H; apply tags_compatible in H as [Hl HR]. split; [destruct l, m; congruence|assumption]. Qed.

Local Lemma nominal_red x τ t : Σ !! x = Some (DADT τ) -> red (cglobal x) t -> t = cglobal x.
Proof.
  intros Hd H. remember (cglobal x) as a eqn:E in H. induction H; [exact E|subst x0].
  apply global_one_par in H as [He|He]; [auto|]. unfold coded_globals in He. now rewrite Hd in He.
Qed.

Local Lemma nominal_conv x y τ τ' : Σ !! x = Some (DADT τ) -> Σ !! y = Some (DADT τ') ->
  conv (cglobal x) (cglobal y) -> x = y.
Proof.
  intros H H' [t [Rt Rt']]. pose proof (nominal_red _ _ _ H Rt).
  pose proof (nominal_red _ _ _ H' Rt'). congruence.
Qed.

Local Lemma canonical_par A u : qotval A -> code_par (coded_globals Σ) A u -> u = A.
Proof.
  induction 1 in u |- *; intro Hpar.
  - now apply atom_tag_par in Hpar.
  - now apply atom_tag_par in Hpar.
  - destruct (tag_two_par _ _ _ _ _ Hpar) as [a' [b' [-> [Ha Hb]]]].
    now rewrite (IHqotval1 _ Ha), (IHqotval2 _ Hb).
  - destruct (tag_two_par _ _ _ _ _ Hpar) as [a' [b' [-> [Ha Hb]]]].
    now rewrite (IHqotval1 _ Ha), (IHqotval2 _ Hb).
Qed.

Local Lemma canonical_red A t : qotval A -> red A t -> t = A.
Proof. intros HA Hr. induction Hr; [reflexivity|]. rewrite (canonical_par _ _ HA H) in *. auto. Qed.

Local Lemma canonical_conv A B : qotval A -> qotval B -> conv A B -> A = B.
Proof. intros HA HB [D [R1 R2]]. pose proof (canonical_red _ _ HA R1). pose proof (canonical_red _ _ HB R2). congruence. Qed.

Local Lemma qcanon_coherent a : qotval a -> forget a = a.
Proof. induction 1; autorewrite with qforget; congruence. Qed.

Local Lemma coherent_canon_code a A : coherent a -> qraw a = A -> qotval A -> qcode a = A.
Proof. unfold coherent. intros <- -> ?. now apply qcanon_coherent. Qed.

Local Lemma qterm_ext a b : qraw a = qraw b -> qcode a = qcode b -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

End QuotedPreservation.

Local Ltac qterm_injections :=
  repeat match goal with
  | H : qraw ?a = qraw ?b, H' : qcode ?a = qcode ?b |- _ =>
    let E := fresh in assert (a = b) as E by (eapply qterm_ext; eassumption);
    clear H H'; try subst a; try subst b
  end.

(* Equality of runtime heads is checked through the distinct constructor tags. *)
Local Ltac tag_eq :=
  repeat match goal with
  | H : context [ctag (if ?l then _ else _)] |- _ =>
      is_var l; destruct l; cbn in H; try discriminate H
  | H : (if ?l then _ else _) = ?rhs |- _ =>
      let T := type of rhs in unify T nat;
      is_var l; destruct l; cbn in H; try discriminate H
  | H : ?lhs = (if ?l then _ else _) |- _ =>
      let T := type of lhs in unify T nat;
      is_var l; destruct l; cbn in H; try discriminate H
  end.

Local Ltac qview H :=
  let label := fresh "label" in let shape := fresh "shape" in
  let view := fresh "view" in let Le := fresh "Le" in let Cv := fresh "Cv" in
  destruct (qtype_direct _ _ _ _ _ H) as [label [shape [view [Le Cv]]]];
  inversion view; subst; clear view;
  try discriminate; tag_eq; try discriminate; simplify_eq; qterm_injections.

Local Ltac qkind_view H :=
  inversion H; subst; clear H; try discriminate; tag_eq; try discriminate;
    simplify_eq; qterm_injections.

Section QuotedViews.
Context (Σ : gctx).
Local Notation conv := (code_conv (coded_globals Σ)).

Local Lemma pair_view Γ a b l T : qtyping Σ Γ (qpair a b) l T ->
  exists m n A B, qtyping Σ Γ a m A /\ qtyping Σ Γ b n B /\
    weak_label (orb m n) l /\ conv (ty_prod A B) T.
Proof. intros H; qview H. eauto 10. Qed.

Local Lemma app_view Γ a b l T : qtyping Σ Γ (qapp a b) l T ->
  exists m n A B, qtyping Σ Γ a m (ty_pi n A B) /\ qtyping Σ Γ b n A /\
    weak_label m l /\ conv (feed B (qcode b)) T.
Proof. intros H; qview H. eauto 10. Qed.

Local Lemma abs_view Γ p ann e l T : qtyping Σ Γ (qabs p ann e) l T ->
  exists m A B, qtyping Σ (push_qctx Γ p A) e m B /\ weak_label m l /\ conv (ty_pi p A B) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma let_view Γ a b l T : qtyping Σ Γ (qlet a b) l T ->
  exists m n A B, qtyping Σ Γ a m A /\ qtyping Σ (push_qctx Γ m A) b n B /\ weak_label (orb m n) l /\ conv (feed B (qcode a)) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma proj_view Γ b a l T : qtyping Σ Γ (qproj b a) l T ->
  exists m A B, qtyping Σ Γ a m (ty_prod A B) /\ weak_label m l /\ conv (if b then A else B) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma inj_view Γ b ann a l T : qtyping Σ Γ (qinj false b ann a) l T ->
  exists m A B, qtyping Σ Γ a m (if b then A else B) /\ weak_label m l /\ conv (ty_sum false A B) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma oinj_view Γ b ann a l T : qtyping Σ Γ (qinj true b ann a) l T ->
  exists k A B, qraw k = ann /\ qkinding Σ Γ k /\ conv (qcode k) (ty_sum true A B) /\ qtyping Σ Γ a false (if b then A else B) /\ conv (ty_sum true A B) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma fold_view Γ x a l T : qtyping Σ Γ (qfold x a) l T ->
  exists m τ, Σ !! x = Some (DADT τ) /\ qtyping Σ Γ a m (encode cfree τ) /\ weak_label m l /\ conv (cglobal x) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma unfold_view Γ x a l T : qtyping Σ Γ (qunfold x a) l T ->
  exists m τ, Σ !! x = Some (DADT τ) /\ qtyping Σ Γ a m (cglobal x) /\ weak_label m l /\ conv (encode cfree τ) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma fun_view Γ x l T : qtyping Σ Γ (qglobal x) l T ->
  exists m τ e, Σ !! x = Some (DFun (m,τ) e) /\ weak_label m l /\ conv (encode cfree τ) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma sec_view Γ a l T : qtyping Σ Γ (qsec a) l T ->
  exists m, qtyping Σ Γ a m (ty_bool false) /\ weak_label m l /\ conv (ty_bool true) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma mux_view Γ c a b l T : qtyping Σ Γ (qmux c a b) l T ->
  exists A, qtyping Σ Γ c false (ty_bool true) /\ qtyping Σ Γ a false A /\ qtyping Σ Γ b false A /\ obliv_convert Σ A /\ conv A T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma oif_view Γ c a b l T : qtyping Σ Γ (qif true c a b) l T ->
  exists m n A, qtyping Σ Γ c false (ty_bool true) /\ qtyping Σ Γ a m A /\ qtyping Σ Γ b n A /\ weak_label true l /\ conv A T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma ocase_view Γ c a b l T : qtyping Σ Γ (qcase true c a b) l T ->
  exists m n A B R, qtyping Σ Γ c false (ty_sum true A B) /\ qtyping Σ (push_qctx Γ false A) a m (rename S R) /\ qtyping Σ (push_qctx Γ false B) b n (rename S R) /\ weak_label true l /\ conv R T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma tape_view Γ a l T : qtyping Σ Γ (qtape a) l T ->
  exists m A, qtyping Σ Γ a m A /\ obliv_convert Σ A /\ conv A T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma box_view Γ b A a l T : qtyping Σ Γ (qbinj b A a) l T ->
  qovalty (qbinj b A a) A /\ conv A T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma boxlit_view Γ b l T : qtyping Σ Γ (qblit b) l T ->
  conv (ty_bool true) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma lit_view Γ b l T : qtyping Σ Γ (qlit b) l T ->
  conv (ty_bool false) T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma unit_view Γ l T : qtyping Σ Γ (qunit) l T ->
  conv ty_unit T.
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma if_view Γ c a b l T : qtyping Σ Γ (qif false c a b) l T ->
  (exists m n B, qtyping Σ Γ c false (ty_bool false) /\ qtyping Σ Γ a m (feed B (cbit true)) /\ qtyping Σ Γ b n (feed B (cbit false)) /\ weak_label (orb m n) l /\ conv (feed B (qcode c)) T) \/
  (exists p m n B, qtyping Σ Γ c p (ty_bool false) /\ qtyping Σ Γ a m B /\ qtyping Σ Γ b n B /\ weak_label (orb (orb p m) n) l /\ conv B T).
Proof. intros H; qview H; eauto 14. Qed.

Local Lemma case_view Γ c a b l T : qtyping Σ Γ (qcase false c a b) l T ->
  (exists m n A B R, qtyping Σ Γ c false (ty_sum false A B) /\ qtyping Σ (push_qctx Γ false A) a m (left_branch true R) /\ qtyping Σ (push_qctx Γ false B) b n (left_branch false R) /\ weak_label (orb m n) l /\ conv (feed R (qcode c)) T) \/
  (exists p m n A B R, qtyping Σ Γ c p (ty_sum false A B) /\ qtyping Σ (push_qctx Γ p A) a m (rename S R) /\ qtyping Σ (push_qctx Γ p B) b n (rename S R) /\ weak_label (orb (orb p m) n) l /\ conv R T).
Proof. intros H; qview H; eauto 14. Qed.

End QuotedViews.

(* Safe weak values at oblivious types have canonical payloads. *)

Section QuotedValues.
Context (Σ : gctx) (HG : gctx_typing Σ).
Local Notation conv := (code_conv (coded_globals Σ)).

Local Lemma qovalty_type q A : qovalty q A -> qotval A.
Proof. intros H. now apply closed_qovalty in H as []. Qed.

Local Lemma weak_false m : weak_label m false -> m = false.
Proof. destruct m; compute; congruence. Qed.
Local Lemma weak_true m : weak_label true m -> m = true.
Proof. destruct m; compute; congruence. Qed.
Local Lemma weak_to_true m : weak_label m true.
Proof. now destruct m. Qed.
Local Lemma weak_or_left m n : weak_label m (orb m n).
Proof. now destruct m, n. Qed.
Local Lemma weak_or_right m n : weak_label n (orb m n).
Proof. now destruct m, n. Qed.
Local Lemma qotval_obliv A : qotval A -> obliv_code Σ A.
Proof. induction 1; eauto using obliv_code. Qed.
Local Lemma qotval_convert A : qotval A -> obliv_convert Σ A.
Proof. intros H. exists A. split; [now apply qotval_obliv|apply code_conv_refl]. Qed.

Local Lemma ready_qoval Γ v T : qwval v -> qtyping Σ Γ v false T -> obliv_convert Σ T ->
  exists A, qovalty v A /\ conv T A.
Proof.
  intros Hv. revert T. induction Hv; intros T Ht Ho.
  - exists ty_unit; split; [constructor|]. apply code_conv_sym; eapply unit_view; eassumption.
  - exfalso. apply (no_obliv_tag Σ HG 2 ltac:(lia) ltac:(lia)).
    eapply obliv_convert_trans; [eapply lit_view; eassumption|assumption].
  - destruct (pair_view _ _ _ _ _ _ Ht) as [m [n [A [B [Ha [Hb [Hl HC]]]]]]].
    apply weak_false in Hl. apply Bool.orb_false_iff in Hl as [-> ->].
    assert (obliv_convert Σ (ty_prod A B)) as OP by (eapply obliv_convert_trans; eassumption).
    apply (obliv_convert_prod Σ HG) in OP as [OA OB].
    destruct (IHHv1 A Ha OA) as [A' [HA CA]]. destruct (IHHv2 B Hb OB) as [B' [HB CB]].
    exists (ty_prod A' B'). split; [now constructor|].
    eapply cv_trans; [apply code_conv_sym; exact HC|now apply obs_tag_congr].
  - destruct (abs_view _ _ _ _ _ _ _ Ht) as [m [A [B [H [Hl HC]]]]].
    assert (obliv_convert Σ (ty_pi l A B)) as O by (eapply obliv_convert_trans; eassumption).
    exfalso. destruct l.
    + exact (no_obliv_tag_two Σ HG 6 A (clam B) ltac:(lia) ltac:(lia) O).
    + exact (no_obliv_tag_two Σ HG 7 A (clam B) ltac:(lia) ltac:(lia) O).
  - destruct (inj_view _ _ _ _ _ _ _ Ht) as [m [A [B [H [Hl HC]]]]].
    assert (obliv_convert Σ (ty_sum false A B)) as O by (eapply obliv_convert_trans; eassumption).
    exfalso. exact (no_obliv_tag_two Σ HG 5 A B ltac:(lia) ltac:(lia) O).
  - destruct (fold_view _ _ _ _ _ _ Ht) as [m [τ [HD [H [Hl HC]]]]].
    exfalso. apply (no_obliv_global Σ HG _ _ HD). eapply obliv_convert_trans; eassumption.
  - exists (ty_bool true); split; [constructor|]. apply code_conv_sym; eapply boxlit_view; eassumption.
  - apply box_view in Ht as [H Hc]. exists a. split; [assumption|now apply code_conv_sym].
  - destruct (oif_view _ _ _ _ _ _ _ Ht) as [m [n [A [_ [_ [_ [Hl _]]]]]]].
    apply weak_false in Hl. discriminate.
Qed.

Local Lemma ready_exact_oval Γ v T : qotval T -> qwval v -> qtyping Σ Γ v false T -> qovalty v T.
Proof.
  intros HC HV HT. destruct (ready_qoval _ _ _ HV HT (qotval_convert _ HC)) as [A [HA Hconv]].
  assert (T = A) by (apply (canonical_conv Σ); eauto using qovalty_type).
  now subst.
Qed.

Local Lemma obliv_sum_type T A B : qotval T -> conv T (ty_sum true A B) ->
  exists X Y, T = ty_sum true X Y /\ qotval X /\ qotval Y /\ conv X A /\ conv Y B.
Proof.
  intros Hv Hc. destruct Hc as [u [R1 R2]].
  pose proof (canonical_red _ _ _ Hv R1) as E. subst u.
  destruct (tag_two_red _ _ _ _ _ R2) as [X [Y [E [HX HY]]]].
  change (T = ty_sum true X Y) in E. subst T.
  inversion Hv; subst; try discriminate. exists X, Y; repeat split; try assumption.
  - exists X; split; [constructor|assumption].
  - exists Y; split; [constructor|assumption].
Qed.

Local Lemma kind_of_box Γ b X Y v l A :
  qtyping Σ Γ (qbinj b (ty_sum true X Y) v) l A ->
  qovalty v (if b then X else Y) /\ qotval X /\ qotval Y /\ conv (ty_sum true X Y) A.
Proof.
  intro H. apply box_view in H as [HV HC].
  inversion HV; subst; try discriminate;
    repeat match goal with H : context [ctag (if ?k then _ else _)] |- _ => is_var k; destruct k; cbn in H; try discriminate end;
    simplify_eq; qterm_injections; destruct b; cbn in *; intuition eauto using qovalty_type.
Qed.
End QuotedValues.

Section QuotedContexts.
Context (Σ : gctx) (HG : gctx_typing Σ).
Local Notation conv := (code_conv (coded_globals Σ)).

Local Lemma weak_label_false l : weak_label false l.
Proof. reflexivity. Qed.

Local Lemma conv_feed A B v w : conv A B -> conv v w -> conv (feed A v) (feed B w).
Proof.
  intros H H'. unfold feed. apply code_conv_inst; [apply globals_closing|exact H|].
  now intros [|i]; [|apply code_conv_refl].
Qed.

Local Lemma conv_feed_step B a b T : conv a b -> conv (feed B a) T -> conv (feed B b) T.
Proof.
  intros C H. eapply cv_trans; [|exact H]. apply conv_feed; [apply code_conv_refl|now apply code_conv_sym].
Qed.

Local Lemma update_context_typing F a b : qcontext F -> coherent a ->
  conv (qcode a) (qcode b) ->
  (forall Γ l A, qtyping Σ Γ a l A -> qtyping Σ Γ b l A) ->
  (forall Γ, qkinding Σ Γ a -> qkinding Σ Γ b) ->
  forall Γ l A, qtyping Σ Γ (F a) l A -> qtyping Σ Γ (F b) l A.
Proof.
  intros HF Ca C HT HK. destruct HF; intros Γ out T H.
  - qview H.
  - qview H.
  - qview H.
  - qview H.
  - destruct (app_view _ _ _ _ _ _ H) as [m [n [P [Q [Tf [Tv [Le Cv]]]]]]].
    eapply qtype_cast; [eapply QTApp with (A := P) (m := n); eauto|exact Le|exact Cv].
  - destruct (app_view _ _ _ _ _ _ H) as [m [n [P [Q [Tf [Tv [Le Cv]]]]]]].
    eapply qtype_cast; [eapply QTApp with (A := P) (m := n); eauto|exact Le|].
    eapply conv_feed_step; eassumption.
  - destruct (let_view _ _ _ _ _ _ H) as [m [n [P [Q [Tv [Tb [Le Cv]]]]]]].
    eapply qtype_cast; [eapply QTLet with (A := P); eauto|exact Le|].
    eapply conv_feed_step; eassumption.
  - destruct (sec_view _ _ _ _ _ H) as [m [Ha [Le Cv]]].
    eapply qtype_cast; [eapply QTSec; eauto|exact Le|exact Cv].
  - destruct l.
    + destruct (oif_view _ _ _ _ _ _ _ H) as [m [n [P [Tc [Ta [Tb [Le Cv]]]]]]].
      eapply qtype_cast; [eapply QTOIf; eauto|exact Le|exact Cv].
    + destruct (if_view _ _ _ _ _ _ _ H) as [[m [n [P [Tc [Ta [Tb [Le Cv]]]]]]] | [p [m [n [P [Tc [Ta [Tb [Le Cv]]]]]]]]].
      * eapply qtype_cast; [eapply QTIfDep; eauto|exact Le|].
        eapply conv_feed_step; eassumption.
      * eapply qtype_cast; [eapply QTIf; eauto|exact Le|exact Cv].
  - destruct (oif_view _ _ _ _ _ _ _ H) as [m [n [P [Tc [Ta [Tb [Le Cv]]]]]]].
    eapply qtype_cast; [eapply QTOIf; eauto|exact Le|exact Cv].
  - destruct (oif_view _ _ _ _ _ _ _ H) as [m [n [P [Tc [Ta [Tb [Le Cv]]]]]]].
    eapply qtype_cast; [eapply QTOIf; eauto|exact Le|exact Cv].
  - destruct (pair_view _ _ _ _ _ _ H) as [m [n [P [Q [Tx [Ty [Le Cv]]]]]]].
    eapply qtype_cast; [eapply QTPair; eauto|exact Le|exact Cv].
  - destruct (pair_view _ _ _ _ _ _ H) as [m [n [P [Q [Tx [Ty [Le Cv]]]]]]].
    eapply qtype_cast; [eapply QTPair; eauto|exact Le|exact Cv].
  - destruct (proj_view _ _ _ _ _ _ H) as [m [P [Q [Tx [Le Cv]]]]].
    eapply qtype_cast; [eapply QTProj with (A := P) (B := Q); eauto|exact Le|exact Cv].
  - destruct l.
    + destruct (oinj_view _ _ _ _ _ _ _ H) as [k [P [Q [E [K [A V]]]]]].
      subst ann. eapply qtype_cast; [eapply QTOInj with (ann := k) (A := P) (B := Q); intuition auto|apply weak_label_false|exact (proj2 V)].
    + destruct (inj_view _ _ _ _ _ _ _ H) as [m [P [Q [Tx [Le Cv]]]]].
      eapply qtype_cast; [eapply QTPubInj; eauto|exact Le|exact Cv].
  - destruct (oinj_view _ _ _ _ _ _ _ H) as [k [P [Q [E [K [A V]]]]]].
    assert (k = a) as -> by (eapply coherence_inj; [eapply (proj2 (qtyping_coherent Σ)); exact K|assumption|exact E]).
    eapply qtype_cast; [|apply weak_label_false|exact (proj2 V)].
    eapply QTOInj with (ann := b) (A := P) (B := Q); [eauto| |exact (proj1 V)].
    eapply cv_trans; [apply code_conv_sym; exact C|exact A].
  - destruct l.
    + destruct (ocase_view _ _ _ _ _ _ _ H) as [m [n [P [Q [R [Tc [Ta [Tb [Le Cv]]]]]]]]].
      eapply qtype_cast; [eapply QTOCase with (A := P) (B := Q); eauto|exact Le|exact Cv].
    + destruct (case_view _ _ _ _ _ _ _ H) as [[m [n [P [Q [R [Tc [Ta [Tb [Le Cv]]]]]]]]] | [p [m [n [P [Q [R [Tc [Ta [Tb [Le Cv]]]]]]]]]]].
      * eapply qtype_cast; [eapply QTCaseDep with (A := P) (B := Q); eauto|exact Le|].
        eapply conv_feed_step; eassumption.
      * eapply qtype_cast; [eapply QTCase with (A := P) (B := Q); eauto|exact Le|exact Cv].
  - destruct (fold_view _ _ _ _ _ _ H) as [m [τ [HD [Tx [Le Cv]]]]].
    eapply qtype_cast; [eapply QTFold; eauto|exact Le|exact Cv].
  - destruct (unfold_view _ _ _ _ _ _ H) as [m [τ [HD [Tx [Le Cv]]]]].
    eapply qtype_cast; [eapply QTUnfold; eauto|exact Le|exact Cv].
  - destruct (tape_view _ _ _ _ _ H) as [m [P [Tx [O Cv]]]].
    eapply qtype_cast; [eapply QTTape; eauto|apply weak_label_false|exact Cv].
  - destruct (mux_view _ _ _ _ _ _ _ H) as [P [Tc [Ta [Tb [O Cv]]]]].
    eapply qtype_cast; [eapply QTMux; eauto|apply weak_label_false|exact Cv].
  - destruct (mux_view _ _ _ _ _ _ _ H) as [P [Tc [Ta [Tb [O Cv]]]]].
    eapply qtype_cast; [eapply QTMux; eauto|apply weak_label_false|exact Cv].
  - destruct (mux_view _ _ _ _ _ _ _ H) as [P [Tc [Ta [Tb [O Cv]]]]].
    eapply qtype_cast; [eapply QTMux; eauto|apply weak_label_false|exact Cv].
Qed.
End QuotedContexts.

(* Quoted reduction preserves typing and kinding. *)

Section QuoteReduction.
Context (Σ : gctx) (HG : gctx_typing Σ).
Local Notation conv := (code_conv (coded_globals Σ)).

Local Lemma qt_of_ovalty Γ v A : qovalty v A -> qtyping Σ Γ v false A.
Proof.
  intro H. induction H.
  - apply QTUnit.
  - apply QTBoxLit.
  - exact (QTPair Σ Γ a b false false A B IHqovalty1 IHqovalty2).
  - apply QTBoxInj. now apply QOVSum.
Qed.

Local Lemma qfun_body Γ x l τ e : Σ !! x = Some (DFun (l,τ) e) ->
  qtyping Σ Γ (qenclose cfree e) l (encode cfree τ).
Proof.
  intro HE. pose proof (HG _ _ HE) as Hd. inversion Hd; subst.
  eapply (proj1 (translate_typing Σ HG)); eauto using consistent_empty.
Qed.

Local Lemma qoadt_body Γ X y τ e : Σ !! X = Some (DOADT y τ e) ->
  qkinding Σ (push_qctx Γ false (encode cfree τ)) (qenclose (bind_code cfree y) e).
Proof.
  intro HE. pose proof (HG _ _ HE) as Hd. inversion Hd; subst.
  source_fresh L (∅ : tctx) [e; τ] x HL HG' Hbound.
  rewrite <- (qenclose_open cfree y x e) by pick_bound Hbound.
  eapply (proj2 (translate_typing Σ HG)); [eauto| |now right].
  eapply consistent_open; auto using consistent_empty. pick_bound Hbound.
Qed.

Local Lemma choice_view_typed Γ b a c l T : qtyping Σ Γ (qchoice b a c) l T ->
  l = true /\ qtyping Σ Γ a l T /\ qtyping Σ Γ c l T.
Proof.
  intros H. apply oif_view in H as [m [n [A [Hc [Ha [Hb [Hl HC]]]]]]].
  apply weak_true in Hl as ->. split; [reflexivity|].
  split; eapply qtype_cast; eauto using weak_to_true.
Qed.

Local Lemma weak_middle a b c : weak_label b (orb (orb a b) c).
Proof. destruct a,b,c; reflexivity. Qed.
Local Lemma weak_last a b c : weak_label c (orb (orb a b) c).
Proof. destruct a,b,c; reflexivity. Qed.
Local Lemma reduce_context_choice F b a c : qelim F ->
  forall Γ l T, qtyping Σ Γ (F (qchoice b a c)) l T ->
  qtyping Σ Γ (qchoice b (F a) (F c)) l T.
Proof.
  destruct 1; intros Γ l T Ht.
  - apply app_view in Ht as [m [n [A [B [Hf [Ha [Hl HC]]]]]]].
    apply choice_view_typed in Hf as [-> [H1 H2]].
    eapply qtype_cast; [|exact Hl|exact HC].
    eapply QTOIf with (l := true) (m := true); [apply QTBoxLit| |];
      eapply QTApp with (A := A) (m := n); eassumption.
  - apply sec_view in Ht as [m [Hc [Hl HC]]].
    apply choice_view_typed in Hc as [-> [H1 H2]].
    eapply qtype_cast; [|exact Hl|exact HC].
    eapply QTOIf with (l := true) (m := true); [apply QTBoxLit|now apply QTSec|now apply QTSec].
  - apply if_view in Ht as [[m [n [B [Hc _]]]] | [p [m [n [B [Hc [H1 [H2 [Hl HC]]]]]]]]].
    + apply choice_view_typed in Hc as [E _]. discriminate.
    + apply choice_view_typed in Hc as [-> [Ha Hb]].
      eapply qtype_cast; [|exact Hl|exact HC].
      eapply QTOIf with (l := true) (m := true); [apply QTBoxLit| |];
        eapply QTIf with (n := true) (l := m) (m := n); eassumption.
  - apply proj_view in Ht as [m [A [B [Hc [Hl HC]]]]].
    apply choice_view_typed in Hc as [-> [Ha Hb]].
    eapply qtype_cast; [|exact Hl|exact HC].
    eapply QTOIf with (l := true) (m := true); [apply QTBoxLit| |];
      eapply QTProj with (A := A) (B := B); eassumption.
  - apply case_view in Ht as [[m [n [A [B [R [Hc _]]]]]] | [p [m [n [A [B [R [Hc [H1 [H2 [Hl HC]]]]]]]]]]].
    + apply choice_view_typed in Hc as [E _]. discriminate.
    + apply choice_view_typed in Hc as [-> [Ha Hb]].
      eapply qtype_cast; [|exact Hl|exact HC].
      eapply QTOIf with (l := true) (m := true); [apply QTBoxLit| |];
        eapply QTCase with (n := true) (l := m) (m := n) (A := A) (B := B); eassumption.
  - apply unfold_view in Ht as [m [τ [HD [Hc [Hl HC]]]]].
    apply choice_view_typed in Hc as [-> [Ha Hb]].
    eapply qtype_cast; [|exact Hl|exact HC].
    eapply QTOIf with (l := true) (m := true); [apply QTBoxLit| |];
      eapply QTUnfold; eassumption.
Qed.

Local Lemma reduce_tape_if Γ b a c l T :
  qtyping Σ Γ (qtape (qchoice b a c)) l T ->
  qtyping Σ Γ (qmux (qblit b) (qtape a) (qtape c)) l T.
Proof.
  intro H. apply tape_view in H as [m [A [H [O CV]]]].
  apply oif_view in H as [l1 [l2 [B [_ [H1 [H2 [_ C]]]]]]].
  eapply qtype_cast; [|apply weak_label_false|exact CV].
  apply QTMux; [apply QTBoxLit| | |exact O].
  - eapply QTTape; [exact (qt_convert Σ Γ a l1 B A H1 C)|exact O].
  - eapply QTTape; [exact (qt_convert Σ Γ c l2 B A H2 C)|exact O].
Qed.

Local Lemma reduce_tape_pair Γ a b l T :
  qtyping Σ Γ (qtape (qpair a b)) l T -> qtyping Σ Γ (qpair (qtape a) (qtape b)) l T.
Proof.
  intro H. apply tape_view in H as [m [A [H [O CV]]]].
  apply pair_view in H as [l1 [l2 [B [C [H1 [H2 [_ CO]]]]]]].
  assert (obliv_convert Σ (ty_prod B C)) as OA by (eapply obliv_convert_trans; eassumption).
  apply (obliv_convert_prod Σ HG) in OA as [O1 O2].
  eapply qtype_cast;
    [eapply QTPair with (l := false) (m := false); eapply QTTape; eassumption
    |apply weak_label_false|eapply cv_trans; eassumption].
Qed.

Local Lemma case_typed_payload Γ b ann v l A B :
  qtyping Σ Γ (qinj false b ann v) l (ty_sum false A B) ->
  qtyping Σ Γ v l (if b then A else B).
Proof.
  intro H. apply inj_view in H as [m [P [Q [Hv [Hl HC]]]]].
  apply sum_conv in HC as [_ [C1 C2]]. eapply qtype_cast; [exact Hv|exact Hl|destruct b; assumption].
Qed.

Local Lemma sum_tag_congr l A B X Y : conv A X -> conv B Y -> conv (ty_sum l A B) (ty_sum l X Y).
Proof. unfold ty_sum; apply obs_tag_congr. Qed.

Local Lemma quote_preservation t u : qstep Σ t u ->
  (forall Γ l A, qtyping Σ Γ t l A -> qtyping Σ Γ u l A) /\
  (forall Γ, qkinding Σ Γ t -> qkinding Σ Γ u).
Proof.
  induction 1; (split; [intros Δ out Tout Htype|intros Δ Hkind]).
  - match goal with H : qtyping _ _ _ _ _ |- _ => apply app_view in H as [p [n [A [B [Hfun [Ha [Hl C]]]]]]] end.
    apply abs_view in Hfun as [m [P [Q [Hb [Hl' C']]]]].
    apply pi_conv in C' as [-> [C1 C2]].
    eapply qtype_cast; [eapply qt_beta; [exact Hb|eapply qt_convert; [exact Ha|now apply code_conv_sym]]| |].
    + eapply weak_label_trans; eassumption.
    + eapply cv_trans; [apply conv_feed; [exact C2|apply code_conv_refl]|exact C].
  - qkind_view Hkind.
  - match goal with H : qtyping _ _ _ _ _ |- _ => apply let_view in H as [m [n [A [B [Hv [Hb [Hl C]]]]]]] end.
    eapply qtype_cast; [eapply qt_beta; eassumption|eapply weak_label_trans; [apply weak_or_right|exact Hl]|exact C].
  - qkind_view Hkind.
    eapply qk_beta; eassumption.
  - match goal with H : qtyping _ _ _ _ _ |- _ =>
      apply if_view in H as [[m [n [B [_ [Ht [Hu [Hl Cv]]]]]]] | [g [m [n [B [_ [Ht [Hu [Hl Cv]]]]]]]]]
    end.
    + destruct b.
      * eapply qtype_cast; [exact Ht|eapply weak_label_trans; [|exact Hl]; apply weak_or_left|exact Cv].
      * eapply qtype_cast; [exact Hu|eapply weak_label_trans; [|exact Hl]; apply weak_or_right|exact Cv].
    + destruct b.
      * eapply qtype_cast; [exact Ht|eapply weak_label_trans; [|exact Hl]; apply weak_middle|exact Cv].
      * eapply qtype_cast; [exact Hu|eapply weak_label_trans; [|exact Hl]; apply weak_last|exact Cv].
  - qkind_view Hkind.
    destruct b; assumption.
  - match goal with H : qtyping _ _ _ _ _ |- _ =>
      apply case_view in H as [[m [n [A1 [A2 [R [Hd [Hb1 [Hb2 [Hl Cv]]]]]]]]] | [p [m [n [A1 [A2 [R [Hd [Hb1 [Hb2 [Hl Cv]]]]]]]]]]]
    end; apply case_typed_payload in Hd; destruct b; cbn in *.
    + eapply qtype_cast; [eapply qt_beta; [exact Hb1|exact Hd]|eapply weak_label_trans; [apply weak_or_left|exact Hl]|now rewrite feed_case].
    + eapply qtype_cast; [eapply qt_beta; [exact Hb2|exact Hd]|eapply weak_label_trans; [apply weak_or_right|exact Hl]|now rewrite feed_case].
    + eapply qtype_cast; [eapply qt_beta; [exact Hb1|exact Hd]|eapply weak_label_trans; [apply weak_middle|exact Hl]|now rewrite feed_shift].
    + eapply qtype_cast; [eapply qt_beta; [exact Hb2|exact Hd]|eapply weak_label_trans; [apply weak_last|exact Hl]|now rewrite feed_shift].
  - qkind_view Hkind.
    match goal with H : qtyping _ _ ?scrut false (ty_sum false _ _) |- _ =>
      assert (scrut = qinj false b ann v) as -> by (apply qterm_ext; assumption);
      apply case_typed_payload in H
    end.
    destruct b; eapply qk_beta; eassumption.
  - match goal with H : qtyping _ _ _ _ _ |- _ => apply proj_view in H as [p [B [C [Hp [Hl Cv]]]]] end.
    apply pair_view in Hp as [m [n [P [Q [H1 [H2 [Hp Hc]]]]]]].
    apply prod_conv in Hc as [C1 C2].
    destruct b.
    + eapply qtype_cast; [exact H1|eapply weak_label_trans; [apply weak_or_left|eapply weak_label_trans; [exact Hp|exact Hl]]|eapply cv_trans; [exact C1|exact Cv]].
    + eapply qtype_cast; [exact H2|eapply weak_label_trans; [apply weak_or_right|eapply weak_label_trans; [exact Hp|exact Hl]]|eapply cv_trans; [exact C2|exact Cv]].
  - qkind_view Hkind.
  - match goal with H : qtyping _ _ _ _ _ |- _ => apply unfold_view in H as [m [τ [DX [Hx [Hl CV]]]]] end.
    apply fold_view in Hx as [n [τ' [DY [Hy [Hn CT]]]]].
    assert (y = x) by (eapply nominal_conv; eassumption). subst y. rewrite DX in DY. injection DY as <-.
    eapply qtype_cast; [exact Hy|eapply weak_label_trans; eassumption|exact CV].
  - qkind_view Hkind.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply fun_view in Ht as [m [τ [e' [HE [Hl CV]]]]] end.
    assert (e' = e) as -> by congruence.
    eapply qtype_cast; [eapply qfun_body; eassumption|exact Hl|exact CV].
  - qkind_view Hkind.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply app_view in Ht as [p [n [B [R [Hf _]]]]] end.
    apply fun_view in Hf as [m [τ' [e' [HE _]]]]. congruence.
  - qkind_view Hkind.
    eapply qk_beta with (A := encode cfree τ).
    + eapply qoadt_body; eassumption.
    + assumption.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply sec_view in Ht as [m [Hv [Hl CV]]] end.
    eapply qtype_cast; [apply QTBoxLit|apply weak_label_false|exact CV].
  - qkind_view Hkind.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply oinj_view in Ht as [k [P [Q [E [K [C [Hv CT]]]]]]] end.
    assert (qcode k = ann) as EQ by (apply coherent_canon_code; try assumption; eapply (proj2 (qtyping_coherent Σ)); eassumption).
    rewrite EQ in C.
    destruct (obliv_sum_type Σ _ _ _ H C) as [X [Y [-> [OX [OY [CX CY]]]]]].
    assert (qovalty v (if b then X else Y)) as V.
    { eapply (ready_exact_oval Σ HG Δ); [destruct b; assumption|exact H0|].
      eapply qt_convert; [exact Hv|destruct b; now apply code_conv_sym]. }
    eapply qtype_cast; [apply QTBoxInj; apply QOVSum; [exact V|destruct b; assumption]|apply weak_label_false|].
    eapply cv_trans; [apply sum_tag_congr; eassumption|eassumption].
  - qkind_view Hkind.
  - match goal with H : qtyping _ _ _ _ _ |- _ => apply mux_view in H as [A [Hc [Ht [Hu [O Cv]]]]] end.
    destruct b.
    + eapply qtype_cast; [exact Ht|apply weak_label_false|exact Cv].
    + eapply qtype_cast; [exact Hu|apply weak_label_false|exact Cv].
  - qkind_view Hkind.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply ocase_view in Ht as [m [n [A [B [R [Hc [Ha [Hb [Hl CV]]]]]]]]] end.
    apply kind_of_box in Hc as [V [OX [OY C]]]. apply sum_conv in C as [_ [C1 C2]].
    eapply qtype_cast; [|exact Hl|exact CV]. unfold qchoice.
    eapply QTOIf with (l := m) (m := n); [apply QTBoxLit| |].
    + replace R with (feed (rename S R) (qcode (if b then v else d1))) by apply feed_shift.
      eapply qt_beta with (A := A); [exact Ha|].
      eapply qt_convert with (A := P); [apply qt_of_ovalty; destruct b; assumption|exact C1].
    + replace R with (feed (rename S R) (qcode (if b then d2 else v))) by apply feed_shift.
      eapply qt_beta with (A := B); [exact Hb|].
      eapply qt_convert with (A := Q); [apply qt_of_ovalty; destruct b; assumption|exact C2].
  - qkind_view Hkind.
  - now apply reduce_tape_if.
  - qkind_view Hkind.
  - now apply reduce_tape_pair.
  - qkind_view Hkind.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply tape_view in Ht as [m [A [Hv [_ C]]]] end.
    apply unit_view in Hv. eapply qtype_cast; [apply QTUnit|apply weak_label_false|eapply cv_trans; eassumption].
  - qkind_view Hkind.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply tape_view in Ht as [m [A [Hv [_ C]]]] end.
    apply boxlit_view in Hv. eapply qtype_cast; [apply QTBoxLit|apply weak_label_false|eapply cv_trans; eassumption].
  - qkind_view Hkind.
  - match goal with Ht : qtyping _ _ _ _ _ |- _ => apply tape_view in Ht as [m [A [Hv [_ C]]]] end.
    apply box_view in Hv as [V CV]. eapply qtype_cast; [now apply QTBoxInj|apply weak_label_false|eapply cv_trans; eassumption].
  - qkind_view Hkind.
  - eapply reduce_context_choice; eassumption.
  - destruct H; qkind_view Hkind;
      match goal with Hp : qtyping Σ _ ?g false _ |- _ =>
        assert (g = qchoice b a c) as -> by (apply qterm_ext; assumption);
        apply choice_view_typed in Hp as [E _]; discriminate E
      end.
  - destruct IHqstep as [IH1 IH2]. eapply (update_context_typing Σ F a b); eassumption.
  - destruct IHqstep as [IH1 IH2].
    (* The type contexts are handled by their immediate kinding premises. *)
    destruct H; qkind_view Hkind; try solve [eauto 8 with qt].
    all: match goal with E : cglobal ?X = qraw ?g |- _ =>
      assert (g = qglobal X) as -> by (apply qterm_ext; symmetry; assumption)
    end.
    all: try solve [eauto 8 with qt].
    match goal with HS : qstep _ (qglobal _) _ |- _ =>
      inversion HS; subst; clear HS; try discriminate; try congruence
    end.
    all: match goal with HF : qcontext _ |- _ => destruct HF; discriminate
        | HF : qelim _ |- _ => destruct HF; discriminate
        end.
Qed.
End QuoteReduction.

(* Recover the canonical types and payloads of source values. *)

Local Lemma canonical_quote_reflect t : qotval (quote cfree t) -> otval t.
Proof.
  induction t; intros H; cbn [quote] in H;
    inversion H; subst; try discriminate; tag_eq; try discriminate; simplify_eq;
    try solve [constructor; eauto].
Qed.

Local Lemma canonical_decode A : qotval A -> exists ω, otval ω /\ encode cfree ω = A.
Proof.
  induction 1 as [| |a b Ha [ωa [Wa Ea]] Hb [ωb [Wb Eb]]|a b Ha [ωa [Wa Ea]] Hb [ωb [Wb Eb]]].
  - exists EUnitT; split; constructor.
  - exists (EBool true); split; constructor.
  - exists (EProd ωa ωb); split; [now constructor|cbn; congruence].
  - exists (ESum true ωa ωb); split; [now constructor|cbn; congruence].
Qed.

Local Lemma reflect_qquoted_subterm q t : qraw q = quote cfree t ->
  qcode q = encode cfree t -> q = qenclose cfree t.
Proof. intros; apply qterm_ext; assumption. Qed.

Local Ltac distinguish_canonical :=
  cbn [qenclose quote encode qraw qcode fst snd] in *;
  try discriminate; tag_eq; try discriminate; simplify_eq; qterm_injections.

Local Lemma quoted_payload_reflect_at v ω :
  otval ω -> qovalty (qenclose cfree v) (encode cfree ω) -> ovalty v ω.
Proof.
  induction 1 in v |- *; destruct v; intros Payload; distinguish_canonical;
    inversion Payload; subst; clear Payload; distinguish_canonical;
    try solve [constructor].
  1: { match goal with H1 : qovalty ?a (encode cfree ω1), H2 : qovalty ?b (encode cfree ω2) |- _ =>
      assert (a = qenclose cfree v1) as -> by (apply reflect_qquoted_subterm; congruence);
      assert (b = qenclose cfree v2) as -> by (apply reflect_qquoted_subterm; congruence);
      constructor; auto
    end. }
  all: match goal with H : qovalty ?a _ |- _ =>
    assert (a = qenclose cfree v2) as -> by (apply reflect_qquoted_subterm; congruence)
  end.
  all: assert (otval v1) as W by
    (apply canonical_quote_reflect;
     replace (quote cfree v1) with (ty_sum true (encode cfree ω1) (encode cfree ω2)) by congruence;
     constructor; now apply quote_obliv_type).
  all: assert (v1 = ESum true ω1 ω2) as -> by
    (apply otval_encode_inj; [exact W|now constructor|];
     rewrite <- (quote_obliv_code cfree v1 W); symmetry; assumption).
  all: constructor; eauto.
Qed.


Section QuotedReadiness.
Context (Σ : gctx) (HG : gctx_typing Σ).

Local Definition has_qtype Γ e :=
  (exists l A, qtyping Σ Γ (qenclose cfree e) l A) \/ qkinding Σ Γ (qenclose cfree e).

Local Lemma quote_global_reflect e X : quote cfree e = cglobal X -> e = EGVar X.
Proof. destruct e; cbn [quote]; intro H; try discriminate; now simplify_eq. Qed.

Local Lemma mux_payloads Γ a b A :
  qtyping Σ Γ (qenclose cfree a) false A ->
  qtyping Σ Γ (qenclose cfree b) false A ->
  obliv_convert Σ A -> wval a -> wval b ->
  exists ω, ovalty a ω /\ ovalty b ω.
Proof.
  intros Ha Hb O Va Vb.
  destruct (ready_qoval Σ HG Γ _ _ (quote_wval _ _ Va) Ha O) as [P [Ta Ca]].
  destruct (ready_qoval Σ HG Γ _ _ (quote_wval _ _ Vb) Hb O) as [Q [Tb Cb]].
  assert (P = Q) as <-.
  { apply (canonical_conv Σ P Q (qovalty_type _ _ Ta) (qovalty_type _ _ Tb)).
    eapply cv_trans; [apply code_conv_sym; exact Ca|exact Cb]. }
  destruct (canonical_decode P (qovalty_type _ _ Ta)) as [ω [W <-]].
  exists ω; split; now apply quoted_payload_reflect_at.
Qed.

Local Lemma boxed_ready Γ b a v l T :
  qtyping Σ Γ (qbinj b (quote cfree a) (qenclose cfree v)) l T ->
  ovalty (EBoxedInj b a v) a.
Proof.
  intros Hb. apply box_view in Hb as [H _].
  pose proof (canonical_quote_reflect _ (qovalty_type _ _ H)) as W.
  eapply quoted_payload_reflect_at; [exact W|].
  rewrite <- (quote_obliv_code cfree a W). exact H.
Qed.

Local Ltac expose_quote H :=
  lazymatch type of H with
  | context [qenclose cfree (EProd ?a ?b)] =>
      change (qenclose cfree (EProd a b)) with (qprod (qenclose cfree a) (qenclose cfree b)) in H
  | context [qenclose cfree (ESum ?l ?a ?b)] =>
      change (qenclose cfree (ESum l a b)) with (qsum l (qenclose cfree a) (qenclose cfree b)) in H
  | context [qenclose cfree (EApp ?a ?b)] =>
      change (qenclose cfree (EApp a b)) with (qapp (qenclose cfree a) (qenclose cfree b)) in H
  | context [qenclose cfree (ELet ?x ?a ?b)] =>
      change (qenclose cfree (ELet x a b)) with (qlet (qenclose cfree a) (qenclose (bind_code cfree x) b)) in H
  | context [qenclose cfree (EIte ?l ?a ?b ?c)] =>
      change (qenclose cfree (EIte l a b c)) with (qif l (qenclose cfree a) (qenclose cfree b) (qenclose cfree c)) in H
  | context [qenclose cfree (EPair ?a ?b)] =>
      change (qenclose cfree (EPair a b)) with (qpair (qenclose cfree a) (qenclose cfree b)) in H
  | context [qenclose cfree (EProj ?l ?a)] =>
      change (qenclose cfree (EProj l a)) with (qproj l (qenclose cfree a)) in H
  | context [qenclose cfree (EInj ?l ?b ?a ?v)] =>
      change (qenclose cfree (EInj l b a v)) with (qinj l b (qraw (qenclose cfree a)) (qenclose cfree v)) in H
  | context [qenclose cfree (ECase ?x ?y ?l ?a ?b ?c)] =>
      change (qenclose cfree (ECase x y l a b c)) with
        (qcase l (qenclose cfree a) (qenclose (bind_code cfree x) b) (qenclose (bind_code cfree y) c)) in H
  | context [qenclose cfree (EFold ?x ?a)] =>
      change (qenclose cfree (EFold x a)) with (qfold x (qenclose cfree a)) in H
  | context [qenclose cfree (EUnfold ?x ?a)] =>
      change (qenclose cfree (EUnfold x a)) with (qunfold x (qenclose cfree a)) in H
  | context [qenclose cfree (ESec ?a)] =>
      change (qenclose cfree (ESec a)) with (qsec (qenclose cfree a)) in H
  | context [qenclose cfree (ETape ?a)] =>
      change (qenclose cfree (ETape a)) with (qtape (qenclose cfree a)) in H
  | context [qenclose cfree (EMux ?a ?b ?c)] =>
      change (qenclose cfree (EMux a b c)) with (qmux (qenclose cfree a) (qenclose cfree b) (qenclose cfree c)) in H
  | context [qenclose cfree (EBoxedInj ?l ?a ?b)] =>
      change (qenclose cfree (EBoxedInj l a b)) with (qbinj l (quote cfree a) (qenclose cfree b)) in H
  end.

Local Ltac align_quote :=
  repeat match goal with
  | E : qraw ?q = quote cfree ?e |- _ =>
      is_var q;
      let Eq := fresh in
      assert (q = qenclose cfree e) as Eq by (apply qterm_ext; assumption);
      subst q
  end.

Local Lemma ready_quoted Γ e : has_qtype Γ e -> step_ready e.
Proof.
  induction e; cbn [step_ready];
    try destruct l; try exact (fun _ => I);
    intros H; unfold has_qtype in H;
    destruct H as [[m [A H]]|H]; expose_quote H.
  all: try solve [qview H | qkind_view H].
  all: try solve [
    qview H; align_quote; unfold has_qtype in *;
    eauto 8 using conj, or_introl, or_intror
  | qkind_view H; align_quote; unfold has_qtype in *;
    eauto 8 using conj, or_introl, or_intror
  ].
  - destruct (app_view Σ _ _ _ _ _ H) as [p [q [T [U [F [V _]]]]]].
    split; [apply IHe1|apply IHe2]; left; eauto.
  - qkind_view H; align_quote.
    match goal with G : Σ !! ?X = Some (DOADT _ _ _) |- _ =>
      assert (e1 = EGVar X) as -> by (apply quote_global_reflect; congruence)
    end.
    split; [exact I|]. apply IHe2. left; eauto.
  - destruct (oif_view Σ _ _ _ _ _ _ H) as [p [q [T [C [L [R _]]]]]].
    repeat split; [apply IHe1|apply IHe2|apply IHe3]; left; eauto.
  - destruct (pair_view Σ _ _ _ _ _ H) as [p [q [T [U [L [R _]]]]]].
    split; [apply IHe1|apply IHe2]; left; eauto.
  - destruct (oinj_view Σ _ _ _ _ _ _ H) as [k [T [U [E [K [_ [V _]]]]]]].
    assert (k = qenclose cfree e1) as ->.
    { apply coherence_inj; [eapply (proj2 (qtyping_coherent Σ)); exact K
                           |apply coherent_enclose, lexical_free
                           |exact E]. }
    split; [apply IHe1; now right|apply IHe2; left; eauto].
  - destruct (mux_view Σ _ _ _ _ _ _ H) as [T [C [L [R [O _]]]]].
    repeat split.
    + apply IHe1. left; eauto.
    + apply IHe2. left; eauto.
    + apply IHe3. left; eauto.
    + exact (mux_payloads Γ e2 e3 T L R O).
  - exact (boxed_ready Γ b e1 e2 m A H).
Qed.
End QuotedReadiness.

Local Lemma quoted_execution Σ (HG : gctx_typing Σ) Γ e e' l A n :
  nsteps (step Σ) n e e' ->
  qtyping Σ Γ (qenclose cfree e) l A ->
  qtyping Σ Γ (qenclose cfree e') l A.
Proof.
  induction 1; intro HT; [exact HT|].
  apply IHnsteps.
  match goal with S : step Σ ?x ?y |- _ =>
    exact (proj1 (quote_preservation Σ HG _ _ (lift_source_step Σ x y HG S)) Γ l A HT)
  end.
Qed.

Lemma typed_execution_ready Σ e τ :
  program_typing Σ e τ -> ready_along_execution Σ e.
Proof.
  intros [HG HT] n e' R. apply (ready_quoted Σ HG empty_qctx e').
  left. exists false, (encode cfree τ).
  eapply quoted_execution; [exact HG|exact R|].
  exact (proj1 (translate_typing Σ HG) ∅ e false τ HT cfree empty_qctx (consistent_empty _)).
Qed.

End TraceProof.

Local Infix "≈" := indistinguishable (at level 40).
Import expr_notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Definition trace_indistinguishable Σ e1 e2 : Prop :=
  forall n e1',
    Σ ⊨ e1 -->{n} e1' ->
    (exists e2', Σ ⊨ e2 -->{n} e2') /\
    (forall e2', Σ ⊨ e2 -->{n} e2' -> e1' ≈ e2').

Theorem obliviousness Σ e1 e2 τ1 τ2 :
  Σ; e1 ▷ τ1 ->
  Σ; e2 ▷ τ2 ->
  e1 ≈ e2 ->
  trace_indistinguishable Σ e1 e2.
Proof.
  intros H1 H2 Hobs.
  apply TraceProof.traces_of_ready_executions;
    [eapply TraceProof.typed_execution_ready; exact H1
    |eapply TraceProof.typed_execution_ready; exact H2
    |exact Hobs].
Qed.
