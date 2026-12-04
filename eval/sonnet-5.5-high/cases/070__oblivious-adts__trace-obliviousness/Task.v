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

(* ======== Base ======== *)


Fixpoint fv (e : expr) : aset :=
  match e with
  | EFVar x => {[x]}
  | EProd a b => fv a ∪ fv b
  | ESum _ a b => fv a ∪ fv b
  | EPi _ a b => fv a ∪ fv b
  | EAbs _ a b => fv a ∪ fv b
  | EApp a b => fv a ∪ fv b
  | ELet a b => fv a ∪ fv b
  | EIte _ a b c => fv a ∪ fv b ∪ fv c
  | EPair a b => fv a ∪ fv b
  | EProj _ a => fv a
  | EInj _ _ a b => fv a ∪ fv b
  | ECase _ a b c => fv a ∪ fv b ∪ fv c
  | EFold _ a => fv a
  | EUnfold _ a => fv a
  | ESec a => fv a
  | ETape a => fv a
  | EMux a b c => fv a ∪ fv b ∪ fv c
  | _ => ∅
  end.

Fixpoint subst (x : atom) (s : expr) (e : expr) : expr :=
  match e with
  | EFVar y => if decide (x = y) then s else e
  | EProd a b => EProd (subst x s a) (subst x s b)
  | ESum l a b => ESum l (subst x s a) (subst x s b)
  | EPi l a b => EPi l (subst x s a) (subst x s b)
  | EAbs l a b => EAbs l (subst x s a) (subst x s b)
  | EApp a b => EApp (subst x s a) (subst x s b)
  | ELet a b => ELet (subst x s a) (subst x s b)
  | EIte l a b c => EIte l (subst x s a) (subst x s b) (subst x s c)
  | EPair a b => EPair (subst x s a) (subst x s b)
  | EProj b a => EProj b (subst x s a)
  | EInj l b a c => EInj l b (subst x s a) (subst x s c)
  | ECase l a b c => ECase l (subst x s a) (subst x s b) (subst x s c)
  | EFold X a => EFold X (subst x s a)
  | EUnfold X a => EUnfold X (subst x s a)
  | ESec a => ESec (subst x s a)
  | ETape a => ETape (subst x s a)
  | EMux a b c => EMux (subst x s a) (subst x s b) (subst x s c)
  | _ => e
  end.

Ltac inj_all :=
  repeat match goal with
  | H : _ = _ |- _ => progress (injection H; clear H; intros)
  end.

Lemma open_core e : forall i j u v,
  i <> j -> open_ j v (open_ i u e) = open_ i u e ->
  open_ j v e = e.
Proof.
  induction e; intros i j u v Hij H; simpl in *;
    try (destruct (decide (i = k)); simpl in H; try (subst; destruct (decide (j = k)); congruence); try congruence; destruct (decide (j = k)); congruence);
    try reflexivity;
    inj_all; f_equal;
    match goal with
    | IH : forall i j u v, _ <> _ -> _ = _ -> _ , H : open_ _ _ (open_ _ _ ?e) = open_ _ _ ?e |- open_ _ _ ?e = ?e =>
        refine (IH _ _ _ _ _ H); lia
    end.
Qed.


Lemma open_core_cof L e :
  (forall x, x ∉ L -> forall k u, open_ k u (open_ 0 (EFVar x) e) = open_ 0 (EFVar x) e) ->
  forall k u, open_ (S k) u e = e.
Proof.
  intros H k u. pose proof (H (fresh L) (is_fresh L) (S k) u) as H1.
  eapply (open_core e 0 (S k) (EFVar (fresh L)) u); [lia|]. apply H1.
Qed.

Lemma open_lc_ e : lc e -> forall k u, open_ k u e = e.
Proof.
  intros H. induction H; intros k u; simpl; try reflexivity;
    try (f_equal; auto; fail).
  - f_equal; auto. eapply open_core_cof; eauto.
  - f_equal; auto. eapply open_core_cof; eauto.
  - f_equal; auto. eapply open_core_cof; eauto.
  - f_equal; auto; eapply open_core_cof; eauto.
Qed.

Lemma open_lc e s : lc e -> open s e = e.
Proof. intros. apply open_lc_; auto. Qed.

Ltac ihs := match goal with IH : ?P -> ?c |- ?c => apply IH end.

Lemma subst_fresh e x s : x ∉ fv e -> subst x s e = e.
Proof.
  induction e; simpl; intros H; try reflexivity.
  - destruct (decide (x = x0)); set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
  - f_equal; ihs; set_solver.
Qed.

Lemma subst_open_ e x s t j : lc s ->
  subst x s (open_ j t e) = open_ j (subst x s t) (subst x s e).
Proof.
  intros Hs. revert j.
  induction e; intros j; simpl; try reflexivity;
    try (rewrite ?IHe1, ?IHe2, ?IHe3, ?IHe; reflexivity).
  - destruct (decide (j = k)); simpl; reflexivity.
  - destruct (decide (x = x0)); simpl; [|reflexivity].
    symmetry. apply open_lc_; auto.
Qed.

Lemma subst_open e x s t : lc s ->
  subst x s (open t e) = open (subst x s t) (subst x s e).
Proof. intros. apply subst_open_; auto. Qed.

Lemma subst_open_var e x y s : y <> x -> lc s ->
  subst x s (open (EFVar y) e) = open (EFVar y) (subst x s e).
Proof.
  intros. rewrite subst_open; auto. simpl. destruct (decide (x = y)); [congruence|]. reflexivity.
Qed.

Lemma subst_intro e x s : x ∉ fv e -> open s e = subst x s (open (EFVar x) e).
Proof.
  intros H. unfold open. generalize 0 as j. induction e; intros j; simpl in *;
    try reflexivity;
    try (rewrite <- ?IHe1, <- ?IHe2, <- ?IHe3, <- ?IHe; try reflexivity; set_solver).
  - destruct (decide (j = k)); simpl; [destruct (decide (x = x)); [reflexivity|congruence]|reflexivity].
  - destruct (decide (x = x0)); set_solver.
Qed.



Ltac cofin := match goal with H : forall y, y ∉ _ -> lc _ |- lc _ => apply H; set_solver end.

Lemma lc_subst e x s : lc e -> lc s -> lc (subst x s e).
Proof.
  intros H Hs. induction H; simpl; try (econstructor; eauto; fail).
  - destruct (decide (x = x0)); auto. constructor.
  - eapply LCPi with (L := L ∪ {[x]}); eauto. intros y Hy.
    rewrite <- subst_open_var; [|set_solver|auto]. cofin.
  - eapply LCAbs with (L := L ∪ {[x]}); eauto. intros y Hy.
    rewrite <- subst_open_var; [|set_solver|auto]. cofin.
  - eapply LCLet with (L := L ∪ {[x]}); eauto. intros y Hy.
    rewrite <- subst_open_var; [|set_solver|auto]. cofin.
  - eapply LCCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); eauto; intros y Hy;
    (rewrite <- subst_open_var; [cofin|set_solver|auto]).
Qed.

Lemma lc_open_cof L e s :
  (forall x, x ∉ L -> lc (open (EFVar x) e)) -> lc s -> lc (open s e).
Proof.
  intros H Hs. set (y := fresh (L ∪ fv e)).
  assert (Hy : y ∉ L ∪ fv e) by apply is_fresh.
  rewrite (subst_intro e y s) by set_solver.
  apply lc_subst; auto. apply H. set_solver.
Qed.

Lemma fv_open_ e k s : fv (open_ k s e) ⊆ fv s ∪ fv e.
Proof.
  revert k. induction e; intros j; simpl; try set_solver;
  try (specialize (IHe1 j); specialize (IHe2 j); set_solver);
  try (specialize (IHe j); set_solver);
  try (specialize (IHe1 j); specialize (IHe2 j); specialize (IHe3 j); set_solver);
  try (specialize (IHe1 j); specialize (IHe2 (S j)); set_solver);
  try (specialize (IHe1 j); specialize (IHe2 (S j)); specialize (IHe3 (S j)); set_solver).
  destruct (decide (j = k)); simpl; set_solver.
Qed.

Lemma fv_subst e x s : fv (subst x s e) ⊆ fv s ∪ (fv e ∖ {[x]}).
Proof.
  induction e; simpl; try set_solver.
  destruct (decide (x = x0)); simpl; set_solver.
Qed.

Definition body (e : expr) : Prop := exists L, forall x, x ∉ L -> lc (open (EFVar x) e).

Lemma lc_open_body e s : body e -> lc s -> lc (open s e).
Proof. intros [L H] ?. eapply lc_open_cof; eauto. Qed.
(* ======== Defs ======== *)


(** Syntactic over-approximation of "oblivious type" (kind ⊑ O). *)
Fixpoint ob (Σ : gctx) (e : expr) : bool :=
  match e with
  | EUnitT => true
  | EBool l => l
  | EProd a b => ob Σ a && ob Σ b
  | ESum l a b => l && ob Σ a && ob Σ b
  | EApp (EGVar X) _ =>
      match Σ !! X with Some (DOADT _ _) => true | _ => false end
  | EIte _ _ a b => ob Σ a && ob Σ b
  | ECase l _ a b => negb l && ob Σ a && ob Σ b
  | ELet _ b => ob Σ b
  | _ => false
  end.

(** Global-context well-formedness (locally-closedness etc). *)
Definition gctx_wf (Σ : gctx) : Prop :=
  forall x d, Σ !! x = Some d ->
    match d with
    | DADT τ => lc τ /\ fv τ = ∅
    | DFun (l, τ) e => lc τ /\ lc e /\ fv τ = ∅ /\ fv e = ∅
    | DOADT τ e => lc τ /\ body e /\ ob Σ e = true /\ fv τ = ∅ /\ fv e = ∅
    end.

(** Every boxed injection in the term is well-formed. *)
Fixpoint bwf (e : expr) : Prop :=
  match e with
  | EProd a b => bwf a /\ bwf b
  | ESum _ a b => bwf a /\ bwf b
  | EPi _ a b => bwf a /\ bwf b
  | EAbs _ _ b => bwf b
  | EApp a b => bwf a /\ bwf b
  | ELet a b => bwf a /\ bwf b
  | EIte _ a b c => bwf a /\ bwf b /\ bwf c
  | EPair a b => bwf a /\ bwf b
  | EProj _ a => bwf a
  | EInj l _ a b => (if l then bwf a else True) /\ bwf b
  | ECase _ a b c => bwf a /\ bwf b /\ bwf c
  | EFold _ a => bwf a
  | EUnfold _ a => bwf a
  | ESec a => bwf a
  | ETape a => bwf a
  | EMux a b c => bwf a /\ bwf b /\ bwf c
  | EBoxedInj b τ v => ovalty (EBoxedInj b τ v) τ
  | _ => True
  end.

Definition conv (Σ : gctx) (a b : expr) : Prop :=
  exists c, rtc (pared Σ) a c /\ rtc (pared Σ) b c.


(** Typing without kinding premises ("ty"), together with a light
    well-formedness judgement for oblivious types ("oty"). *)
Section ty.
Context (Σ : gctx).

Inductive ty : tctx -> expr -> bool -> expr -> Prop :=
| ty_fvar Γ x l τ :
    Γ !! x = Some (l, τ) -> lc τ ->
    ty Γ (EFVar x) l τ
| ty_unit Γ : ty Γ EUnitV false EUnitT
| ty_lit Γ b : ty Γ (ELit b) false (EBool false)
| ty_fun Γ x l τ e :
    Σ !! x = Some (DFun (l, τ) e) -> lc τ ->
    ty Γ (EGVar x) l τ
| ty_abs Γ l1 l2 e τ1 τ2 L :
    (forall x, x ∉ L -> ty (<[x:=(l2, τ2)]>Γ) (open (EFVar x) e) l1 (open (EFVar x) τ1)) ->
    lc τ2 ->
    ty Γ (EAbs l2 τ2 e) l1 (EPi l2 τ2 τ1)
| ty_let Γ l1 l2 l e1 e2 τ1 τ2 L :
    ty Γ e1 l1 τ1 ->
    (forall x, x ∉ L -> ty (<[x:=(l1, τ1)]>Γ) (open (EFVar x) e2) l2 (open (EFVar x) τ2)) ->
    l = l1 ⊔ l2 ->
    ty Γ (ELet e1 e2) l (open e1 τ2)
| ty_app Γ l1 l2 e1 e2 τ1 τ2 :
    ty Γ e1 l1 (EPi l2 τ2 τ1) ->
    ty Γ e2 l2 τ2 ->
    ty Γ (EApp e1 e2) l1 (open e2 τ1)
| ty_pair Γ l1 l2 l e1 e2 τ1 τ2 :
    ty Γ e1 l1 τ1 -> ty Γ e2 l2 τ2 -> l = l1 ⊔ l2 ->
    ty Γ (EPair e1 e2) l (EProd τ1 τ2)
| ty_proj Γ l b e τ1 τ2 :
    ty Γ e l (EProd τ1 τ2) ->
    ty Γ (EProj b e) l (if b then τ1 else τ2)
| ty_inj Γ l b e τ1 τ2 :
    ty Γ e l (if b then τ1 else τ2) ->
    lc (ESum false τ1 τ2) ->
    ty Γ (EInj false b (ESum false τ1 τ2) e) l (ESum false τ1 τ2)
| ty_if Γ l1 l2 l e0 e1 e2 τ :
    ty Γ e0 false (EBool false) ->
    ty Γ e1 l1 (open (ELit true) τ) ->
    ty Γ e2 l2 (open (ELit false) τ) ->
    lc (open e0 τ) ->
    l = l1 ⊔ l2 ->
    ty Γ (EIte false e0 e1 e2) l (open e0 τ)
| ty_if_nodep Γ l0 l1 l2 l e0 e1 e2 τ :
    ty Γ e0 l0 (EBool false) ->
    ty Γ e1 l1 τ -> ty Γ e2 l2 τ ->
    l = l0 ⊔ l1 ⊔ l2 ->
    ty Γ (EIte false e0 e1 e2) l τ
| ty_case Γ l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 :
    ty Γ e0 false (ESum false τ1 τ2) ->
    (forall x, x ∉ L1 -> ty (<[x:=(false, τ1)]>Γ) (open (EFVar x) e1) l1
        (open (EInj false true (ESum false τ1 τ2) (EFVar x)) τ)) ->
    (forall x, x ∉ L2 -> ty (<[x:=(false, τ2)]>Γ) (open (EFVar x) e2) l2
        (open (EInj false false (ESum false τ1 τ2) (EFVar x)) τ)) ->
    lc (open e0 τ) ->
    l = l1 ⊔ l2 ->
    ty Γ (ECase false e0 e1 e2) l (open e0 τ)
| ty_case_nodep Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 :
    ty Γ e0 l0 (ESum false τ1 τ2) ->
    (forall x, x ∉ L1 -> ty (<[x:=(l0, τ1)]>Γ) (open (EFVar x) e1) l1 τ) ->
    (forall x, x ∉ L2 -> ty (<[x:=(l0, τ2)]>Γ) (open (EFVar x) e2) l2 τ) ->
    lc τ ->
    l = l0 ⊔ l1 ⊔ l2 ->
    ty Γ (ECase false e0 e1 e2) l τ
| ty_fold Γ l X e τ :
    Σ !! X = Some (DADT τ) ->
    ty Γ e l τ ->
    ty Γ (EFold X e) l (EGVar X)
| ty_unfold Γ l X e τ :
    Σ !! X = Some (DADT τ) -> lc τ ->
    ty Γ e l (EGVar X) ->
    ty Γ (EUnfold X e) l τ
| ty_sec Γ l e :
    ty Γ e l (EBool false) ->
    ty Γ (ESec e) l (EBool true)
| ty_mux Γ e0 e1 e2 τ :
    ty Γ e0 false (EBool true) ->
    ty Γ e1 false τ -> ty Γ e2 false τ ->
    lc τ -> ob Σ τ = true ->
    ty Γ (EMux e0 e1 e2) false τ
| ty_oinj Γ b e τ1 τ2 :
    ty Γ e false (if b then τ1 else τ2) ->
    oty Γ (ESum true τ1 τ2) ->
    ty Γ (EInj true b (ESum true τ1 τ2) e) false (ESum true τ1 τ2)
| ty_oif Γ l1 l2 e0 e1 e2 τ :
    ty Γ e0 false (EBool true) ->
    ty Γ e1 l1 τ -> ty Γ e2 l2 τ -> lc τ ->
    ty Γ (EIte true e0 e1 e2) true τ
| ty_ocase Γ l1 l2 e0 e1 e2 τ1 τ2 τ L1 L2 :
    ty Γ e0 false (ESum true τ1 τ2) ->
    (forall x, x ∉ L1 -> ty (<[x:=(false, τ1)]>Γ) (open (EFVar x) e1) l1 τ) ->
    (forall x, x ∉ L2 -> ty (<[x:=(false, τ2)]>Γ) (open (EFVar x) e2) l2 τ) ->
    lc τ ->
    ty Γ (ECase true e0 e1 e2) true τ
| ty_tape Γ l e τ :
    ty Γ e l τ -> lc τ -> ob Σ τ = true ->
    ty Γ (ETape e) false τ
| ty_boxed_lit Γ b : ty Γ (EBoxedLit b) false (EBool true)
| ty_boxed_inj Γ b v ω :
    ovalty (EBoxedInj b ω v) ω ->
    ty Γ (EBoxedInj b ω v) false ω
| ty_conv Γ l l' e τ τ' :
    ty Γ e l' τ' -> conv Σ τ' τ -> lc τ -> l' ⊑ l ->
    ty Γ e l τ

(** well-formed oblivious types: all embedded terms are typed *)
with oty : tctx -> expr -> Prop :=
| oty_unit Γ : oty Γ EUnitT
| oty_bool Γ : oty Γ (EBool true)
| oty_prod Γ a a2 : oty Γ a -> oty Γ a2 -> oty Γ (EProd a a2)
| oty_osum Γ a a2 : oty Γ a -> oty Γ a2 -> oty Γ (ESum true a a2)
| oty_oadt Γ X τ body e :
    Σ !! X = Some (DOADT τ body) ->
    ty Γ e false τ ->
    oty Γ (EApp (EGVar X) e)
| oty_if Γ e0 a a2 :
    ty Γ e0 false (EBool false) -> oty Γ a -> oty Γ a2 ->
    oty Γ (EIte false e0 a a2)
| oty_case Γ e0 a a2 τ1 τ2 L1 L2 :
    ty Γ e0 false (ESum false τ1 τ2) ->
    (forall x, x ∉ L1 -> oty (<[x:=(false, τ1)]>Γ) (open (EFVar x) a)) ->
    (forall x, x ∉ L2 -> oty (<[x:=(false, τ2)]>Γ) (open (EFVar x) a2)) ->
    oty Γ (ECase false e0 a a2)
| oty_let Γ e τ a2 L :
    ty Γ e false τ ->
    (forall x, x ∉ L -> oty (<[x:=(false, τ)]>Γ) (open (EFVar x) a2)) ->
    oty Γ (ELet e a2)
.
End ty.

Definition gctx_ty (Σ : gctx) : Prop :=
  forall x d, Σ !! x = Some d ->
    match d with
    | DADT τ => lc τ
    | DFun (l, τ) e => lc τ /\ ty Σ ∅ e l τ
    | DOADT τ e => lc τ /\
        (exists L, forall x, x ∉ L -> oty Σ (<[x:=(false, τ)]>∅) (open (EFVar x) e))
    end.
(* ======== Pared1 ======== *)
Section Part_Pared1.


#[local] Hint Constructors lc : core.
#[local] Hint Constructors otval oval : core.

(** ---- closed oblivious values / types ---- *)
Lemma pr_otval_lc ω : otval ω -> lc ω.
Proof. induction 1; constructor; auto. Qed.

Lemma pr_otval_fv ω : otval ω -> fv ω = ∅.
Proof. induction 1; simpl; try reflexivity; rewrite IHotval1, IHotval2; set_solver. Qed.

Lemma pr_otval_subst x s ω : otval ω -> subst x s ω = ω.
Proof. intros. apply subst_fresh. rewrite pr_otval_fv by auto. set_solver. Qed.

Lemma pr_oval_lc v : oval v -> lc v.
Proof. induction 1; econstructor; eauto. Qed.

Lemma pr_oval_fv v : oval v -> fv v = ∅.
Proof. induction 1; simpl; try reflexivity. rewrite IHoval1, IHoval2; set_solver. Qed.

Lemma pr_oval_subst x s v : oval v -> subst x s v = v.
Proof. intros. apply subst_fresh. rewrite pr_oval_fv by auto. set_solver. Qed.

Lemma pr_ovalty_wf v ω : ovalty v ω -> oval v /\ otval ω.
Proof.
  induction 1.
  - split; constructor.
  - split; constructor.
  - destruct IHovalty1, IHovalty2. split; constructor; auto.
  - destruct IHovalty as [H1 H2].
    assert (Ho : otval (ESum true ω1 ω2)).
    { destruct b; simpl in *; constructor; auto. }
    split; auto.
Qed.

Lemma pr_woval_lc v : woval v -> lc v.
Proof. induction 1; eauto. Qed.

Lemma pr_woval_fv v : woval v -> fv v = ∅.
Proof.
  induction 1; simpl; try reflexivity;
    try (rewrite IHwoval1, IHwoval2; set_solver).
Qed.

Lemma pr_woval_subst x s v : woval v -> subst x s v = v.
Proof. intros. apply subst_fresh. rewrite pr_woval_fv by auto. set_solver. Qed.

Lemma pr_lc_ite b p q : lc p -> lc q -> lc (if b then p else q).
Proof. destruct b; auto. Qed.

Lemma pr_subst_ite b x s p q : subst x s (if b then p else q) = if b then subst x s p else subst x s q.
Proof. destruct b; reflexivity. Qed.

Ltac pr_split_cof :=
  repeat match goal with
  | H : forall x, x ∉ ?L -> _ /\ _ |- _ =>
      let H1 := fresh "Hc" in let H2 := fresh "Hc" in
      pose proof (fun x Hx => proj1 (H x Hx)) as H1;
      pose proof (fun x Hx => proj2 (H x Hx)) as H2; clear H
  end.

Ltac pr_lc_t :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | |- _ /\ _ => split
  | |- lc (open _ _) => eapply lc_open_cof; [eassumption | ]
  | |- lc (if ?b then _ else _) => apply pr_lc_ite
  | |- lc _ => first [assumption | econstructor; eauto; fail ]
  end.

Section pr.
Context (Σ : gctx) (Hwf : gctx_wf Σ).

Lemma pr_pared_lc_ a (b : expr) : pared Σ a b -> lc a /\ lc b.
  intros H. induction H; pr_split_cof; try pr_lc_t.
  - pose proof (Hwf _ _ H) as Hx. simpl in Hx. destruct T as [l' τ]. destruct Hx as (? & ? & ? & ?). auto.
  - pose proof (Hwf _ _ H) as Hx. simpl in Hx. destruct Hx as (? & ? & ? & ? & ?).
    apply lc_open_body; auto.
  - constructor; auto using pr_otval_lc, pr_oval_lc.
  - repeat match goal with H : ovalty _ _ |- _ => apply pr_ovalty_wf in H; destruct H end.
    econstructor; eauto.
  - repeat match goal with H : ovalty _ _ |- _ => apply pr_ovalty_wf in H; destruct H end.
    apply LCIte; [constructor| |]; apply pr_lc_ite; eapply lc_open_cof; eauto using pr_oval_lc.
Qed.
End pr.

Lemma pr_pared_lc (Σ : gctx) a (b : expr) :
  gctx_wf Σ -> pared Σ a b -> lc a /\ lc b.
Proof. intros. eapply pr_pared_lc_; eauto. Qed.

Lemma pr_rtc_pared_lc (Σ : gctx) a (b : expr) :
  gctx_wf Σ -> rtc (pared Σ) a b -> lc a -> lc b.
Proof.
  intros Hwf H. induction H as [|x y z Hxy Hyz IH]; auto. intros Ha.
  apply IH. destruct (pr_pared_lc _ _ _ Hwf Hxy) as [_ H1]. auto.
Qed.

Lemma pr_pared_refl (Σ : gctx) a :
  gctx_wf Σ -> lc a -> pared Σ a a.
Proof. intros. apply RRefl; auto. Qed.

(** ---- substitution ---- *)
Section pr_subst.
Context (Σ : gctx) (Hwf : gctx_wf Σ).

Lemma pr_subst_refl x s s' a :
  pared Σ s s' -> lc a -> pared Σ (subst x s a) (subst x s' a).
Proof.
  intros Hs Ha. destruct (pr_pared_lc _ _ _ Hwf Hs) as [Hls Hls'].
  induction Ha; simpl; try (apply RRefl; constructor; fail).
  - destruct (decide (x = x0)); auto. apply RRefl. constructor.
  - eapply RCgrPi with (L := L ∪ {[x]}); auto. intros y Hy.
    rewrite <- !subst_open_var by (auto; set_solver). apply H0; set_solver.
  - eapply RCgrAbs with (L := L ∪ {[x]}); auto. intros y Hy.
    rewrite <- !subst_open_var by (auto; set_solver). apply H0; set_solver.
  - eapply RCgrLet with (L := L ∪ {[x]}); auto. intros y Hy.
    rewrite <- !subst_open_var by (auto; set_solver). apply H0; set_solver.
  - eapply RCgrCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); auto; intros y Hy;
    rewrite <- !subst_open_var by (auto; set_solver); [apply H0 | apply H2]; set_solver.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto.
  - apply RRefl. econstructor; eauto.
Qed.
End pr_subst.

#[local] Hint Constructors pared : core.

Section pr_subst2.
Context (Σ : gctx) (Hwf : gctx_wf Σ).

Ltac pr_cof :=
  intros y Hy; rewrite <- ?subst_open_var by (first [assumption | set_solver]);
  match goal with H : forall z, z ∉ _ -> pared _ _ _ |- pared _ _ _ => apply H; set_solver end.

Lemma pr_pared_subst_ x s s' a (b : expr) :
  pared Σ s s' -> pared Σ a b -> pared Σ (subst x s a) (subst x s' b).
Proof.
  intros Hs H. destruct (pr_pared_lc _ _ _ Hwf Hs) as [Hls Hls'].
  induction H; simpl; try (rewrite ?pr_subst_ite; eauto 8; fail).
  - (* RApp *)
    rewrite subst_open by auto.
    eapply RApp with (L := L ∪ {[x]}); auto.
    { pr_cof. }
    apply lc_subst; auto.
  - (* RFun *)
    pose proof (Hwf _ _ H) as Hx. simpl in Hx. destruct T as [l' τ]. destruct Hx as (? & ? & ? & Hfv).
    rewrite subst_fresh by (rewrite Hfv; set_solver). eauto.
  - (* ROADT *)
    pose proof (Hwf _ _ H) as Hx. simpl in Hx. destruct Hx as (? & ? & ? & ? & Hfv).
    rewrite subst_open by auto. rewrite (subst_fresh τ) by (rewrite Hfv; set_solver). eauto.
  - (* RLet *)
    rewrite subst_open by auto.
    eapply RLet with (L := L ∪ {[x]}); auto.
    pr_cof.
  - (* RCase *)
    rewrite pr_subst_ite, !subst_open by auto.
    eapply RCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); auto.
    + pr_cof.
    + pr_cof.
    + apply lc_subst; auto.
  - (* ROInj *)
    rewrite (pr_otval_subst x s ω), (pr_oval_subst x s v) by auto. simpl. eauto.
  - (* ROCase *)
    pose proof (pr_ovalty_wf _ _ H0) as [? ?]. pose proof (pr_ovalty_wf _ _ H1) as [? ?].
    rewrite !pr_subst_ite, !subst_open, (pr_oval_subst x s' v), (pr_oval_subst x s' v1),
      (pr_oval_subst x s' v2) by auto.
    simpl.
    eapply ROCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); eauto.
    + pr_cof.
    + pr_cof.
  - (* ROIfCase *)
    eapply ROIfCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); auto.
    + pr_cof.
    + pr_cof.
  - (* RTapePair *)
    eapply RTapePair; auto; rewrite pr_woval_subst; auto.
  - (* RCgrPi *)
    eapply RCgrPi with (L := L ∪ {[x]}); auto. pr_cof.
  - eapply RCgrAbs with (L := L ∪ {[x]}); auto. pr_cof.
  - eapply RCgrLet with (L := L ∪ {[x]}); auto. pr_cof.
  - eapply RCgrCase with (L1 := L1 ∪ {[x]}) (L2 := L2 ∪ {[x]}); auto.
    + pr_cof.
    + pr_cof.
  - eapply pr_subst_refl; eauto.
Qed.
End pr_subst2.

Lemma pr_rtc_trans {A} (R : A -> A -> Prop) (a b c : A) : rtc R a b -> rtc R b c -> rtc R a c.
Proof. intros. etrans; eauto. Qed.

Lemma pr_pared_subst (Σ : gctx) x a (b : expr) s s' :
  gctx_wf Σ ->
  pared Σ a b -> pared Σ s s' -> pared Σ (subst x s a) (subst x s' b).
Proof. intros. eapply pr_pared_subst_; eauto. Qed.

Lemma pr_rtc_subst1 (Σ : gctx) x a (b : expr) s :
  gctx_wf Σ -> rtc (pared Σ) a b -> lc s -> rtc (pared Σ) (subst x s a) (subst x s b).
Proof.
  intros Hwf H Hs. induction H as [|a a1 b Hab Hrest IH]; [apply rtc_refl|].
  eapply rtc_l; [|exact IH]. eapply pr_pared_subst; eauto.
Qed.

Lemma pr_rtc_subst2 (Σ : gctx) x a s s' :
  gctx_wf Σ -> rtc (pared Σ) s s' -> lc a -> rtc (pared Σ) (subst x s a) (subst x s' a).
Proof.
  intros Hwf H Ha. induction H as [|s s1 s' Hs Hrest IH]; [apply rtc_refl|].
  eapply rtc_l; [|exact IH]. eapply pr_subst_refl; eauto.
Qed.

Lemma pr_rtc_pared_subst (Σ : gctx) x a (b : expr) s s' :
  gctx_wf Σ ->
  rtc (pared Σ) a b -> rtc (pared Σ) s s' ->
  lc a -> lc s -> rtc (pared Σ) (subst x s a) (subst x s' b).
Proof.
  intros Hwf Hab Hss Ha Hs.
  eapply pr_rtc_trans.
  - eapply pr_rtc_subst1; eauto.
  - eapply pr_rtc_subst2; eauto. eapply pr_rtc_pared_lc; eauto.
Qed.

Lemma pr_pared_open (Σ : gctx) L a (b : expr) s s' :
  gctx_wf Σ ->
  (forall x, x ∉ L -> pared Σ (open (EFVar x) a) (open (EFVar x) b)) ->
  pared Σ s s' -> pared Σ (open s a) (open s' b).
Proof.
  intros Hwf H Hs.
  set (y := fresh (L ∪ fv a ∪ fv b)).
  assert (Hy : y ∉ L ∪ fv a ∪ fv b) by apply is_fresh.
  rewrite (subst_intro a y s) by set_solver.
  rewrite (subst_intro b y s') by set_solver.
  apply pr_pared_subst; auto. apply H. set_solver.
Qed.

(** ---- stability of closed values ---- *)
Lemma pr_otval_pared (Σ : gctx) ω c : otval ω -> pared Σ ω c -> c = ω.
Proof.
  intros Ho. revert c. induction Ho; intros c Hp; inversion Hp; subst; auto;
    f_equal; eauto.
Qed.

Lemma pr_oval_pared (Σ : gctx) v c : oval v -> pared Σ v c -> c = v.
Proof.
  intros Ho. revert c. induction Ho; intros c Hp; inversion Hp; subst; auto;
    f_equal; eauto.
Qed.

Lemma pr_rtc_stable (Σ : gctx) a c :
  (forall c, pared Σ a c -> c = a) -> rtc (pared Σ) a c -> c = a.
Proof.
  intros H Hr. enough (forall x : expr, rtc (pared Σ) x c -> x = a -> c = a) by eauto.
  intros x Hx. induction Hx as [|x y z Hxy Hyz IH]; intros Hxa; [auto|].
  apply IH; [exact Hr|]. rewrite Hxa in Hxy. eauto.
Qed.

Lemma pr_otval_rtc (Σ : gctx) ω c :
  gctx_wf Σ -> otval ω -> rtc (pared Σ) ω c -> c = ω.
Proof. intros _ Ho. apply pr_rtc_stable. intros. eapply pr_otval_pared; eauto. Qed.

Lemma pr_oval_rtc (Σ : gctx) v c :
  gctx_wf Σ -> oval v -> rtc (pared Σ) v c -> c = v.
Proof. intros _ Ho. apply pr_rtc_stable. intros. eapply pr_oval_pared; eauto. Qed.

(** ---- shapes of reducts ---- *)
Lemma pr_rtc_unitt (Σ : gctx) c :
  gctx_wf Σ -> rtc (pared Σ) EUnitT c -> c = EUnitT.
Proof.
  intros _. apply pr_rtc_stable. intros c0 Hp. inversion Hp; subst; auto.
Qed.

Lemma pr_rtc_bool (Σ : gctx) l c :
  gctx_wf Σ -> rtc (pared Σ) (EBool l) c -> c = EBool l.
Proof.
  intros _. apply pr_rtc_stable. intros c0 Hp. inversion Hp; subst; auto.
Qed.

Lemma pr_rtc_adt (Σ : gctx) X τ c :
  gctx_wf Σ ->
  Σ !! X = Some (DADT τ) -> rtc (pared Σ) (EGVar X) c -> c = EGVar X.
Proof.
  intros _ HX. apply pr_rtc_stable. intros c0 Hp. inversion Hp; subst; auto.
  congruence.
Qed.

Lemma pr_rtc_prod (Σ : gctx) a (b c : expr) :
  gctx_wf Σ ->
  rtc (pared Σ) (EProd a b) c ->
  exists a' (b' : expr), c = EProd a' b' /\ rtc (pared Σ) a a' /\ rtc (pared Σ) b b'.
Proof.
  intros _ H. remember (EProd a b) as e eqn:He. revert a b He.
  induction H as [|e y c Hey Hyc IH]; intros a b He; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion Hey; subst.
    + destruct (IH _ _ eq_refl) as (a' & b' & -> & Ha & Hb).
      exists a', b'. repeat split; eauto using rtc_l.
    + apply IH; auto.
Qed.

Lemma pr_rtc_sum (Σ : gctx) l a (b c : expr) :
  gctx_wf Σ ->
  rtc (pared Σ) (ESum l a b) c ->
  exists a' (b' : expr), c = ESum l a' b' /\ rtc (pared Σ) a a' /\ rtc (pared Σ) b b'.
Proof.
  intros _ H. remember (ESum l a b) as e eqn:He. revert a b He.
  induction H as [|e y c Hey Hyc IH]; intros a b He; subst.
  - exists a, b. repeat split; apply rtc_refl.
  - inversion Hey; subst.
    + destruct (IH _ _ eq_refl) as (a' & b' & -> & Ha & Hb).
      exists a', b'. repeat split; eauto using rtc_l.
    + apply IH; auto.
Qed.

Lemma pr_rtc_pi (Σ : gctx) l a (b c : expr) :
  gctx_wf Σ ->
  rtc (pared Σ) (EPi l a b) c ->
  exists a' (b' : expr), c = EPi l a' b' /\ rtc (pared Σ) a a' /\
    exists L, forall x, x ∉ L ->
      rtc (pared Σ) (open (EFVar x) b) (open (EFVar x) b').
Proof.
  intros _ H. remember (EPi l a b) as e eqn:He. revert a b He.
  induction H as [|e y c Hey Hyc IH]; intros a b He; subst.
  - exists a, b. repeat split; try apply rtc_refl. exists ∅. intros. apply rtc_refl.
  - inversion Hey; subst.
    + destruct (IH _ _ eq_refl) as (a' & b' & -> & Ha & L2 & HL2).
      exists a', b'. split; [reflexivity|]. split; [eauto using rtc_l|].
      exists (L ∪ L2). intros x Hx.
      eapply rtc_l; [|apply HL2; set_solver].
      match goal with H : forall z, z ∉ L -> pared _ _ _ |- _ => apply H; set_solver end.
    + apply IH; auto.
Qed.

(** ---- conversion ---- *)
Lemma pr_rtc_cong2 (Σ : gctx) (f : expr -> expr -> expr) (a a' b b' : expr) :
  gctx_wf Σ ->
  (forall p q p' q', pared Σ p p' -> pared Σ q q' -> pared Σ (f p q) (f p' q')) ->
  rtc (pared Σ) a a' -> rtc (pared Σ) b b' -> lc a -> lc b ->
  rtc (pared Σ) (f a b) (f a' b').
Proof.
  intros Hwf Hf Ha Hb Hla Hlb.
  eapply pr_rtc_trans with (b := f a' b).
  - clear Hb. induction Ha as [|a a1 a' Haa1 Ha IH]; [apply rtc_refl|].
    destruct (pr_pared_lc _ _ _ Hwf Haa1) as [_ ?].
    eapply rtc_l; [|apply IH; auto]. apply Hf; [auto|]. apply RRefl; auto.
  - assert (Hla' : lc a') by (eapply pr_rtc_pared_lc; eauto).
    clear Ha. induction Hb as [|b b1 b' Hbb1 Hb IH]; [apply rtc_refl|].
    destruct (pr_pared_lc _ _ _ Hwf Hbb1) as [_ ?].
    eapply rtc_l; [|apply IH; auto]. apply Hf; [apply RRefl; auto|auto].
Qed.

Lemma pr_conv_refl (Σ : gctx) a :
  gctx_wf Σ -> lc a -> conv Σ a a.
Proof. intros. exists a. split; apply rtc_refl. Qed.

Lemma pr_conv_sym (Σ : gctx) a (b : expr) :
  gctx_wf Σ -> conv Σ a b -> conv Σ b a.
Proof. intros _ (c & H1 & H2). exists c. auto. Qed.

Lemma pr_conv_pared (Σ : gctx) a (b : expr) :
  gctx_wf Σ -> pared Σ a b -> conv Σ a b.
Proof. intros _ H. exists b. split; [apply rtc_once; auto | apply rtc_refl]. Qed.

Lemma pr_conv_rtc (Σ : gctx) a (b : expr) :
  gctx_wf Σ -> rtc (pared Σ) a b -> conv Σ a b.
Proof. intros _ H. exists b. split; [auto | apply rtc_refl]. Qed.

Lemma pr_conv_equiv (Σ : gctx) a (b : expr) :
  gctx_wf Σ -> pared_equiv Σ a b -> conv Σ a b.
Proof.
  intros _ H. induction H as [e | e1 e1' e2 H1 H2 IH | e1 e2 e2' H1 H2 IH].
  - exists e. split; apply rtc_refl.
  - destruct IH as (c & Hc1 & Hc2). exists c. split; [eapply rtc_l; eauto | auto].
  - destruct IH as (c & Hc1 & Hc2). exists c. split; [auto | eapply rtc_l; eauto].
Qed.

Lemma pr_conv_open (Σ : gctx) x a (b : expr) s :
  gctx_wf Σ ->
  x ∉ fv a ∪ fv b -> lc s ->
  conv Σ (open (EFVar x) a) (open (EFVar x) b) ->
  conv Σ (open s a) (open s b).
Proof.
  intros Hwf Hx Hs (c & H1 & H2).
  rewrite (subst_intro a x s) by set_solver.
  rewrite (subst_intro b x s) by set_solver.
  exists (subst x s c). split; eapply pr_rtc_subst1; eauto.
Qed.

Lemma pr_conv_open_arg (Σ : gctx) a s s' :
  gctx_wf Σ ->
  body a -> conv Σ s s' -> conv Σ (open s a) (open s' a).
Proof.
  intros Hwf [L HL] (c & H1 & H2).
  assert (forall t t', rtc (pared Σ) t t' -> rtc (pared Σ) (open t a) (open t' a)) as Hlift.
  { intros t t' H. induction H as [|t t1 t' Htt1 Ht IH]; [apply rtc_refl|].
    eapply rtc_l; [|exact IH]. eapply pr_pared_open with (L := L); eauto. }
  exists (open c a). split; auto.
Qed.

Lemma pr_conv_subst (Σ : gctx) x a (b : expr) s :
  gctx_wf Σ ->
  lc s -> lc a -> conv Σ a b -> lc b -> conv Σ (subst x s a) (subst x s b).
Proof.
  intros Hwf Hs _ (c & H1 & H2) _.
  exists (subst x s c). split; eapply pr_rtc_subst1; eauto.
Qed.

Lemma pr_conv_pi_inv (Σ : gctx) l a (b : expr) l' a' (b' : expr) :
  gctx_wf Σ ->
  conv Σ (EPi l a b) (EPi l' a' b') ->
  l = l' /\ conv Σ a a' /\
  exists L, forall x, x ∉ L ->
    conv Σ (open (EFVar x) b) (open (EFVar x) b').
Proof.
  intros Hwf (c & H1 & H2).
  destruct (pr_rtc_pi _ _ _ _ _ Hwf H1) as (a1 & b1 & -> & Ha1 & L1 & HL1).
  destruct (pr_rtc_pi _ _ _ _ _ Hwf H2) as (a2 & b2 & Hc & Ha2 & L2 & HL2).
  injection Hc as -> -> ->.
  split; [reflexivity|]. split; [exists a2; auto|].
  exists (L1 ∪ L2). intros x Hx. exists (open (EFVar x) b2). split; [apply HL1 | apply HL2]; set_solver.
Qed.

Lemma pr_conv_prod_inv (Σ : gctx) a (b : expr) a' (b' : expr) :
  gctx_wf Σ ->
  conv Σ (EProd a b) (EProd a' b') -> conv Σ a a' /\ conv Σ b b'.
Proof.
  intros Hwf (c & H1 & H2).
  destruct (pr_rtc_prod _ _ _ _ Hwf H1) as (a1 & b1 & -> & Ha1 & Hb1).
  destruct (pr_rtc_prod _ _ _ _ Hwf H2) as (a2 & b2 & Hc & Ha2 & Hb2).
  injection Hc as -> ->.
  split; [exists a2 | exists b2]; auto.
Qed.

Lemma pr_conv_sum_inv (Σ : gctx) l a (b : expr) l' a' (b' : expr) :
  gctx_wf Σ ->
  conv Σ (ESum l a b) (ESum l' a' b') ->
  l = l' /\ conv Σ a a' /\ conv Σ b b'.
Proof.
  intros Hwf (c & H1 & H2).
  destruct (pr_rtc_sum _ _ _ _ _ Hwf H1) as (a1 & b1 & -> & Ha1 & Hb1).
  destruct (pr_rtc_sum _ _ _ _ _ Hwf H2) as (a2 & b2 & Hc & Ha2 & Hb2).
  injection Hc as -> -> ->.
  split; [reflexivity|]. split; [exists a2 | exists b2]; auto.
Qed.

Lemma pr_conv_adt_inv (Σ : gctx) X Y τ τ' :
  gctx_wf Σ ->
  Σ !! X = Some (DADT τ) -> Σ !! Y = Some (DADT τ') ->
  conv Σ (EGVar X) (EGVar Y) -> X = Y.
Proof.
  intros Hwf HX HY (c & H1 & H2).
  pose proof (pr_rtc_adt _ _ _ _ Hwf HX H1). pose proof (pr_rtc_adt _ _ _ _ Hwf HY H2).
  congruence.
Qed.

Lemma pr_conv_prod (Σ : gctx) a (b : expr) a' (b' : expr) :
  gctx_wf Σ ->
  lc a -> lc b -> lc a' -> lc b' ->
  conv Σ a a' -> conv Σ b b' -> conv Σ (EProd a b) (EProd a' b').
Proof.
  intros Hwf Hla Hlb Hla' Hlb' (c1 & Ha & Ha') (c2 & Hb & Hb').
  exists (EProd c1 c2). split; eapply pr_rtc_cong2 with (f := EProd); eauto.
Qed.

Lemma pr_conv_sum (Σ : gctx) l a (b : expr) a' (b' : expr) :
  gctx_wf Σ ->
  lc a -> lc b -> lc a' -> lc b' ->
  conv Σ a a' -> conv Σ b b' -> conv Σ (ESum l a b) (ESum l a' b').
Proof.
  intros Hwf Hla Hlb Hla' Hlb' (c1 & Ha & Ha') (c2 & Hb & Hb').
  exists (ESum l c1 c2). split; eapply pr_rtc_cong2 with (f := ESum l); eauto.
Qed.

(** ---- [ob] is stable under reduction ---- *)
Lemma pr_ob_open_ (Σ : gctx) a k s : ob Σ a = true -> ob Σ (open_ k s a) = true.
Proof.
  revert k. induction a; intros kk H; simpl in H |- *; try discriminate; auto;
    rewrite ?andb_true_iff in *; try (split; [|apply IHa2]; auto; fail); try (destruct H as [[? ?] ?]; repeat split; auto; fail); try (destruct H as [? ?]; split; auto; fail).
  - destruct a1; simpl in H; try discriminate. simpl. auto.
Qed.

Lemma pr_ob_open (Σ : gctx) a s : ob Σ a = true -> ob Σ (open s a) = true.
Proof. apply pr_ob_open_. Qed.

Lemma pr_ob_open_var_ (Σ : gctx) a k x : ob Σ (open_ k (EFVar x) a) = ob Σ a.
Proof.
  revert k. induction a; intros kk; simpl; auto.
  - destruct (decide (kk = k)); reflexivity.
  - rewrite IHa1, IHa2. reflexivity.
  - rewrite IHa1, IHa2. reflexivity.
  - destruct a1; simpl; try reflexivity.
    destruct (decide (kk = k)); reflexivity.
  - rewrite IHa2, IHa3. reflexivity.
  - rewrite IHa2, IHa3. reflexivity.
Qed.

Lemma pr_ob_open_var (Σ : gctx) a x : ob Σ (open (EFVar x) a) = ob Σ a.
Proof. apply pr_ob_open_var_. Qed.

Lemma pr_ob_cof (Σ : gctx) L e e' :
  (forall x, x ∉ L -> ob Σ (open (EFVar x) e) = true -> ob Σ (open (EFVar x) e') = true) ->
  ob Σ e = true -> ob Σ e' = true.
Proof.
  intros H He. set (y := fresh L). assert (Hy : y ∉ L) by apply is_fresh.
  rewrite <- (pr_ob_open_var Σ e' y). apply H; auto.
  rewrite pr_ob_open_var. auto.
Qed.

Lemma pr_ob_pared (Σ : gctx) a (b : expr) :
  gctx_wf Σ -> pared Σ a b -> ob Σ a = true -> ob Σ b = true.
Proof.
  intros Hwf H. induction H; simpl; intros Hob; try discriminate Hob.
  - (* ROADT *)
    pose proof (Hwf _ _ H) as Hx. simpl in Hx. destruct Hx as (? & ? & Hobτ & ? & ?).
    apply pr_ob_open; auto.
  - (* RLet *)
    apply pr_ob_open. eapply pr_ob_cof; eauto.
  - (* RIf *)
    rewrite andb_true_iff in Hob. destruct b; simpl; tauto.
  - (* RCase *)
    rewrite andb_true_iff in Hob. destruct Hob as [Ha Hb].
    destruct b; apply pr_ob_open; eapply pr_ob_cof; eauto.
  - (* ROIf *)
    rewrite andb_true_iff in Hob. destruct b; simpl; tauto.
  - (* ROIfIf *)
    rewrite andb_true_iff in Hob. destruct Hob as [Ha Hb].
    rewrite (IHpared3 Ha), (IHpared4 Hb). reflexivity.
  - (* ROIfCase *)
    rewrite andb_true_iff in Hob. destruct Hob as [Ha Hb].
    assert (Hc3 : ob Σ e3' = true) by (eapply pr_ob_cof; eauto).
    assert (Hc4 : ob Σ e4' = true) by (eapply pr_ob_cof; eauto).
    rewrite Hc3, Hc4. reflexivity.
  - (* RCgrApp *)
    destruct e1; try discriminate Hob.
    inversion H; subst; try (rewrite H2 in Hob; discriminate); exact Hob.
  - (* RCgrLet *)
    eapply pr_ob_cof; eauto.
  - (* RCgrIf *)
    rewrite andb_true_iff in *. tauto.
  - rewrite andb_true_iff in *. tauto.
  - rewrite !andb_true_iff in *. tauto.
  - (* RCgrCase *)
    rewrite !andb_true_iff in Hob |- *. destruct Hob as [[? ?] ?].
    split; [split|]; auto; eapply pr_ob_cof; eauto.
  - auto.
Qed.

Lemma pr_ob_rtc (Σ : gctx) a c :
  gctx_wf Σ -> ob Σ a = true -> rtc (pared Σ) a c -> ob Σ c = true.
Proof.
  intros Hwf Ha H. induction H as [|a a1 c Haa1 Hr IH]; auto.
  apply IH. eapply pr_ob_pared; eauto.
Qed.

(** ---- small steps are parallel reductions ---- *)
Lemma pr_refl_cof (Σ : gctx) L e :
  (forall x, x ∉ L -> lc (open (EFVar x) e)) ->
  forall x, x ∉ L -> pared Σ (open (EFVar x) e) (open (EFVar x) e).
Proof. intros. apply RRefl; auto. Qed.
#[local] Hint Resolve pr_refl_cof : core.

Ltac pr_linv :=
  repeat match goal with
  | H : lc (EApp _ _) |- _ => inversion_clear H; subst
  | H : lc (EAbs _ _ _) |- _ => inversion_clear H; subst
  | H : lc (ELet _ _) |- _ => inversion_clear H; subst
  | H : lc (EIte _ _ _ _) |- _ => inversion_clear H; subst
  | H : lc (EPair _ _) |- _ => inversion_clear H; subst
  | H : lc (EProj _ _) |- _ => inversion_clear H; subst
  | H : lc (EInj _ _ _ _) |- _ => inversion_clear H; subst
  | H : lc (ECase _ _ _ _) |- _ => inversion_clear H; subst
  | H : lc (EFold _ _) |- _ => inversion_clear H; subst
  | H : lc (EUnfold _ _) |- _ => inversion_clear H; subst
  | H : lc (ESec _) |- _ => inversion_clear H; subst
  | H : lc (ETape _) |- _ => inversion_clear H; subst
  | H : lc (EMux _ _ _) |- _ => inversion_clear H; subst
  | H : lc (EProd _ _) |- _ => inversion_clear H; subst
  | H : lc (ESum _ _ _) |- _ => inversion_clear H; subst
  | H : lc (EPi _ _ _) |- _ => inversion_clear H; subst
  end.

Lemma pr_step_pared (Σ : gctx) e e' :
  gctx_wf Σ -> lc e -> Σ ⊨ e -->! e' -> pared Σ e e'.
Proof.
  intros Hwf Hlc Hs. revert Hlc. induction Hs; intros Hlc.
  all: try (inversion Hlc; subst; eauto; fail).
  - (* SApp *)
    pr_linv. eapply RApp; [apply RRefl; assumption | eapply pr_refl_cof; eassumption | assumption].
  - (* SCase *)
    pr_linv. eapply RCase; [apply RRefl; assumption | eapply pr_refl_cof; eassumption | eapply pr_refl_cof; eassumption | assumption].
  - (* SProj *)
    pr_linv. apply RProj; apply RRefl; assumption.
  - pr_linv. apply RFold; apply RRefl; assumption.
  - pr_linv. apply RTapeOIf; apply RRefl; assumption.
  - pr_linv. apply RTapePair; try apply RRefl; assumption.
  - (* SOIf *)
    inversion H; subst; cbv beta in *; pr_linv.
    + apply ROIfApp; apply RRefl; assumption.
    + apply ROIfSec; apply RRefl; assumption.
    + apply ROIfIf; apply RRefl; assumption.
    + apply ROIfProj; apply RRefl; assumption.
    + eapply ROIfCase; [apply RRefl; assumption | apply RRefl; assumption | eapply pr_refl_cof; eassumption | eapply pr_refl_cof; eassumption].
    + apply ROIfUnfold; apply RRefl; assumption.
  - (* SCtx *)
    inversion H; subst; cbv beta in *; pr_linv.
    all: try (eauto 6; fail).
Qed.
End Part_Pared1.
(* ======== Pared2 ======== *)


(** ---------- size ---------- *)
Fixpoint pr2_size (e : expr) : nat :=
  match e with
  | EProd a b => S (pr2_size a + pr2_size b)
  | ESum _ a b => S (pr2_size a + pr2_size b)
  | EPi _ a b => S (pr2_size a + pr2_size b)
  | EAbs _ a b => S (pr2_size a + pr2_size b)
  | EApp a b => S (pr2_size a + pr2_size b)
  | ELet a b => S (pr2_size a + pr2_size b)
  | EPair a b => S (pr2_size a + pr2_size b)
  | EInj _ _ a b => S (pr2_size a + pr2_size b)
  | EIte _ a b c => S (pr2_size a + pr2_size b + pr2_size c)
  | ECase _ a b c => S (pr2_size a + pr2_size b + pr2_size c)
  | EMux a b c => S (pr2_size a + pr2_size b + pr2_size c)
  | EProj _ a => S (pr2_size a)
  | EFold _ a => S (pr2_size a)
  | EUnfold _ a => S (pr2_size a)
  | ESec a => S (pr2_size a)
  | ETape a => S (pr2_size a)
  | _ => 1
  end.

Lemma pr2_size_open_ e : forall j z, pr2_size (open_ j (EFVar z) e) = pr2_size e.
Proof.
  induction e; intros j z; simpl; try reflexivity;
    try (rewrite ?IHe1, ?IHe2, ?IHe3, ?IHe; reflexivity).
  destruct (decide (j = k)); reflexivity.
Qed.

Lemma pr2_size_open e x : pr2_size (open (EFVar x) e) = pr2_size e.
Proof. apply pr2_size_open_. Qed.

(** ---------- closing ---------- *)
Fixpoint pr2_close (k : nat) (y : atom) (e : expr) : expr :=
  match e with
  | EFVar x => if decide (x = y) then EBVar k else e
  | EProd a b => EProd (pr2_close k y a) (pr2_close k y b)
  | ESum l a b => ESum l (pr2_close k y a) (pr2_close k y b)
  | EPi l a b => EPi l (pr2_close k y a) (pr2_close (S k) y b)
  | EAbs l a b => EAbs l (pr2_close k y a) (pr2_close (S k) y b)
  | EApp a b => EApp (pr2_close k y a) (pr2_close k y b)
  | ELet a b => ELet (pr2_close k y a) (pr2_close (S k) y b)
  | EIte l a b c => EIte l (pr2_close k y a) (pr2_close k y b) (pr2_close k y c)
  | EPair a b => EPair (pr2_close k y a) (pr2_close k y b)
  | EProj b a => EProj b (pr2_close k y a)
  | EInj l b a c => EInj l b (pr2_close k y a) (pr2_close k y c)
  | ECase l a b c => ECase l (pr2_close k y a) (pr2_close (S k) y b) (pr2_close (S k) y c)
  | EFold X a => EFold X (pr2_close k y a)
  | EUnfold X a => EUnfold X (pr2_close k y a)
  | ESec a => ESec (pr2_close k y a)
  | ETape a => ETape (pr2_close k y a)
  | EMux a b c => EMux (pr2_close k y a) (pr2_close k y b) (pr2_close k y c)
  | _ => e
  end.

Lemma pr2_close_fv k y e : y ∉ fv (pr2_close k y e).
Proof.
  revert k. induction e; intros j; simpl; try set_solver;
    try (specialize (IHe1 j); specialize (IHe2 (S j)); set_solver);
    try (specialize (IHe1 j); specialize (IHe2 j); set_solver);
    try (specialize (IHe j); set_solver);
    try (specialize (IHe1 j); specialize (IHe2 j); specialize (IHe3 j); set_solver);
    try (specialize (IHe1 j); specialize (IHe2 (S j)); specialize (IHe3 (S j)); set_solver).
  destruct (decide (x = y)); simpl; set_solver.
Qed.

(** locally closed at level k *)
Fixpoint pr2_lcat (k : nat) (e : expr) : Prop :=
  match e with
  | EBVar n => n < k
  | EProd a b => pr2_lcat k a /\ pr2_lcat k b
  | ESum _ a b => pr2_lcat k a /\ pr2_lcat k b
  | EPi _ a b => pr2_lcat k a /\ pr2_lcat (S k) b
  | EAbs _ a b => pr2_lcat k a /\ pr2_lcat (S k) b
  | EApp a b => pr2_lcat k a /\ pr2_lcat k b
  | ELet a b => pr2_lcat k a /\ pr2_lcat (S k) b
  | EIte _ a b c => pr2_lcat k a /\ pr2_lcat k b /\ pr2_lcat k c
  | EPair a b => pr2_lcat k a /\ pr2_lcat k b
  | EInj _ _ a b => pr2_lcat k a /\ pr2_lcat k b
  | ECase _ a b c => pr2_lcat k a /\ pr2_lcat (S k) b /\ pr2_lcat (S k) c
  | EMux a b c => pr2_lcat k a /\ pr2_lcat k b /\ pr2_lcat k c
  | EProj _ a => pr2_lcat k a
  | EFold _ a => pr2_lcat k a
  | EUnfold _ a => pr2_lcat k a
  | ESec a => pr2_lcat k a
  | ETape a => pr2_lcat k a
  | _ => True
  end.

Lemma pr2_lcat_open_ e : forall j z, pr2_lcat j (open_ j (EFVar z) e) -> pr2_lcat (S j) e.
Proof.
  induction e; intros j z H; simpl in *; try tauto;
    try (destruct H as [H1 H2]; split; eauto; fail);
    try (destruct H as [H1 [H2 H3]]; repeat split; eauto; fail);
    try (eapply IHe; eauto; fail).
    (* bvar *)
  - destruct (decide (j = k)); simpl in *; lia.
Qed.

Lemma pr2_lc_lcat e : lc e -> pr2_lcat 0 e.
Proof.
  intros H. induction H; simpl; try tauto;
    try (repeat split; eauto; fail).
  - split; auto. pose proof (H0 (fresh L) (is_fresh L)).
    eapply (pr2_lcat_open_ τ2 0); eauto.
  - split; auto. pose proof (H0 (fresh L) (is_fresh L)).
    eapply (pr2_lcat_open_ e 0); eauto.
  - split; auto. pose proof (H0 (fresh L) (is_fresh L)).
    eapply (pr2_lcat_open_ e2 0); eauto.
  - repeat split; auto.
    + pose proof (H0 (fresh L1) (is_fresh L1)). eapply (pr2_lcat_open_ e1 0); eauto.
    + pose proof (H2 (fresh L2) (is_fresh L2)). eapply (pr2_lcat_open_ e2 0); eauto.
Qed.

Lemma pr2_open_close e : forall j y, pr2_lcat j e -> open_ j (EFVar y) (pr2_close j y e) = e.
Proof.
  induction e; intros j z H; simpl in *; try reflexivity;
    try (destruct H as [H1 H2]; f_equal; eauto; fail);
    try (destruct H as [H1 [H2 H3]]; f_equal; eauto; fail);
    try (f_equal; eauto; fail).
  - destruct (decide (j = k)); [lia|reflexivity].
  - destruct (decide (x = z)); simpl.
    + subst. destruct (decide (j = j)); [reflexivity|congruence].
    + reflexivity.
Qed.

Lemma pr2_open_close_lc e y : lc e -> open (EFVar y) (pr2_close 0 y e) = e.
Proof. intros H. apply pr2_open_close. apply pr2_lc_lcat; auto. Qed.

Definition pr2_dia (Σ : gctx) (n : nat) : Prop :=
  forall a, pr2_size a < n -> forall pq c, pared Σ a pq -> pared Σ a c ->
    exists d, pared Σ pq d /\ pared Σ c d.

Lemma pr2_cof Σ n A B C L1 L2 :
  gctx_wf Σ -> pr2_dia Σ n -> pr2_size A < n ->
  (forall x, x ∉ L1 -> pared Σ (open (EFVar x) A) (open (EFVar x) B)) ->
  (forall x, x ∉ L2 -> pared Σ (open (EFVar x) A) (open (EFVar x) C)) ->
  exists D, forall x, pared Σ (open (EFVar x) B) (open (EFVar x) D) /\
                      pared Σ (open (EFVar x) C) (open (EFVar x) D).
Proof.
  intros Hwf Hdia Hsz H1 H2.
  set (y := fresh (L1 ∪ L2 ∪ fv B ∪ fv C)).
  assert (Hy : y ∉ L1 ∪ L2 ∪ fv B ∪ fv C) by apply is_fresh.
  assert (HB := H1 y ltac:(set_solver)). assert (HC := H2 y ltac:(set_solver)).
  destruct (Hdia (open (EFVar y) A) ltac:(rewrite pr2_size_open; auto) _ _ HB HC) as (d & Hd1 & Hd2).
  pose proof (pr_pared_lc _ _ _ Hwf Hd1) as [_ Hlcd].
  exists (pr2_close 0 y d). intros x.
  assert (Hfv := pr2_close_fv 0 y d).
  assert (Hoc := pr2_open_close_lc d y Hlcd).
  assert (Hrefl : pared Σ (EFVar x) (EFVar x)) by (apply pr_pared_refl; [auto|constructor]).
  rewrite (subst_intro (pr2_close 0 y d) y (EFVar x) Hfv), Hoc.
  rewrite (subst_intro B y (EFVar x)) by set_solver.
  rewrite (subst_intro C y (EFVar x)) by set_solver.
  split; apply pr_pared_subst; auto.
Qed.

(** ---------- basic facts ---------- *)
Lemma pr2_otval_lc ω : otval ω -> lc ω.
Proof. intros H; induction H; constructor; auto. Qed.

Lemma pr2_oval_lc v : oval v -> lc v.
Proof. intros H; induction H; try (constructor; auto; fail). Qed.

Lemma pr2_ovalty_ok v ω : ovalty v ω -> otval ω /\ oval v.
Proof.
  intros H; induction H.
  - split; constructor.
  - split; constructor.
  - destruct IHovalty1, IHovalty2. split; constructor; auto.
  - destruct IHovalty. rename b into bb. destruct bb; simpl in *; split;
      try (constructor; auto; fail); (apply OVBoxedInj; [constructor; auto|auto]).
Qed.

Section inv.
Context (Σ : gctx).

Lemma pr2_inv_boxedlit b c : pared Σ (EBoxedLit b) c -> c = EBoxedLit b.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma pr2_inv_lit b c : pared Σ (ELit b) c -> c = ELit b.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma pr2_inv_unitv c : pared Σ EUnitV c -> c = EUnitV.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma pr2_inv_boxedinj b τ e c : pared Σ (EBoxedInj b τ e) c -> c = EBoxedInj b τ e.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma pr2_inv_fvar x c : pared Σ (EFVar x) c -> c = EFVar x.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma pr2_inv_unitt c : pared Σ EUnitT c -> c = EUnitT.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma pr2_inv_bool l c : pared Σ (EBool l) c -> c = EBool l.
Proof. intros H; inversion H; subst; reflexivity. Qed.

Lemma pr2_inv_gvar X c : pared Σ (EGVar X) c ->
  c = EGVar X \/ exists T, Σ !! X = Some (DFun T c).
Proof. intros H; inversion H; subst; [right; eauto|left; reflexivity]. Qed.

End inv.

Ltac pr2_refl := match goal with
  | Hwf : gctx_wf ?Σ |- pared ?Σ ?a ?a => apply pr_pared_refl; [exact Hwf|solve [eauto using lc_open_cof]]
  end.

Lemma pr2_inv_pair Σ (Hwf : gctx_wf Σ) e1 e2 c : pared Σ (EPair e1 e2) c ->
  exists e1' e2', c = EPair e1' e2' /\ pared Σ e1 e1' /\ pared Σ e2 e2'.
Proof.
  intros H. inversion H; subst.
  - eauto.
  - match goal with Hl : lc _ |- _ => inversion Hl; subst end.
    exists e1, e2; split; [reflexivity|]; split; apply pr_pared_refl; auto.
Qed.

Lemma pr2_inv_fold Σ (Hwf : gctx_wf Σ) X e c : pared Σ (EFold X e) c ->
  exists e', c = EFold X e' /\ pared Σ e e'.
Proof.
  intros H. inversion H; subst.
  - eauto.
  - match goal with Hl : lc _ |- _ => inversion Hl; subst end.
    exists e; split; [reflexivity|]; apply pr_pared_refl; auto.
Qed.

Lemma pr2_inv_abs Σ (Hwf : gctx_wf Σ) l τ B c : pared Σ (EAbs l τ B) c ->
  exists τ' B' L, c = EAbs l τ' B' /\ pared Σ τ τ' /\
    forall x, x ∉ L -> pared Σ (open (EFVar x) B) (open (EFVar x) B').
Proof.
  intros H. inversion H; subst.
  - do 3 eexists; split; [reflexivity|split; eassumption].
  - match goal with Hl : lc _ |- _ => inversion Hl; subst end.
    exists τ, B, L; split; [reflexivity|]; split; [apply pr_pared_refl; auto|intros x Hx; apply pr_pared_refl; auto].
Qed.

Lemma pr2_inv_inj_pub Σ (Hwf : gctx_wf Σ) b τ e c : pared Σ (EInj false b τ e) c ->
  exists τ' e', c = EInj false b τ' e' /\ pared Σ τ τ' /\ pared Σ e e'.
Proof.
  intros H. inversion H; subst.
  - eauto.
  - match goal with Hl : lc _ |- _ => inversion Hl; subst end.
    exists τ, e; split; [reflexivity|]; split; apply pr_pared_refl; auto.
Qed.

Lemma pr2_inv_oif Σ (Hwf : gctx_wf Σ) b e1 e2 c :
  pared Σ (EIte true (EBoxedLit b) e1 e2) c ->
  exists e1' e2', pared Σ e1 e1' /\ pared Σ e2 e2' /\
    (c = EIte true (EBoxedLit b) e1' e2' \/ c = if b then e1' else e2').
Proof.
  intros H. inversion H; subst.
  - eauto 10.
  - match goal with H0 : pared _ (EBoxedLit _) _ |- _ => apply pr2_inv_boxedlit in H0; subst end.
    eauto 10.
  - match goal with Hl : lc _ |- _ => inversion Hl; subst end.
    exists e1, e2; repeat split; try (apply pr_pared_refl; auto; fail). auto.
Qed.

Lemma pr2_woval_pared Σ (Hwf : gctx_wf Σ) e e' : woval e -> pared Σ e e' -> woval e'.
Proof.
  intros H. revert e'. induction H; intros e' Hp.
  - apply pr2_inv_unitv in Hp; subst; constructor.
  - apply pr2_inv_boxedlit in Hp; subst; constructor.
  - apply pr2_inv_pair in Hp; auto. destruct Hp as (? & ? & -> & ? & ?). constructor; auto.
  - apply pr2_inv_boxedinj in Hp; subst; constructor; auto.
  - apply pr2_inv_oif in Hp; auto. destruct Hp as (? & ? & ? & ? & [-> | ->]).
    + constructor; auto.
    + destruct b; simpl; auto.
Qed.

Lemma pr2_triv_l Σ (Hwf : gctx_wf Σ) a c : pared Σ a c -> exists d, pared Σ a d /\ pared Σ c d.
Proof. intros H. exists c; split; auto. apply pr_pared_refl; auto. apply (pr_pared_lc _ _ _ Hwf H). Qed.

Lemma pr2_triv_r Σ (Hwf : gctx_wf Σ) a c : pared Σ a c -> exists d, pared Σ c d /\ pared Σ a d.
Proof. intros H. destruct (pr2_triv_l _ Hwf _ _ H) as (d & ? & ?). eauto. Qed.



Lemma pr2_ite Σ (b : bool) (x y x' y' : expr) :
  pared Σ x x' -> pared Σ y y' -> pared Σ (if b then x else y) (if b then x' else y').
Proof. destruct b; auto. Qed.

Lemma pr2_open Σ (Hwf : gctx_wf Σ) a bq s s' :
  (forall x, pared Σ (open (EFVar x) a) (open (EFVar x) bq)) ->
  pared Σ s s' -> pared Σ (open s a) (open s' bq).
Proof. intros. eapply (pr_pared_open _ ∅); eauto. Qed.

Definition pr2_mk (b c : expr) : Prop := True.
Lemma pr2_mk_I bq c : pr2_mk bq c. Proof. constructor. Qed.

Ltac pr2_nomark b c := tryif (match goal with _ : pr2_mk b c |- _ => idtac end) then fail else idtac.

(** saturation: apply the induction hypothesis to all pairs of reductions
    of the same (small) term; cofinite pairs yield [HD1], [HD2]. *)
Ltac pr2_sat IH :=
  match type of IH with pr2_dia ?Sg ?n =>
  repeat first
  [ match goal with
    | H1 : pared Sg ?a ?b, H2 : pared Sg ?a ?c |- _ =>
        assert_fails (constr_eq b c);
        pr2_nomark b c;
        let Hs := fresh "Hs" in
        assert (Hs : pr2_size a < n) by (simpl in *; lia);
        let P := fresh "P" in
        pose proof (IH _ Hs _ _ H1 H2) as P;
        let d := fresh "d" in let h1 := fresh "Hd" in let h2 := fresh "Hd" in
        destruct P as (d & h1 & h2);
        assert (pr2_mk b c) by constructor; assert (pr2_mk c b) by constructor;
        clear Hs
    end
  | match goal with
    | H1 : forall x, x ∉ ?L1 -> pared Sg (open (EFVar x) ?A) (open (EFVar x) ?B),
      H2 : forall x, x ∉ ?L2 -> pared Sg (open (EFVar x) ?A) (open (EFVar x) ?C) |- _ =>
        assert_fails (constr_eq B C);
        pr2_nomark B C;
        let Hs := fresh "Hs" in
        assert (Hs : pr2_size A < n) by (simpl in *; lia);
        let HD := fresh "HD" in
        let D := fresh "D" in
        destruct (pr2_cof Sg n A B C L1 L2 ltac:(assumption) IH Hs H1 H2) as (D & HD);
        assert (pr2_mk B C) by constructor; assert (pr2_mk C B) by constructor;
        let HD1 := fresh "HD1" in let HD2 := fresh "HD2" in
        pose proof (fun x => proj1 (HD x)) as HD1;
        pose proof (fun x => proj2 (HD x)) as HD2;
        clear HD Hs
    end
  ]
  end.

Ltac pr2_open_fin :=
  eexists (open _ _); split; (eapply pr2_open; [assumption | intros; eauto | eauto]).

Lemma pr2_comp_app Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) l τ B A A1 B1 L :
  pr2_size (EApp (EAbs l τ B) A) < S n -> lc τ -> pared Σ A A1 ->
  (forall x, x ∉ L -> pared Σ (open (EFVar x) B) (open (EFVar x) B1)) ->
  forall c, pared Σ (EApp (EAbs l τ B) A) c ->
  exists d, pared Σ (open A1 B1) d /\ pared Σ c d.
Proof.
  intros Hsz Hτ HA HB c H.
  assert (Hab : pared Σ (EApp (EAbs l τ B) A) (open A1 B1)) by (econstructor; eauto).
  inversion H; subst.
  - (* RApp *)
    pr2_sat IH. pr2_open_fin.
  - (* RCgrApp *)
    match goal with Hf : pared _ (EAbs _ _ _) _ |- _ => apply pr2_inv_abs in Hf; auto; destruct Hf as (τ' & B2 & L2 & -> & Hτ' & HB2) end.
    pr2_sat IH.
    eexists (open _ _); split; [eapply pr2_open; [assumption | intros; eauto | eauto]|].
    eapply RApp with (L := ∅); [eauto | intros; eauto | apply (pr_pared_lc _ _ _ Hwf Hτ')].
  - eapply pr2_triv_r; eauto.
Qed.

Lemma pr2_wf_fun Σ (Hwf : gctx_wf Σ) X T e : Σ !! X = Some (DFun T e) -> lc e.
Proof. intros H. destruct T as [l τ]. apply Hwf in H. simpl in H. tauto. Qed.

Lemma pr2_wf_oadt Σ (Hwf : gctx_wf Σ) X τ' τ :
  Σ !! X = Some (DOADT τ' τ) -> exists L, forall x, x ∉ L -> lc (open (EFVar x) τ).
Proof. intros H. apply Hwf in H. simpl in H. destruct H as (_ & [L HL] & _). eauto. Qed.

Lemma pr2_comp_fun Σ (Hwf : gctx_wf Σ) X T e :
  Σ !! X = Some (DFun T e) ->
  forall c, pared Σ (EGVar X) c -> exists d, pared Σ e d /\ pared Σ c d.
Proof.
  intros HX c H. pose proof (pr2_wf_fun _ Hwf _ _ _ HX) as Hlc.
  destruct (pr2_inv_gvar _ _ _ H) as [-> | [T' HT]].
  - exists e; split; [apply pr_pared_refl; auto | eapply RFun; eauto].
  - rewrite HX in HT. inversion HT; subst. exists c; split; apply pr_pared_refl; auto.
Qed.

Lemma pr2_comp_oadt Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) X τ' τ e e' :
  pr2_size (EApp (EGVar X) e) < S n -> Σ !! X = Some (DOADT τ' τ) -> pared Σ e e' ->
  forall c, pared Σ (EApp (EGVar X) e) c ->
  exists d, pared Σ (open e' τ) d /\ pared Σ c d.
Proof.
  intros Hsz HX He c H.
  destruct (pr2_wf_oadt _ Hwf _ _ _ HX) as [L HL].
  assert (Hab : pared Σ (EApp (EGVar X) e) (open e' τ)) by (econstructor; eauto).
  inversion H; subst.
  - match goal with H1 : Σ !! X = _, H2 : Σ !! X = _ |- _ => rewrite H1 in H2; inversion H2; subst end.
    pr2_sat IH.
    eexists (open _ _); split; (eapply (pr_pared_open _ L); [assumption | intros; apply pr_pared_refl; auto | eauto]).
  - match goal with Hf : pared _ (EGVar _) _ |- _ => destruct (pr2_inv_gvar _ _ _ Hf) as [-> | [T' HT]] end;
      [|rewrite HX in HT; discriminate].
    pr2_sat IH.
    eexists (open _ _); split; [eapply (pr_pared_open _ L); [assumption | intros; apply pr_pared_refl; auto | eauto]|].
    eapply ROADT; eauto.
  - eapply pr2_triv_r; eauto.
Qed.

Ltac pr2_invs :=
  match goal with Hwf0 : gctx_wf _ |- _ =>
  repeat match goal with
  | H : pared ?Σ (EAbs _ _ _) _ |- _ =>
      let Hi := fresh "Hi" in
      pose proof (pr2_inv_abs _ Hwf0 _ _ _ _ H) as Hi; clear H;
      destruct Hi as (? & ? & ? & -> & ? & ?)
  | H : pared ?Σ (EPair _ _) _ |- _ =>
      let Hi := fresh "Hi" in
      pose proof (pr2_inv_pair _ Hwf0 _ _ _ H) as Hi; clear H;
      destruct Hi as (? & ? & -> & ? & ?)
  | H : pared ?Σ (EFold _ _) _ |- _ =>
      let Hi := fresh "Hi" in
      pose proof (pr2_inv_fold _ Hwf0 _ _ _ H) as Hi; clear H;
      destruct Hi as (? & -> & ?)
  | H : pared ?Σ (EInj false _ _ _) _ |- _ =>
      let Hi := fresh "Hi" in
      pose proof (pr2_inv_inj_pub _ Hwf0 _ _ _ _ H) as Hi; clear H;
      destruct Hi as (? & ? & -> & ? & ?)
  | H : pared ?Σ (EBoxedLit _) _ |- _ => apply pr2_inv_boxedlit in H; subst
  | H : pared ?Σ (ELit _) _ |- _ => apply pr2_inv_lit in H; subst
  | H : pared ?Σ EUnitV _ |- _ => apply pr2_inv_unitv in H; subst
  | H : pared ?Σ (EBoxedInj _ _ _) _ |- _ => apply pr2_inv_boxedinj in H; subst
  end
  end.

Lemma pr2_comp_let Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) e1 e2 e1' e2' L :
  pr2_size (ELet e1 e2) < S n -> pared Σ e1 e1' ->
  (forall x, x ∉ L -> pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) ->
  forall c, pared Σ (ELet e1 e2) c ->
  exists d, pared Σ (open e1' e2') d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (ELet e1 e2) (open e1' e2')) by (econstructor; eauto).
  inversion H; subst.
  - pr2_sat IH. pr2_open_fin.
  - pr2_sat IH.
    eexists (open _ _); split; [eapply pr2_open; [assumption | intros; eauto | eauto]|].
    eapply RLet with (L := ∅); [eauto | intros; eauto].
  - eapply pr2_triv_r; eauto.
Qed.

Lemma pr2_comp_proj Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e1' e2' :
  pr2_size (EProj b (EPair e1 e2)) < S n -> pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (EProj b (EPair e1 e2)) c ->
  exists d, pared Σ (if b then e1' else e2') d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (EProj b (EPair e1 e2)) (if b then e1' else e2')) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (if b then _ else _); split; apply pr2_ite; eauto.
  - pr2_invs. pr2_sat IH. eexists (if b then _ else _); split; [apply pr2_ite; eauto | eapply RProj; eauto].
Qed.

Lemma pr2_comp_unfold Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) X X' e e' :
  pr2_size (EUnfold X (EFold X' e)) < S n -> pared Σ e e' ->
  forall c, pared Σ (EUnfold X (EFold X' e)) c ->
  exists d, pared Σ e' d /\ pared Σ c d.
Proof.
  intros Hsz H1 c H.
  assert (Hab : pared Σ (EUnfold X (EFold X' e)) e') by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists; split; eauto.
  - pr2_invs. pr2_sat IH. eexists; split; [eauto|eapply RFold; eauto].
Qed.

Lemma pr2_comp_if Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e1' e2' :
  pr2_size (EIte false (ELit b) e1 e2) < S n -> pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (EIte false (ELit b) e1 e2) c ->
  exists d, pared Σ (if b then e1' else e2') d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (EIte false (ELit b) e1 e2) (if b then e1' else e2')) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (if b then _ else _); split; apply pr2_ite; eauto.
  - pr2_invs. pr2_sat IH. eexists (if b then _ else _); split; [apply pr2_ite; eauto | eapply RIf; eauto].
Qed.

Lemma pr2_refl_boxedlit Σ (Hwf : gctx_wf Σ) b : pared Σ (EBoxedLit b) (EBoxedLit b).
Proof. apply pr_pared_refl; auto; constructor. Qed.

Lemma pr2_comp_mux Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e1' e2' :
  pr2_size (EMux (EBoxedLit b) e1 e2) < S n -> pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (EMux (EBoxedLit b) e1 e2) c ->
  exists d, pared Σ (if b then e1' else e2') d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (EMux (EBoxedLit b) e1 e2) (if b then e1' else e2')) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (if b then _ else _); split; apply pr2_ite; eauto.
  - pr2_invs. pr2_sat IH. eexists (if b then _ else _); split; [apply pr2_ite; eauto | eapply RMux; eauto].
Qed.

Lemma pr2_comp_sec Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b :
  forall c, pared Σ (ESec (ELit b)) c -> exists d, pared Σ (EBoxedLit b) d /\ pared Σ c d.
Proof.
  intros c H.
  assert (Hab : pared Σ (ESec (ELit b)) (EBoxedLit b)) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - exists (EBoxedLit b); split; apply pr2_refl_boxedlit; auto.
  - pr2_invs. exists (EBoxedLit b); split; [apply pr2_refl_boxedlit; auto | eauto].
Qed.

Lemma pr2_otval_pared Σ (Hwf : gctx_wf Σ) ω c : otval ω -> pared Σ ω c -> c = ω.
Proof. intros. eapply pr_otval_rtc; eauto. apply rtc_once; auto. Qed.

Lemma pr2_oval_pared Σ (Hwf : gctx_wf Σ) v c : oval v -> pared Σ v c -> c = v.
Proof. intros. eapply pr_oval_rtc; eauto. apply rtc_once; auto. Qed.

Lemma pr2_comp_oinj Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b ω v :
  otval ω -> oval v ->
  forall c, pared Σ (EInj true b ω v) c -> exists d, pared Σ (EBoxedInj b ω v) d /\ pared Σ c d.
Proof.
  intros Hω Hv c H.
  assert (Hab : pared Σ (EInj true b ω v) (EBoxedInj b ω v)) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - exists (EBoxedInj b ω v); split; apply pr_pared_refl; auto; constructor; auto.
  - match goal with Ho : pared _ ω ?x, Hv' : pared _ v ?y |- _ =>
      apply (pr2_otval_pared _ Hwf _ _ Hω) in Ho; apply (pr2_oval_pared _ Hwf _ _ Hv) in Hv'; subst end.
    eapply pr2_triv_r; eauto.
Qed.

Lemma pr2_comp_oif Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e1' e2' :
  pr2_size (EIte true (EBoxedLit b) e1 e2) < S n -> pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (EIte true (EBoxedLit b) e1 e2) c ->
  exists d, pared Σ (if b then e1' else e2') d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (EIte true (EBoxedLit b) e1 e2) (if b then e1' else e2')) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (if b then _ else _); split; apply pr2_ite; eauto.
  - pr2_invs. pr2_sat IH. eexists (if b then _ else _); split; [apply pr2_ite; eauto | eapply ROIf; eauto].
Qed.

Lemma pr2_comp_tape_unit Σ (Hwf : gctx_wf Σ) :
  forall c, pared Σ (ETape EUnitV) c -> exists d, pared Σ EUnitV d /\ pared Σ c d.
Proof.
  intros c H.
  assert (Hab : pared Σ (ETape EUnitV) EUnitV) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - exists EUnitV; split; apply pr_pared_refl; auto; constructor.
  - pr2_invs. exists EUnitV; split; [apply pr_pared_refl; auto; constructor | eauto].
Qed.

Lemma pr2_comp_tape_lit Σ (Hwf : gctx_wf Σ) b :
  forall c, pared Σ (ETape (EBoxedLit b)) c -> exists d, pared Σ (EBoxedLit b) d /\ pared Σ c d.
Proof.
  intros c H.
  assert (Hab : pared Σ (ETape (EBoxedLit b)) (EBoxedLit b)) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - exists (EBoxedLit b); split; apply pr2_refl_boxedlit; auto.
  - pr2_invs. exists (EBoxedLit b); split; [apply pr2_refl_boxedlit; auto | eauto].
Qed.

Lemma pr2_comp_tape_inj Σ (Hwf : gctx_wf Σ) b ω v : otval ω -> oval v ->
  forall c, pared Σ (ETape (EBoxedInj b ω v)) c -> exists d, pared Σ (EBoxedInj b ω v) d /\ pared Σ c d.
Proof.
  intros Hω Hv c H.
  assert (Hab : pared Σ (ETape (EBoxedInj b ω v)) (EBoxedInj b ω v)) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail); pr2_invs;
    exists (EBoxedInj b ω v); split; first [solve [auto] | (apply pr_pared_refl; auto; constructor; auto)].
Qed.

Lemma pr2_comp_tape_pair Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) e1 e2 e1' e2' :
  pr2_size (ETape (EPair e1 e2)) < S n -> woval e1 -> woval e2 -> pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (ETape (EPair e1 e2)) c ->
  exists d, pared Σ (EPair (ETape e1') (ETape e2')) d /\ pared Σ c d.
Proof.
  intros Hsz W1 W2 H1 H2 c H.
  assert (Hab : pared Σ (ETape (EPair e1 e2)) (EPair (ETape e1') (ETape e2'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EPair (ETape _) (ETape _)); split; eapply RCgrPair; eapply RCgrTape; eauto.
  - pr2_invs. pr2_sat IH.
    eexists (EPair (ETape _) (ETape _)); split; [eapply RCgrPair; eapply RCgrTape; eauto|].
    eapply RTapePair; eauto using pr2_woval_pared.
Qed.

Lemma pr2_comp_tape_oif Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e1' e2' :
  pr2_size (ETape (EIte true (EBoxedLit b) e1 e2)) < S n -> pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (ETape (EIte true (EBoxedLit b) e1 e2)) c ->
  exists d, pared Σ (EMux (EBoxedLit b) (ETape e1') (ETape e2')) d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (ETape (EIte true (EBoxedLit b) e1 e2)) (EMux (EBoxedLit b) (ETape e1') (ETape e2'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EMux (EBoxedLit b) (ETape _) (ETape _));
      split; (eapply RCgrMux; [apply pr2_refl_boxedlit; auto | eapply RCgrTape; eauto | eapply RCgrTape; eauto]).
  - match goal with Hf : pared _ (EIte true (EBoxedLit _) _ _) _ |- _ =>
      pose proof (pr2_inv_oif _ Hwf _ _ _ _ Hf) as Hi; clear Hf; destruct Hi as (? & ? & ? & ? & [-> | ->]) end.
    + pr2_sat IH. eexists (EMux (EBoxedLit b) (ETape _) (ETape _)); split.
      * eapply RCgrMux; [apply pr2_refl_boxedlit; auto | eapply RCgrTape; eauto | eapply RCgrTape; eauto].
      * eapply RTapeOIf; eauto.
    + pr2_sat IH. eexists (if b then ETape _ else ETape _); split.
      * eapply RMux; eapply RCgrTape; eauto.
      * destruct b; simpl; eapply RCgrTape; eauto.
Qed.

Lemma pr2_RCgrCase' Σ l e0 e1 e2 e0' e1' e2' :
  pared Σ e0 e0' ->
  (forall x, pared Σ (open (EFVar x) e1) (open (EFVar x) e1')) ->
  (forall x, pared Σ (open (EFVar x) e2) (open (EFVar x) e2') ) ->
  pared Σ (ECase l e0 e1 e2) (ECase l e0' e1' e2').
Proof. intros. eapply RCgrCase with (L1 := ∅) (L2 := ∅); eauto. Qed.

Ltac pr2_cgrif :=
  eapply RCgrIf; [apply pr2_refl_boxedlit; auto | | ].

Ltac pr2_inv_oif_prem :=
  match goal with Hwf0 : gctx_wf _ |- _ =>
  match goal with Hf : pared _ (EIte true (EBoxedLit _) _ _) _ |- _ =>
    let Hi := fresh "Hi" in
    pose proof (pr2_inv_oif _ Hwf0 _ _ _ _ Hf) as Hi; clear Hf;
    destruct Hi as (? & ? & ? & ? & [-> | ->])
  end end.

Lemma pr2_comp_oif_app Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e e1' e2' e' :
  pr2_size (EApp (EIte true (EBoxedLit b) e1 e2) e) < S n ->
  pared Σ e1 e1' -> pared Σ e2 e2' -> pared Σ e e' ->
  forall c, pared Σ (EApp (EIte true (EBoxedLit b) e1 e2) e) c ->
  exists d, pared Σ (EIte true (EBoxedLit b) (EApp e1' e') (EApp e2' e')) d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 H3 c H.
  assert (Hab : pared Σ (EApp (EIte true (EBoxedLit b) e1 e2) e) (EIte true (EBoxedLit b) (EApp e1' e') (EApp e2' e'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EIte true (EBoxedLit b) (EApp _ _) (EApp _ _)); split;
      (pr2_cgrif; eapply RCgrApp; eauto).
  - pr2_inv_oif_prem.
    + pr2_sat IH. eexists (EIte true (EBoxedLit b) (EApp _ _) (EApp _ _)); split.
      * pr2_cgrif; eapply RCgrApp; eauto.
      * eapply ROIfApp; eauto.
    + pr2_sat IH. eexists (if b then EApp _ _ else EApp _ _); split.
      * eapply ROIf; eapply RCgrApp; eauto.
      * destruct b; simpl; eapply RCgrApp; eauto.
Qed.

Lemma pr2_comp_oif_sec Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e1' e2' :
  pr2_size (ESec (EIte true (EBoxedLit b) e1 e2)) < S n ->
  pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (ESec (EIte true (EBoxedLit b) e1 e2)) c ->
  exists d, pared Σ (EIte true (EBoxedLit b) (ESec e1') (ESec e2')) d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (ESec (EIte true (EBoxedLit b) e1 e2)) (EIte true (EBoxedLit b) (ESec e1') (ESec e2'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EIte true (EBoxedLit b) (ESec _) (ESec _)); split;
      (pr2_cgrif; eapply RCgrSec; eauto).
  - pr2_inv_oif_prem.
    + pr2_sat IH. eexists (EIte true (EBoxedLit b) (ESec _) (ESec _)); split.
      * pr2_cgrif; eapply RCgrSec; eauto.
      * eapply ROIfSec; eauto.
    + pr2_sat IH. eexists (if b then ESec _ else ESec _); split.
      * eapply ROIf; eapply RCgrSec; eauto.
      * destruct b; simpl; eapply RCgrSec; eauto.
Qed.

Lemma pr2_comp_oif_proj Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b b' e1 e2 e1' e2' :
  pr2_size (EProj b' (EIte true (EBoxedLit b) e1 e2)) < S n ->
  pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (EProj b' (EIte true (EBoxedLit b) e1 e2)) c ->
  exists d, pared Σ (EIte true (EBoxedLit b) (EProj b' e1') (EProj b' e2')) d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (EProj b' (EIte true (EBoxedLit b) e1 e2)) (EIte true (EBoxedLit b) (EProj b' e1') (EProj b' e2'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EIte true (EBoxedLit b) (EProj b' _) (EProj b' _)); split;
      (pr2_cgrif; eapply RCgrProj; eauto).
  - pr2_inv_oif_prem.
    + pr2_sat IH. eexists (EIte true (EBoxedLit b) (EProj b' _) (EProj b' _)); split.
      * pr2_cgrif; eapply RCgrProj; eauto.
      * eapply ROIfProj; eauto.
    + pr2_sat IH. eexists (if b then EProj b' _ else EProj b' _); split.
      * eapply ROIf; eapply RCgrProj; eauto.
      * destruct b; simpl; eapply RCgrProj; eauto.
Qed.

Lemma pr2_comp_oif_unfold Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) X b e1 e2 e1' e2' :
  pr2_size (EUnfold X (EIte true (EBoxedLit b) e1 e2)) < S n ->
  pared Σ e1 e1' -> pared Σ e2 e2' ->
  forall c, pared Σ (EUnfold X (EIte true (EBoxedLit b) e1 e2)) c ->
  exists d, pared Σ (EIte true (EBoxedLit b) (EUnfold X e1') (EUnfold X e2')) d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 c H.
  assert (Hab : pared Σ (EUnfold X (EIte true (EBoxedLit b) e1 e2)) (EIte true (EBoxedLit b) (EUnfold X e1') (EUnfold X e2'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EIte true (EBoxedLit b) (EUnfold X _) (EUnfold X _)); split;
      (pr2_cgrif; eapply RCgrUnfold; eauto).
  - pr2_inv_oif_prem.
    + pr2_sat IH. eexists (EIte true (EBoxedLit b) (EUnfold X _) (EUnfold X _)); split.
      * pr2_cgrif; eapply RCgrUnfold; eauto.
      * eapply ROIfUnfold; eauto.
    + pr2_sat IH. eexists (if b then EUnfold X _ else EUnfold X _); split.
      * eapply ROIf; eapply RCgrUnfold; eauto.
      * destruct b; simpl; eapply RCgrUnfold; eauto.
Qed.

Lemma pr2_comp_oif_if Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e3 e4 e1' e2' e3' e4' :
  pr2_size (EIte false (EIte true (EBoxedLit b) e1 e2) e3 e4) < S n ->
  pared Σ e1 e1' -> pared Σ e2 e2' -> pared Σ e3 e3' -> pared Σ e4 e4' ->
  forall c, pared Σ (EIte false (EIte true (EBoxedLit b) e1 e2) e3 e4) c ->
  exists d, pared Σ (EIte true (EBoxedLit b) (EIte false e1' e3' e4') (EIte false e2' e3' e4')) d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 H3 H4 c H.
  assert (Hab : pared Σ (EIte false (EIte true (EBoxedLit b) e1 e2) e3 e4) (EIte true (EBoxedLit b) (EIte false e1' e3' e4') (EIte false e2' e3' e4'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EIte true (EBoxedLit b) (EIte false _ _ _) (EIte false _ _ _)); split;
      (pr2_cgrif; eapply RCgrIf; eauto).
  - pr2_inv_oif_prem.
    + pr2_sat IH. eexists (EIte true (EBoxedLit b) (EIte false _ _ _) (EIte false _ _ _)); split.
      * pr2_cgrif; eapply RCgrIf; eauto.
      * eapply ROIfIf; eauto.
    + pr2_sat IH. eexists (if b then EIte false _ _ _ else EIte false _ _ _); split.
      * eapply ROIf; eapply RCgrIf; eauto.
      * destruct b; simpl; eapply RCgrIf; eauto.
Qed.

Lemma pr2_comp_oif_case Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b e1 e2 e3 e4 e1' e2' e3' e4' L1 L2 :
  pr2_size (ECase false (EIte true (EBoxedLit b) e1 e2) e3 e4) < S n ->
  pared Σ e1 e1' -> pared Σ e2 e2' ->
  (forall x, x ∉ L1 -> pared Σ (open (EFVar x) e3) (open (EFVar x) e3')) ->
  (forall x, x ∉ L2 -> pared Σ (open (EFVar x) e4) (open (EFVar x) e4')) ->
  forall c, pared Σ (ECase false (EIte true (EBoxedLit b) e1 e2) e3 e4) c ->
  exists d, pared Σ (EIte true (EBoxedLit b) (ECase false e1' e3' e4') (ECase false e2' e3' e4')) d /\ pared Σ c d.
Proof.
  intros Hsz H1 H2 H3 H4 c H.
  assert (Hab : pared Σ (ECase false (EIte true (EBoxedLit b) e1 e2) e3 e4) (EIte true (EBoxedLit b) (ECase false e1' e3' e4') (ECase false e2' e3' e4'))) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (EIte true (EBoxedLit b) (ECase false _ _ _) (ECase false _ _ _)); split;
      (pr2_cgrif; eapply pr2_RCgrCase'; eauto).
  - pr2_inv_oif_prem.
    + pr2_sat IH. eexists (EIte true (EBoxedLit b) (ECase false _ _ _) (ECase false _ _ _)); split.
      * pr2_cgrif; eapply pr2_RCgrCase'; eauto.
      * eapply ROIfCase with (L1 := ∅) (L2 := ∅); eauto.
    + pr2_sat IH. eexists (if b then ECase false _ _ _ else ECase false _ _ _); split.
      * eapply ROIf; eapply pr2_RCgrCase'; eauto.
      * destruct b; simpl; eapply pr2_RCgrCase'; eauto.
Qed.

Lemma pr2_comp_case Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b τ e0 e1 e2 e0' e1' e2' L1 L2 :
  pr2_size (ECase false (EInj false b τ e0) e1 e2) < S n -> lc τ ->
  pared Σ e0 e0' ->
  (forall x, x ∉ L1 -> pared Σ (open (EFVar x) e1) (open (EFVar x) e1')) ->
  (forall x, x ∉ L2 -> pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) ->
  forall c, pared Σ (ECase false (EInj false b τ e0) e1 e2) c ->
  exists d, pared Σ (if b then open e0' e1' else open e0' e2') d /\ pared Σ c d.
Proof.
  intros Hsz Hτ H1 H2 H3 c H.
  assert (Hab : pared Σ (ECase false (EInj false b τ e0) e1 e2) (if b then open e0' e1' else open e0' e2')) by (econstructor; eauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (if b then open _ _ else open _ _); split;
      (apply pr2_ite; (eapply pr2_open; [assumption | intros; eauto | eauto])).
  - pr2_invs. pr2_sat IH. eexists (if b then open _ _ else open _ _); split.
    + apply pr2_ite; (eapply pr2_open; [assumption | intros; eauto | eauto]).
    + eapply RCase with (L1 := ∅) (L2 := ∅); [eauto | intros; eauto | intros; eauto | ].
      match goal with Hp : pared _ τ ?t |- lc ?t => exact (proj2 (pr_pared_lc _ _ _ Hwf Hp)) end.
Qed.

Lemma pr2_ROIf_live Σ (Hwf : gctx_wf Σ) (b : bool) (X Y X' Y' : expr) :
  lc (EIte true (EBoxedLit b) X Y) ->
  (b = true -> pared Σ X X') -> (b = false -> pared Σ Y Y') ->
  pared Σ (EIte true (EBoxedLit b) X Y) (if b then X' else Y').
Proof.
  intros Hlc H1 H2. inversion Hlc; subst.
  destruct b.
  - exact (ROIf Σ true X Y X' Y (H1 eq_refl) (pr_pared_refl _ _ Hwf H7)).
  - exact (ROIf Σ false X Y X Y' (pr_pared_refl _ _ Hwf H6) (H2 eq_refl)).
Qed.

Lemma pr2_ocase_done Σ (Hwf : gctx_wf Σ) (b : bool) (v v1 v2 E1 E2 D1 D2 : expr) :
  lc (EIte true (EBoxedLit b) (if b then open v E1 else open v1 E1) (if b then open v2 E2 else open v E2)) ->
  (forall x, pared Σ (open (EFVar x) E1) (open (EFVar x) D1)) ->
  (forall x, pared Σ (open (EFVar x) E2) (open (EFVar x) D2)) ->
  lc v ->
  pared Σ (EIte true (EBoxedLit b) (if b then open v E1 else open v1 E1) (if b then open v2 E2 else open v E2))
          (if b then open v D1 else open v D2).
Proof.
  intros Hlc H1 H2 Hv. apply pr2_ROIf_live; auto.
  - intros ->. simpl. apply pr2_open; auto. apply pr_pared_refl; auto.
  - intros ->. simpl. apply pr2_open; auto. apply pr_pared_refl; auto.
Qed.

Lemma pr2_comp_ocase Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) b ω1 ω2 v v1 v2 e1 e2 e1' e2' L1 L2 :
  pr2_size (ECase true (EBoxedInj b (ESum true ω1 ω2) v) e1 e2) < S n ->
  oval v -> ovalty v1 ω1 -> ovalty v2 ω2 ->
  (forall x, x ∉ L1 -> pared Σ (open (EFVar x) e1) (open (EFVar x) e1')) ->
  (forall x, x ∉ L2 -> pared Σ (open (EFVar x) e2) (open (EFVar x) e2')) ->
  forall c, pared Σ (ECase true (EBoxedInj b (ESum true ω1 ω2) v) e1 e2) c ->
  exists d, pared Σ (EIte true (EBoxedLit b) (if b then open v e1' else open v1 e1')
                        (if b then open v2 e2' else open v e2')) d /\ pared Σ c d.
Proof.
  intros Hsz Hv Hv1 Hv2 H1 H2 c H.
  assert (Hab : pared Σ (ECase true (EBoxedInj b (ESum true ω1 ω2) v) e1 e2)
    (EIte true (EBoxedLit b) (if b then open v e1' else open v1 e1') (if b then open v2 e2' else open v e2')))
    by (econstructor; eauto).
  assert (Hlcv : lc v) by (apply pr2_oval_lc; auto).
  assert (Hlcv1 : lc v1) by (apply pr2_oval_lc; apply pr2_ovalty_ok in Hv1; tauto).
  assert (Hlcv2 : lc v2) by (apply pr2_oval_lc; apply pr2_ovalty_ok in Hv2; tauto).
  inversion H; subst; try (eapply pr2_triv_r; eauto; fail).
  - pr2_sat IH. eexists (if b then open _ _ else open _ _); split.
    + eapply (pr2_ocase_done _ Hwf); [exact (proj2 (pr_pared_lc _ _ _ Hwf Hab)) | eauto | eauto | auto].
    + eapply (pr2_ocase_done _ Hwf); [exact (proj2 (pr_pared_lc _ _ _ Hwf H)) | eauto | eauto | auto].
  - pr2_invs. pr2_sat IH.
    assert (Hr : pared Σ v v) by (apply pr_pared_refl; auto).
    assert (Hr1 : pared Σ v1 v1) by (apply pr_pared_refl; auto).
    assert (Hr2 : pared Σ v2 v2) by (apply pr_pared_refl; auto).
    eexists (EIte true (EBoxedLit b) (if b then open v _ else open v1 _) (if b then open v2 _ else open v _)); split.
    + pr2_cgrif; apply pr2_ite; (eapply pr2_open; [assumption | intros; eauto | eauto]).
    + eapply ROCase with (L1 := ∅) (L2 := ∅); eauto.
Qed.

Lemma pr2_sym_ex Σ (b : expr) c : (exists d, pared Σ c d /\ pared Σ b d) -> exists d, pared Σ b d /\ pared Σ c d.
Proof. intros (d & ? & ?); eauto. Qed.

Ltac pr2_comp1 L := solve [eapply L; eauto].

Ltac pr2_comps :=
  first [ pr2_comp1 pr2_comp_app | pr2_comp1 pr2_comp_fun | pr2_comp1 pr2_comp_oadt
        | pr2_comp1 pr2_comp_let | pr2_comp1 pr2_comp_proj | pr2_comp1 pr2_comp_unfold
        | pr2_comp1 pr2_comp_if | pr2_comp1 pr2_comp_mux | pr2_comp1 pr2_comp_sec
        | pr2_comp1 pr2_comp_oinj | pr2_comp1 pr2_comp_oif | pr2_comp1 pr2_comp_tape_unit
        | pr2_comp1 pr2_comp_tape_lit | pr2_comp1 pr2_comp_tape_inj | pr2_comp1 pr2_comp_tape_pair
        | pr2_comp1 pr2_comp_tape_oif | pr2_comp1 pr2_comp_oif_app | pr2_comp1 pr2_comp_oif_sec
        | pr2_comp1 pr2_comp_oif_proj | pr2_comp1 pr2_comp_oif_unfold | pr2_comp1 pr2_comp_oif_if
        | pr2_comp1 pr2_comp_oif_case | pr2_comp1 pr2_comp_case | pr2_comp1 pr2_comp_ocase ].

Ltac pr2_comp1s L := solve [eapply pr2_sym_ex; eapply L; eauto].

Ltac pr2_comps_sym :=
  first [ pr2_comp1s pr2_comp_app | pr2_comp1s pr2_comp_fun | pr2_comp1s pr2_comp_oadt
        | pr2_comp1s pr2_comp_let | pr2_comp1s pr2_comp_proj | pr2_comp1s pr2_comp_unfold
        | pr2_comp1s pr2_comp_if | pr2_comp1s pr2_comp_mux | pr2_comp1s pr2_comp_sec
        | pr2_comp1s pr2_comp_oinj | pr2_comp1s pr2_comp_oif | pr2_comp1s pr2_comp_tape_unit
        | pr2_comp1s pr2_comp_tape_lit | pr2_comp1s pr2_comp_tape_inj | pr2_comp1s pr2_comp_tape_pair
        | pr2_comp1s pr2_comp_tape_oif | pr2_comp1s pr2_comp_oif_app | pr2_comp1s pr2_comp_oif_sec
        | pr2_comp1s pr2_comp_oif_proj | pr2_comp1s pr2_comp_oif_unfold | pr2_comp1s pr2_comp_oif_if
        | pr2_comp1s pr2_comp_oif_case | pr2_comp1s pr2_comp_case | pr2_comp1s pr2_comp_ocase ].

Ltac pr2_cgrcgr IH :=
  pr2_sat IH;
  first
  [ solve [eexists (EApp _ _); split; eapply RCgrApp; eauto]
  | solve [eexists (EPi _ _ _); split; (eapply RCgrPi with (L := ∅); [eauto | intros; eauto])]
  | solve [eexists (EAbs _ _ _); split; (eapply RCgrAbs with (L := ∅); [eauto | intros; eauto])]
  | solve [eexists (ELet _ _); split; (eapply RCgrLet with (L := ∅); [eauto | intros; eauto])]
  | solve [eexists (ESec _); split; eapply RCgrSec; eauto]
  | solve [eexists (EIte _ _ _ _); split; eapply RCgrIf; eauto]
  | solve [eexists (EProd _ _); split; eapply RCgrProd; eauto]
  | solve [eexists (EPair _ _); split; eapply RCgrPair; eauto]
  | solve [eexists (EProj _ _); split; eapply RCgrProj; eauto]
  | solve [eexists (ESum _ _ _); split; eapply RCgrSum; eauto]
  | solve [eexists (EInj _ _ _ _); split; eapply RCgrInj; eauto]
  | solve [eexists (ECase _ _ _ _); split; (eapply RCgrCase with (L1 := ∅) (L2 := ∅); [eauto | intros; eauto | intros; eauto])]
  | solve [eexists (EFold _ _); split; eapply RCgrFold; eauto]
  | solve [eexists (EUnfold _ _); split; eapply RCgrUnfold; eauto]
  | solve [eexists (EMux _ _ _); split; eapply RCgrMux; eauto]
  | solve [eexists (ETape _); split; eapply RCgrTape; eauto] ].

Lemma pr2_dia_step Σ n (Hwf : gctx_wf Σ) (IH : pr2_dia Σ n) : pr2_dia Σ (S n).
Proof.
  intros a Hsz b c H1 H2.
  destruct a; inversion H1; subst;
  first [ solve [eapply pr2_triv_l; eauto] | pr2_comps
        | (inversion H2; subst;
           first [ solve [eapply pr2_triv_r; eauto] | pr2_comps_sym | pr2_cgrcgr IH ]) ].
Qed.

Lemma pr2_dia_all Σ (Hwf : gctx_wf Σ) n : pr2_dia Σ n.
Proof.
  induction n.
  - intros a Hsz. lia.
  - apply pr2_dia_step; auto.
Qed.

Lemma pr2_diamond Σ (Hwf : gctx_wf Σ) a (b : expr) c :
  pared Σ a b -> pared Σ a c -> exists d, pared Σ b d /\ pared Σ c d.
Proof. intros. eapply (pr2_dia_all Σ Hwf (S (pr2_size a))); eauto. Qed.

Lemma pr2_strip Σ (Hwf : gctx_wf Σ) a (b : expr) c :
  pared Σ a b -> rtc (pared Σ) a c -> exists d, rtc (pared Σ) b d /\ rtc (pared Σ) c d.
Proof.
  intros Hab Hac. revert b Hab. induction Hac as [a | a a1 c Ha1 Hr IHr]; intros b Hab.
  - exists b; split; [apply rtc_refl | apply rtc_once; auto].
  - destruct (pr2_diamond _ Hwf _ _ _ Hab Ha1) as (e & Hbe & Ha1e).
    destruct (IHr e Ha1e) as (d & Hed & Hcd).
    exists d; split; auto. eapply rtc_l; eauto.
Qed.

Lemma pr_confluence (Σ : gctx) a (b : expr) c :
  gctx_wf Σ ->
  rtc (pared Σ) a b -> rtc (pared Σ) a c ->
  exists d, rtc (pared Σ) b d /\ rtc (pared Σ) c d.
Proof.
  intros Hwf Hab. revert c. induction Hab as [a | a a1 b Ha1 Hr IHr]; intros c Hac.
  - exists c; split; [auto | apply rtc_refl].
  - destruct (pr2_strip _ Hwf _ _ _ Ha1 Hac) as (d1 & H1 & H2).
    destruct (IHr d1 H1) as (d & Hbd & Hd1d).
    exists d; split; auto. eapply rtc_trans; eauto.
Qed.

Lemma pr_conv_trans (Σ : gctx) a (b : expr) c :
  gctx_wf Σ -> conv Σ a b -> conv Σ b c -> conv Σ a c.
Proof.
  intros Hwf (x & Hax & Hbx) (y & Hby & Hcy).
  destruct (pr_confluence _ _ _ _ Hwf Hbx Hby) as (d & Hxd & Hyd).
  exists d; split; eapply rtc_trans; eauto.
Qed.

(* ======== Typing1 ======== *)
(** Basic metatheory of [ty]/[oty] and the erasure [ty_init]; prefix [t1_]. *)


Scheme t1_ty_ind := Induction for ty Sort Prop
  with t1_oty_ind := Induction for oty Sort Prop.
Combined Scheme t1_ty_mutind from t1_ty_ind, t1_oty_ind.

Lemma t1_otval_lc ω : otval ω -> lc ω.
Proof. induction 1; constructor; auto. Qed.

Lemma t1_otval_fv ω : otval ω -> fv ω = ∅.
Proof. induction 1; simpl; try set_solver. all: rewrite ?IHotval1, ?IHotval2; set_solver. Qed.

Lemma t1_ovalty_inv v ω : ovalty v ω -> oval v /\ otval ω.
Proof.
  induction 1.
  - split; constructor.
  - split; constructor.
  - destruct IHovalty1, IHovalty2. split; constructor; auto.
  - destruct IHovalty as [H1 H2].
    assert (Ho : otval ω1 /\ otval ω2) by (destruct b; simpl in *; tauto).
    destruct Ho. split; repeat constructor; auto.
Qed.

Lemma t1_lc_pi_inv l τ1 τ2 s : lc (EPi l τ1 τ2) -> lc s -> lc τ1 /\ lc (open s τ2).
Proof.
  inversion 1; subst; intros. split; auto. eapply lc_open_cof; eauto.
Qed.

Lemma t1_lc_prod_inv τ1 τ2 : lc (EProd τ1 τ2) -> lc τ1 /\ lc τ2.
Proof. inversion 1; auto. Qed.

Lemma t1_lc_ite b (τ1 τ2 : expr) : lc τ1 -> lc τ2 -> lc (if b then τ1 else τ2).
Proof. destruct b; auto. Qed.

Lemma t1_ty_lc_aux : forall Σ,
  (forall Γ e l τ, ty Σ Γ e l τ -> lc e /\ lc τ) /\
  (forall Γ τ, oty Σ Γ τ -> lc τ).
Proof.
  intros Σ.
  apply (t1_ty_mutind Σ (fun Γ e l τ _ => lc e /\ lc τ) (fun Γ τ _ => lc τ)); cbv beta.
  - intros Γ x l τ _ Hl. split; [constructor|exact Hl].
  - intros; split; constructor.
  - intros; split; constructor.
  - intros Γ x l τ e _ Hl. split; [constructor|exact Hl].
  - intros Γ l1 l2 e τ1 τ2 L _ IH Hl. split.
    + eapply LCAbs with (L := L); [|exact Hl]. intros x Hx. exact (proj1 (IH x Hx)).
    + eapply LCPi with (L := L); [|exact Hl]. intros x Hx. exact (proj2 (IH x Hx)).
  - intros Γ l1 l2 l e1 e2 τ1 τ2 L _ [He1 Hτ1] _ IH Hl. split.
    + eapply LCLet with (L := L); [|exact He1]. intros x Hx. exact (proj1 (IH x Hx)).
    + eapply lc_open_cof; [|exact He1]. intros x Hx. exact (proj2 (IH x Hx)).
  - intros Γ l1 l2 e1 e2 τ1 τ2 _ [He1 Hp] _ [He2 Hτ2]. split; [constructor; auto|].
    exact (proj2 (t1_lc_pi_inv l2 τ2 τ1 e2 Hp He2)).
  - intros Γ l1 l2 l e1 e2 τ1 τ2 _ [He1 Hτ1] _ [He2 Hτ2] Hl. split; constructor; auto.
  - intros Γ l b e τ1 τ2 _ [He Hp]. split; [constructor; auto|].
    apply t1_lc_prod_inv in Hp. destruct b; apply Hp.
  - intros Γ l b e τ1 τ2 _ [He Hτ] Hl. split; [constructor; auto|auto].
  - intros Γ l1 l2 l e0 e1 e2 τ _ [H0 _] _ [H1 _] _ [H2 _] Hl Heq. split; [constructor; auto|auto].
  - intros Γ l0 l1 l2 l e0 e1 e2 τ _ [H0 _] _ [H1 Hτ] _ [H2 _] Heq. split; [constructor; auto|auto].
  - intros Γ l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 _ [H0 Hs] _ IH1 _ IH2 Hl Heq. split; [|auto].
    eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
    + intros x Hx. exact (proj1 (IH1 x Hx)).
    + intros x Hx. exact (proj1 (IH2 x Hx)).
  - intros Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 _ [H0 Hs] _ IH1 _ IH2 Hτ Heq. split; [|auto].
    eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
    + intros x Hx. exact (proj1 (IH1 x Hx)).
    + intros x Hx. exact (proj1 (IH2 x Hx)).
  - intros Γ l X e τ Hs _ [He Hτ]. split; constructor; auto.
  - intros Γ l X e τ Hs Hl _ [He _]. split; [constructor; auto|auto].
  - intros Γ l e _ [He _]. split; constructor; auto.
  - intros Γ e0 e1 e2 τ _ [H0 _] _ [H1 Hτ] _ [H2 _] Hl Hob. split; [constructor; auto|auto].
  - intros Γ b e τ1 τ2 _ [He _] _ Ho. split; [constructor; auto|auto].
  - intros Γ l1 l2 e0 e1 e2 τ _ [H0 _] _ [H1 _] _ [H2 _] Hl. split; [constructor; auto|auto].
  - intros Γ l1 l2 e0 e1 e2 τ1 τ2 τ L1 L2 _ [H0 Hs] _ IH1 _ IH2 Hl. split; [|auto].
    eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
    + intros x Hx. exact (proj1 (IH1 x Hx)).
    + intros x Hx. exact (proj1 (IH2 x Hx)).
  - intros Γ l e τ _ [He _] Hl Hob. split; [constructor; auto|auto].
  - intros; split; constructor.
  - intros Γ b v ω Hov. apply t1_ovalty_inv in Hov. destruct Hov as [Hv Hω].
    inversion Hv; subst. split; [constructor; auto|apply t1_otval_lc; auto].
  - intros Γ l l' e τ τ' _ [He _] Hc Hl Hle. auto.
  - intros; constructor.
  - intros; constructor.
  - intros Γ a b _ Ha _ Hb. constructor; auto.
  - intros Γ a b _ Ha _ Hb. constructor; auto.
  - intros Γ X τ body e Hs _ [He _]. constructor; [constructor|auto].
  - intros Γ e0 a b _ [H0 _] _ Ha _ Hb. constructor; auto.
  - intros Γ e0 a b τ1 τ2 L1 L2 _ [H0 _] _ IH1 _ IH2.
    eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
    + intros x Hx. exact (IH1 x Hx).
    + intros x Hx. exact (IH2 x Hx).
  - intros Γ e τ b L _ [He _] _ IH.
    eapply LCLet with (L := L); [|exact He]. intros x Hx. exact (IH x Hx).
Qed.

Lemma t1_ty_lc Σ Γ e l τ : ty Σ Γ e l τ -> lc e /\ lc τ.
Proof. apply t1_ty_lc_aux. Qed.

Lemma t1_oty_lc Σ Γ τ : oty Σ Γ τ -> lc τ.
Proof. apply t1_ty_lc_aux. Qed.

Lemma t1_ty_weaken_aux : forall Σ,
  (forall Γ e l τ, ty Σ Γ e l τ -> forall Γ', Γ ⊆ Γ' -> ty Σ Γ' e l τ) /\
  (forall Γ τ, oty Σ Γ τ -> forall Γ', Γ ⊆ Γ' -> oty Σ Γ' τ).
Proof.
  intros Σ.
  apply (t1_ty_mutind Σ (fun Γ e l τ _ => forall Γ', Γ ⊆ Γ' -> ty Σ Γ' e l τ)
    (fun Γ τ _ => forall Γ', Γ ⊆ Γ' -> oty Σ Γ' τ)); cbv beta; intros;
    econstructor; eauto using insert_mono, lookup_weaken.
  all: intros x Hx; multimatch goal with H : _ |- _ => solve [eapply (H x Hx); apply insert_mono; assumption] end.
Qed.

Lemma t1_ty_weaken Σ Γ Γ' e l τ : Γ ⊆ Γ' -> ty Σ Γ e l τ -> ty Σ Γ' e l τ.
Proof. intros H1 H2. eapply t1_ty_weaken_aux; eauto. Qed.

Lemma t1_oty_weaken Σ Γ Γ' τ : Γ ⊆ Γ' -> oty Σ Γ τ -> oty Σ Γ' τ.
Proof. intros H1 H2. eapply t1_ty_weaken_aux; eauto. Qed.

(** ------------------------------------------------------------------ *)
(** Substitution *)

Definition t1_sctx (x : atom) (s : expr) (Γ : tctx) : tctx :=
  (fun p : lexpr => (p.1, subst x s p.2)) <$> Γ.

Lemma t1_sctx_insert x s Γ y l τ :
  t1_sctx x s (<[y:=(l, τ)]> Γ) = <[y:=(l, subst x s τ)]> (t1_sctx x s Γ).
Proof. unfold t1_sctx. rewrite fmap_insert. reflexivity. Qed.

Lemma t1_sctx_empty x s : t1_sctx x s ∅ = ∅.
Proof. unfold t1_sctx. apply fmap_empty. Qed.

Lemma t1_sctx_none x s Γ y : Γ !! y = None -> t1_sctx x s Γ !! y = None.
Proof. intros H. unfold t1_sctx. rewrite lookup_fmap, H. reflexivity. Qed.

Lemma t1_sctx_sub x s Γ y p : Γ !! y = None -> t1_sctx x s Γ ⊆ t1_sctx x s (<[y:=p]> Γ).
Proof.
  intros H. destruct p as [l τ]. rewrite t1_sctx_insert.
  apply insert_subseteq. apply t1_sctx_none; auto.
Qed.

Lemma t1_if_ne x y (s : expr) : x <> y -> (if decide (x = y) then s else EFVar y) = EFVar y.
Proof. intros H. destruct (decide (x = y)); congruence. Qed.

Lemma t1_ob_subst Σ τ x s : ob Σ τ = true -> ob Σ (subst x s τ) = true.
Proof.
  induction τ; simpl; try discriminate; auto.
  all: rewrite ?andb_true_iff; intros; repeat match goal with H : _ /\ _ |- _ => destruct H end; try tauto.
  - destruct τ1; simpl in *; try discriminate; auto.
Qed.

Lemma t1_wf_fun Σ X l τ e : gctx_wf Σ -> Σ !! X = Some (DFun (l, τ) e) -> lc τ /\ fv τ = ∅.
Proof. intros H H1. specialize (H _ _ H1). simpl in H. tauto. Qed.

Lemma t1_wf_adt Σ X τ : gctx_wf Σ -> Σ !! X = Some (DADT τ) -> lc τ /\ fv τ = ∅.
Proof. intros H H1. specialize (H _ _ H1). simpl in H. tauto. Qed.

Lemma t1_wf_oadt Σ X τ e : gctx_wf Σ -> Σ !! X = Some (DOADT τ e) -> lc τ /\ fv τ = ∅.
Proof. intros H H1. specialize (H _ _ H1). simpl in H. tauto. Qed.

Lemma t1_ih_cof (R : tctx -> Prop) Σ x l' τ' s Γ0 Γ y (p : lexpr) :
  Γ0 = <[x:=(l',τ')]> Γ -> Γ !! x = None -> ty Σ (t1_sctx x s Γ) s l' τ' ->
  y <> x -> Γ !! y = None ->
  (forall Γ'', <[y:=p]> Γ0 = <[x:=(l',τ')]> Γ'' -> Γ'' !! x = None ->
     ty Σ (t1_sctx x s Γ'') s l' τ' -> R Γ'') ->
  R (<[y:=p]> Γ).
Proof.
  intros E Hn Hs Hyx Hyn H. apply H.
  - subst Γ0. apply insert_insert_ne. congruence.
  - rewrite lookup_insert_ne; auto.
  - eapply t1_ty_weaken; [apply t1_sctx_sub; auto|exact Hs].
Qed.

Ltac t1_ih IH Γ E Hn Hs := specialize (IH Γ E Hn Hs);
  repeat rewrite subst_open in IH by auto; cbn [subst] in IH.

Ltac t1_cof Σ x l' τ' s Γ E Hn Hs IH p :=
  intros y Hy;
  assert (Hyx : y <> x) by set_solver;
  assert (Hxy : x <> y) by set_solver;
  assert (Hyn : Γ !! y = None) by (apply not_elem_of_dom; set_solver);
  let H := fresh "H" in
  pose proof (t1_ih_cof _ Σ x l' τ' s _ Γ y p E Hn Hs Hyx Hyn (IH y ltac:(set_solver))) as H;
  cbn beta in H; simpl in H; rewrite t1_sctx_insert in H;
  repeat rewrite subst_open_var in H by auto;
  repeat rewrite subst_open in H by auto;
  cbn [subst] in H; rewrite ?t1_if_ne in H by auto;
  exact H.

Lemma t1_subst_ite x s b (τ1 τ2 : expr) :
  subst x s (if b then τ1 else τ2) = if b then subst x s τ1 else subst x s τ2.
Proof. destruct b; reflexivity. Qed.

Ltac t1_lcs Hs := pose proof (proj1 (t1_ty_lc _ _ _ _ _ Hs)) as Hlcs.

Lemma t1_subst_aux Σ x l' τ' s : gctx_wf Σ -> x ∉ fv τ' ->
  (forall Γ0 e l T, ty Σ Γ0 e l T -> forall Γ, Γ0 = <[x:=(l',τ')]> Γ -> Γ !! x = None ->
     ty Σ (t1_sctx x s Γ) s l' τ' ->
     ty Σ (t1_sctx x s Γ) (subst x s e) l (subst x s T)) /\
  (forall Γ0 T, oty Σ Γ0 T -> forall Γ, Γ0 = <[x:=(l',τ')]> Γ -> Γ !! x = None ->
     ty Σ (t1_sctx x s Γ) s l' τ' ->
     oty Σ (t1_sctx x s Γ) (subst x s T)).
Proof.
  intros Hwf Hxτ.
  apply (t1_ty_mutind Σ
    (fun Γ0 e l T _ => forall Γ, Γ0 = <[x:=(l',τ')]> Γ -> Γ !! x = None ->
       ty Σ (t1_sctx x s Γ) s l' τ' -> ty Σ (t1_sctx x s Γ) (subst x s e) l (subst x s T))
    (fun Γ0 T _ => forall Γ, Γ0 = <[x:=(l',τ')]> Γ -> Γ !! x = None ->
       ty Σ (t1_sctx x s Γ) s l' τ' -> oty Σ (t1_sctx x s Γ) (subst x s T))); cbv beta.
  - (* fvar *)
    intros Γ0 y l τ Hl Hlc Γ E Hn Hs. subst Γ0.
    cbn [subst]. destruct (decide (x = y)).
    + subst y. rewrite lookup_insert_eq in Hl. inversion Hl; subst.
      rewrite (subst_fresh τ) by auto. exact Hs.
    + rewrite lookup_insert_ne in Hl by auto.
      pose proof (t1_ty_lc _ _ _ _ _ Hs) as [Hlcs _].
      apply ty_fvar; [|apply lc_subst; auto].
      unfold t1_sctx. rewrite lookup_fmap. assert ((Γ !! y : option lexpr) = Some (l,τ)) as Hl2 by exact Hl. rewrite Hl2. reflexivity.
  - intros; cbn [subst]; constructor.
  - intros; cbn [subst]; constructor.
  - (* fun *)
    intros Γ0 X l τ e Hs0 Hl Γ E Hn Hs. cbn [subst].
    destruct (t1_wf_fun _ _ _ _ _ Hwf Hs0) as [_ Hfv].
    rewrite (subst_fresh τ) by (rewrite Hfv; set_solver).
    eapply ty_fun; eauto.
  - (* abs *)
    intros Γ0 l1 l2 e τ1 τ2 L _ IH Hl Γ E Hn Hs.
    pose proof (t1_ty_lc _ _ _ _ _ Hs) as [Hlcs _].
    cbn [subst]. apply ty_abs with (L := L ∪ {[x]} ∪ dom Γ).
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH (l2, τ2).
    + apply lc_subst; auto.
  - (* let *)
    intros Γ0 l1 l2 l e1 e2 τ1 τ2 L _ IH1 _ IH2 Hl Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH1 Γ E Hn Hs. cbn [subst]. rewrite subst_open by auto.
    eapply ty_let with (L := L ∪ {[x]} ∪ dom Γ); [exact IH1| |exact Hl].
    t1_cof Σ x l' τ' s Γ E Hn Hs IH2 (l1, τ1).
  - (* app *)
    intros Γ0 l1 l2 e1 e2 τ1 τ2 _ IH1 _ IH2 Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH1 Γ E Hn Hs. t1_ih IH2 Γ E Hn Hs. cbn [subst]. rewrite subst_open by auto.
    eapply ty_app; eauto.
  - (* pair *)
    intros Γ0 l1 l2 l e1 e2 τ1 τ2 _ IH1 _ IH2 Hl Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH1 Γ E Hn Hs. t1_ih IH2 Γ E Hn Hs. cbn [subst].
    eapply ty_pair; eauto.
  - (* proj *)
    intros Γ0 l b e τ1 τ2 _ IH Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst]. rewrite t1_subst_ite.
    eapply ty_proj; eauto.
  - (* inj *)
    intros Γ0 l b e τ1 τ2 _ IH Hl Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst]. rewrite t1_subst_ite in IH.
    apply ty_inj; [exact IH|]. exact (lc_subst _ x s Hl Hlcs).
  - (* if *)
    intros Γ0 l1 l2 l e0 e1 e2 τ _ IH0 _ IH1 _ IH2 Hl Heq Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. t1_ih IH1 Γ E Hn Hs. t1_ih IH2 Γ E Hn Hs.
    cbn [subst]. rewrite subst_open by auto.
    eapply ty_if; [exact IH0|exact IH1|exact IH2| |exact Heq].
    rewrite <- subst_open by auto. apply lc_subst; auto.
  - (* if nodep *)
    intros Γ0 l0 l1 l2 l e0 e1 e2 τ _ IH0 _ IH1 _ IH2 Heq Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. t1_ih IH1 Γ E Hn Hs. t1_ih IH2 Γ E Hn Hs. cbn [subst].
    eapply ty_if_nodep; eauto.
  - (* case *)
    intros Γ0 l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 _ IH0 _ IH1 _ IH2 Hl Heq Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. cbn [subst]. rewrite subst_open by auto.
    eapply ty_case with (L1 := L1 ∪ {[x]} ∪ dom Γ) (L2 := L2 ∪ {[x]} ∪ dom Γ);
      [exact IH0| | | |exact Heq].
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH1 (false, τ1).
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH2 (false, τ2).
    + rewrite <- subst_open by auto. apply lc_subst; auto.
  - (* case nodep *)
    intros Γ0 l0 l1 l2 l e0 e1 e2 τ1 τ2 τ L1 L2 _ IH0 _ IH1 _ IH2 Hl Heq Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. cbn [subst].
    eapply ty_case_nodep with (L1 := L1 ∪ {[x]} ∪ dom Γ) (L2 := L2 ∪ {[x]} ∪ dom Γ);
      [exact IH0| | | |exact Heq].
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH1 (l0, τ1).
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH2 (l0, τ2).
    + apply lc_subst; auto.
  - (* fold *)
    intros Γ0 l X e τ Hs0 _ IH Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst].
    destruct (t1_wf_adt _ _ _ Hwf Hs0) as [_ Hfv].
    rewrite (subst_fresh τ) in IH by (rewrite Hfv; set_solver).
    eapply ty_fold; eauto.
  - (* unfold *)
    intros Γ0 l X e τ Hs0 Hl _ IH Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst].
    destruct (t1_wf_adt _ _ _ Hwf Hs0) as [_ Hfv].
    rewrite (subst_fresh τ) by (rewrite Hfv; set_solver).
    eapply ty_unfold; eauto.
  - (* sec *)
    intros Γ0 l e _ IH Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst]. eapply ty_sec; eauto.
  - (* mux *)
    intros Γ0 e0 e1 e2 τ _ IH0 _ IH1 _ IH2 Hl Hob Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. t1_ih IH1 Γ E Hn Hs. t1_ih IH2 Γ E Hn Hs. cbn [subst].
    eapply ty_mux; [exact IH0|exact IH1|exact IH2|apply lc_subst; auto|apply t1_ob_subst; auto].
  - (* oinj *)
    intros Γ0 b e τ1 τ2 _ IH _ IHo Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. t1_ih IHo Γ E Hn Hs. cbn [subst]. rewrite t1_subst_ite in IH.
    eapply ty_oinj; eauto.
  - (* oif *)
    intros Γ0 l1 l2 e0 e1 e2 τ _ IH0 _ IH1 _ IH2 Hl Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. t1_ih IH1 Γ E Hn Hs. t1_ih IH2 Γ E Hn Hs. cbn [subst].
    eapply ty_oif; [exact IH0|exact IH1|exact IH2|apply lc_subst; auto].
  - (* ocase *)
    intros Γ0 l1 l2 e0 e1 e2 τ1 τ2 τ L1 L2 _ IH0 _ IH1 _ IH2 Hl Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. cbn [subst].
    eapply ty_ocase with (L1 := L1 ∪ {[x]} ∪ dom Γ) (L2 := L2 ∪ {[x]} ∪ dom Γ);
      [exact IH0| | |].
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH1 (false, τ1).
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH2 (false, τ2).
    + apply lc_subst; auto.
  - (* tape *)
    intros Γ0 l e τ _ IH Hl Hob Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst].
    eapply ty_tape; [exact IH|apply lc_subst; auto|apply t1_ob_subst; auto].
  - intros; cbn [subst]; constructor.
  - (* boxed inj *)
    intros Γ0 b v ω Hov Γ E Hn Hs. cbn [subst].
    destruct (t1_ovalty_inv _ _ Hov) as [_ Hω]. apply t1_otval_fv in Hω.
    rewrite (subst_fresh ω) by (rewrite Hω; set_solver).
    constructor; auto.
  - (* conv *)
    intros Γ0 l lp e τ τp Ht IH Hc Hl Hle Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs.
    pose proof (t1_ty_lc _ _ _ _ _ Ht) as [_ Hτp].
    eapply ty_conv; [exact IH| |apply lc_subst; auto|exact Hle].
    apply pr_conv_subst; auto.
  - (* oty unit *) intros; cbn [subst]; constructor.
  - intros; cbn [subst]; constructor.
  - intros Γ0 a b _ Ha _ Hb Γ E Hn Hs. t1_lcs Hs.
    t1_ih Ha Γ E Hn Hs. t1_ih Hb Γ E Hn Hs. cbn [subst]. constructor; auto.
  - intros Γ0 a b _ Ha _ Hb Γ E Hn Hs. t1_lcs Hs.
    t1_ih Ha Γ E Hn Hs. t1_ih Hb Γ E Hn Hs. cbn [subst]. constructor; auto.
  - intros Γ0 X τ body e Hs0 _ IH Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst].
    destruct (t1_wf_oadt _ _ _ _ Hwf Hs0) as [_ Hfv].
    rewrite (subst_fresh τ) in IH by (rewrite Hfv; set_solver).
    eapply oty_oadt; eauto.
  - intros Γ0 e0 a b _ IH0 _ Ha _ Hb Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. t1_ih Ha Γ E Hn Hs. t1_ih Hb Γ E Hn Hs. cbn [subst].
    constructor; auto.
  - intros Γ0 e0 a b τ1 τ2 L1 L2 _ IH0 _ IH1 _ IH2 Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH0 Γ E Hn Hs. cbn [subst].
    eapply oty_case with (L1 := L1 ∪ {[x]} ∪ dom Γ) (L2 := L2 ∪ {[x]} ∪ dom Γ); [exact IH0| |].
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH1 (false, τ1).
    + t1_cof Σ x l' τ' s Γ E Hn Hs IH2 (false, τ2).
  - intros Γ0 e τ b L _ IH _ IH2 Γ E Hn Hs. t1_lcs Hs.
    t1_ih IH Γ E Hn Hs. cbn [subst].
    eapply oty_let with (L := L ∪ {[x]} ∪ dom Γ); [exact IH|].
    t1_cof Σ x l' τ' s Γ E Hn Hs IH2 (false, τ).
Qed.

Lemma t1_ty_subst Σ x l' τ' s e l T :
  gctx_wf Σ ->
  ty Σ (<[x:=(l', τ')]> ∅) e l T ->
  x ∉ fv τ' ->
  ty Σ ∅ s l' τ' ->
  ty Σ ∅ (subst x s e) l (subst x s T).
Proof.
  intros Hwf Ht Hx Hs.
  pose proof (proj1 (t1_subst_aux Σ x l' τ' s Hwf Hx) _ _ _ _ Ht ∅ eq_refl) as H.
  rewrite t1_sctx_empty in H. apply H; [apply lookup_empty|exact Hs].
Qed.

Lemma t1_oty_subst Σ x l' τ' s τ :
  gctx_wf Σ ->
  oty Σ (<[x:=(l', τ')]> ∅) τ ->
  x ∉ fv τ' ->
  ty Σ ∅ s l' τ' ->
  oty Σ ∅ (subst x s τ).
Proof.
  intros Hwf Ht Hx Hs.
  pose proof (proj2 (t1_subst_aux Σ x l' τ' s Hwf Hx) _ _ Ht ∅ eq_refl) as H.
  rewrite t1_sctx_empty in H. apply H; [apply lookup_empty|exact Hs].
Qed.

Lemma t1_ty_open Σ L l' τ' s e l T :
  gctx_wf Σ ->
  (forall x, x ∉ L -> ty Σ (<[x:=(l', τ')]> ∅) (open (EFVar x) e) l (open (EFVar x) T)) ->
  ty Σ ∅ s l' τ' ->
  ty Σ ∅ (open s e) l (open s T).
Proof.
  intros Hwf H Hs.
  set (x := fresh (L ∪ fv e ∪ fv T ∪ fv τ')).
  assert (Hx : x ∉ L ∪ fv e ∪ fv T ∪ fv τ') by apply is_fresh.
  rewrite (subst_intro e x s) by set_solver.
  rewrite (subst_intro T x s) by set_solver.
  eapply t1_ty_subst; [exact Hwf|apply H; set_solver|set_solver|exact Hs].
Qed.

Lemma t1_oty_open Σ L l' τ' s τ :
  gctx_wf Σ ->
  (forall x, x ∉ L -> oty Σ (<[x:=(l', τ')]> ∅) (open (EFVar x) τ)) ->
  ty Σ ∅ s l' τ' ->
  oty Σ ∅ (open s τ).
Proof.
  intros Hwf H Hs.
  set (x := fresh (L ∪ fv τ ∪ fv τ')).
  assert (Hx : x ∉ L ∪ fv τ ∪ fv τ') by apply is_fresh.
  rewrite (subst_intro τ x s) by set_solver.
  eapply t1_oty_subst; [exact Hwf|apply H; set_solver|set_solver|exact Hs].
Qed.

(** ------------------------------------------------------------------ *)
(** Regularity of the original typing/kinding *)

Scheme t1_typing_ind := Induction for typing Sort Prop
  with t1_kinding_ind := Induction for kinding Sort Prop.
Combined Scheme t1_typing_mutind from t1_typing_ind, t1_kinding_ind.

Lemma t1_fv_open_ e k s : fv e ⊆ fv (open_ k s e).
Proof.
  revert k. induction e; intros j; simpl; try set_solver;
  repeat (match goal with
          | IH : forall k, fv ?e ⊆ _ |- _ => pose proof (IH j) as ?; pose proof (IH (S j)) as ?; clear IH
          end); try set_solver.
Qed.

Lemma t1_fv_cof L e (Γ : tctx) (p : lexpr) :
  (forall x, x ∉ L -> fv (open (EFVar x) e) ⊆ dom (<[x:=p]> Γ)) -> fv e ⊆ dom Γ.
Proof.
  intros H.
  set (y := fresh (L ∪ dom Γ ∪ fv e)).
  assert (Hy : y ∉ L ∪ dom Γ ∪ fv e) by apply is_fresh.
  pose proof (H y ltac:(set_solver)) as H1.
  pose proof (t1_fv_open_ e 0 (EFVar y)) as H2.
  rewrite dom_insert_L in H1. unfold open in H1. set_solver.
Qed.

Lemma t1_reg_aux Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> lc e /\ fv e ⊆ dom Γ) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> lc τ /\ fv τ ⊆ dom Γ).
Proof.
  apply (t1_typing_mutind Σ (fun Γ e l τ _ => lc e /\ fv e ⊆ dom Γ)
    (fun Γ τ κ _ => lc τ /\ fv τ ⊆ dom Γ)); cbv beta.
  - intros Γ x l τ κ H _ _. split; [constructor|].
    intros z Hz. simpl in Hz. apply elem_of_singleton in Hz. subst. eapply elem_of_dom_2; eauto.
  - intros; split; [constructor|set_solver].
  - intros; split; [constructor|set_solver].
  - intros; split; [constructor|set_solver].
  - intros Γ l1 l2 e τ1 τ2 κ L _ IH _ [Hl Hf]. split.
    + eapply LCAbs with (L := L); [|exact Hl]. intros x Hx. exact (proj1 (IH x Hx)).
    + simpl. assert (fv e ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH x Hx))).
      set_solver.
  - intros Γ l1 l2 l e1 e2 τ1 τ2 L _ [Hl1 Hf1] _ IH Heq. split.
    + eapply LCLet with (L := L); [|exact Hl1]. intros x Hx. exact (proj1 (IH x Hx)).
    + simpl. assert (fv e2 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH x Hx))).
      set_solver.
  - intros Γ l1 l2 e1 e2 τ1 τ2 _ [H1 F1] _ [H2 F2]. split; [constructor; auto|simpl; set_solver].
  - intros Γ l1 l2 l e1 e2 τ1 τ2 _ [H1 F1] _ [H2 F2] _. split; [constructor; auto|simpl; set_solver].
  - intros Γ l b e τ1 τ2 _ [H1 F1]. split; [constructor; auto|simpl; set_solver].
  - intros Γ l b e τ1 τ2 κ _ [H1 F1] _ [H2 F2]. split; [constructor; auto|simpl in *; set_solver].
  - intros Γ l1 l2 l e0 e1 e2 τ κ _ [H0 F0] _ [H1 F1] _ [H2 F2] _ _ _.
    split; [constructor; auto|simpl; set_solver].
  - intros Γ l0 l1 l2 l e0 e1 e2 τ _ [H0 F0] _ [H1 F1] _ [H2 F2] _.
    split; [constructor; auto|simpl; set_solver].
  - intros Γ l1 l2 l e0 e1 e2 τ1 τ2 τ κ L1 L2 _ [H0 F0] _ IH1 _ IH2 _ _ _. split.
    + eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
      * intros x Hx. exact (proj1 (IH1 x Hx)).
      * intros x Hx. exact (proj1 (IH2 x Hx)).
    + simpl.
      assert (fv e1 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH1 x Hx))).
      assert (fv e2 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH2 x Hx))).
      set_solver.
  - intros Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ κ L1 L2 _ [H0 F0] _ IH1 _ IH2 _ _ _. split.
    + eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
      * intros x Hx. exact (proj1 (IH1 x Hx)).
      * intros x Hx. exact (proj1 (IH2 x Hx)).
    + simpl.
      assert (fv e1 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH1 x Hx))).
      assert (fv e2 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH2 x Hx))).
      set_solver.
  - intros Γ l X e τ _ _ [H1 F1]. split; [constructor; auto|simpl; set_solver].
  - intros Γ l X e τ _ _ [H1 F1]. split; [constructor; auto|simpl; set_solver].
  - intros Γ l e _ [H1 F1]. split; [constructor; auto|simpl; set_solver].
  - intros Γ e0 e1 e2 τ _ [H0 F0] _ [H1 F1] _ [H2 F2] _ _.
    split; [constructor; auto|simpl; set_solver].
  - intros Γ b e τ1 τ2 _ [H1 F1] _ [H2 F2]. split; [constructor; auto|simpl in *; set_solver].
  - intros Γ l1 l2 e0 e1 e2 τ κ _ [H0 F0] _ [H1 F1] _ [H2 F2] _ _.
    split; [constructor; auto|simpl; set_solver].
  - intros Γ l1 l2 e0 e1 e2 τ1 τ2 τ κ L1 L2 _ [H0 F0] _ IH1 _ IH2 _ _. split.
    + eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
      * intros x Hx. exact (proj1 (IH1 x Hx)).
      * intros x Hx. exact (proj1 (IH2 x Hx)).
    + simpl.
      assert (fv e1 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH1 x Hx))).
      assert (fv e2 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH2 x Hx))).
      set_solver.
  - intros Γ l e τ _ [H1 F1] _ _. split; [constructor; auto|simpl; set_solver].
  - intros; split; [constructor|set_solver].
  - intros Γ b v ω Hov. split; [|simpl; set_solver].
    destruct (t1_ovalty_inv _ _ Hov) as [Hv _]. inversion Hv; subst. constructor; auto.
  - intros Γ l l' e τ τ' κ _ [H1 F1] _ _ _ _. auto.
  - intros; split; [constructor|set_solver].
  - intros; split; [constructor|set_solver].
  - intros; split; [constructor|set_solver].
  - intros Γ l τ1 τ2 κ1 κ2 L _ IH _ [H1 F1]. split.
    + eapply LCPi with (L := L); [|exact H1]. intros x Hx. exact (proj1 (IH x Hx)).
    + simpl. assert (fv τ2 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH x Hx))).
      set_solver.
  - intros Γ τ1 τ2 κ _ [H1 F1] _ [H2 F2]. split; [constructor; auto|simpl; set_solver].
  - intros Γ τ1 τ2 κ _ [H1 F1] _ [H2 F2]. split; [constructor; auto|simpl; set_solver].
  - intros Γ τ1 τ2 _ [H1 F1] _ [H2 F2]. split; [constructor; auto|simpl; set_solver].
  - intros Γ e' e τ X _ _ [H1 F1]. split; [constructor; [constructor|auto]|simpl; set_solver].
  - intros Γ e0 τ1 τ2 _ [H0 F0] _ [H1 F1] _ [H2 F2]. split; [constructor; auto|simpl; set_solver].
  - intros Γ e0 τ1 τ2 τ1' τ2' L1 L2 _ [H0 F0] _ IH1 _ IH2. split.
    + eapply LCCase with (L1 := L1) (L2 := L2); [| |exact H0].
      * intros x Hx. exact (proj1 (IH1 x Hx)).
      * intros x Hx. exact (proj1 (IH2 x Hx)).
    + simpl.
      assert (fv τ1 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH1 x Hx))).
      assert (fv τ2 ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH2 x Hx))).
      set_solver.
  - intros Γ e τ τ' L _ [H0 F0] _ IH. split.
    + eapply LCLet with (L := L); [|exact H0]. intros x Hx. exact (proj1 (IH x Hx)).
    + simpl. assert (fv τ ⊆ dom Γ) by (eapply t1_fv_cof; intros x Hx; exact (proj2 (IH x Hx))).
      set_solver.
  - intros Γ τ κ κ' _ [H1 F1] _. auto.
Qed.

Lemma t1_typing_reg Σ Γ e l τ : typing Σ Γ e l τ -> lc e /\ fv e ⊆ dom Γ.
Proof. apply t1_reg_aux. Qed.

Lemma t1_kinding_reg Σ Γ τ κ : kinding Σ Γ τ κ -> lc τ /\ fv τ ⊆ dom Γ.
Proof. apply t1_reg_aux. Qed.

(** ------------------------------------------------------------------ *)
(** [ob] and kinds *)

Lemma t1_ob_open Σ e : forall j y, ob Σ (open_ j (EFVar y) e) = ob Σ e.
Proof.
  induction e; intros j y; simpl; try reflexivity;
    try (rewrite ?IHe1, ?IHe2, ?IHe3, ?IHe; reflexivity).
  - destruct (decide (j = k)); reflexivity.
  - destruct e1; simpl; try reflexivity.
    destruct (decide (j = k)); reflexivity.
Qed.

Definition t1_AO (κ : kind) : Prop := κ = KAny \/ κ = KObliv.

Lemma t1_AO_O : t1_AO KObliv.
Proof. right. reflexivity. Qed.

Lemma t1_kind_le_AO κ κ' : κ' ⊑ κ -> t1_AO κ -> t1_AO κ'.
Proof.
  unfold t1_AO, sqsubseteq, kind_le, join, kind_join.
  intros H [-> | ->]; destruct κ'; simpl in H; try discriminate H; auto.
Qed.

Lemma t1_obliv_ob_aux Σ :
  (forall Γ e l τ, typing Σ Γ e l τ -> True) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> t1_AO κ -> ob Σ τ = true).
Proof.
  apply (t1_typing_mutind Σ (fun Γ e l τ _ => True)
    (fun Γ τ κ _ => t1_AO κ -> ob Σ τ = true)); cbv beta.
  all: try (intros; exact I).
  - intros Γ X τ H HAO. destruct HAO as [H1|H1]; discriminate.
  - intros Γ HAO. reflexivity.
  - intros Γ l HAO. destruct l; simpl in *; [reflexivity|destruct HAO as [H|H]; discriminate].
  - intros Γ l τ1 τ2 κ1 κ2 L _ _ _ _ HAO. destruct HAO as [H|H]; discriminate.
  - intros Γ τ1 τ2 κ _ IH1 _ IH2 HAO. simpl. rewrite (IH1 HAO), (IH2 HAO). reflexivity.
  - intros Γ τ1 τ2 κ _ IH1 _ IH2 HAO. destruct κ; destruct HAO as [H|H]; simpl in H; discriminate.
  - intros Γ τ1 τ2 _ IH1 _ IH2 HAO. simpl.
    rewrite (IH1 (or_intror eq_refl)), (IH2 (or_intror eq_refl)). reflexivity.
  - intros Γ e' e τ X H _ _ HAO. simpl. rewrite H. reflexivity.
  - intros Γ e0 τ1 τ2 _ _ _ IH1 _ IH2 HAO. simpl.
    rewrite (IH1 (or_intror eq_refl)), (IH2 (or_intror eq_refl)). reflexivity.
  - intros Γ e0 τ1 τ2 τ1' τ2' L1 L2 _ _ _ IH1 _ IH2 HAO. simpl.
    pose proof (IH1 (fresh L1) (is_fresh L1) (or_intror eq_refl)) as H1.
    pose proof (IH2 (fresh L2) (is_fresh L2) (or_intror eq_refl)) as H2.
    unfold open in H1, H2. rewrite t1_ob_open in H1, H2. rewrite H1, H2. reflexivity.
  - intros Γ e τ τ' L _ _ _ IH HAO. simpl.
    pose proof (IH (fresh L) (is_fresh L) (or_intror eq_refl)) as H1.
    unfold open in H1. rewrite t1_ob_open in H1. exact H1.
  - intros Γ τ κ κ' _ IH Hle HAO. apply IH. eapply t1_kind_le_AO; eauto.
Qed.

Lemma t1_kinding_ob Σ Γ τ κ : kinding Σ Γ τ κ -> t1_AO κ -> ob Σ τ = true.
Proof. apply t1_obliv_ob_aux. Qed.

Lemma t1_fv_empty (e : expr) : fv e ⊆ dom (∅ : tctx) -> fv e = ∅.
Proof. intros H. rewrite dom_empty_L in H. set_solver. Qed.

Lemma t1_gctx_wf Σ : gctx_typing Σ -> gctx_wf Σ.
Proof.
  intros H X d Hd. specialize (H X d Hd). simpl in H.
  destruct d as [τ | [l τ] e | τ e]; inversion H as [Σ0 τ0 H1 | Σ0 τ0 e0 L H1 H2 | Σ0 l0 τ0 e0 κ H1 H2]; subst; simpl.
  - destruct (t1_kinding_reg _ _ _ _ H1) as [? ?]. split; auto. apply t1_fv_empty; auto.
  - destruct (t1_kinding_reg _ _ _ _ H1) as [? ?].
    destruct (t1_typing_reg _ _ _ _ _ H2) as [? ?].
    repeat split; auto; apply t1_fv_empty; auto.
  - destruct (t1_kinding_reg _ _ _ _ H1) as [? ?].
    repeat split; auto.
    + exists L. intros x Hx. exact (proj1 (t1_kinding_reg _ _ _ _ (H2 x Hx))).
    + pose proof (H2 (fresh L) (is_fresh L)) as Hq3.
      pose proof (t1_kinding_ob _ _ _ _ Hq3 (or_intror eq_refl)) as Hq4.
      unfold open in Hq4. rewrite t1_ob_open in Hq4. exact Hq4.
    + apply t1_fv_empty; auto.
    + apply t1_fv_empty. eapply t1_fv_cof. intros x Hx.
      exact (proj2 (t1_kinding_reg _ _ _ _ (H2 x Hx))).
Qed.

(** ------------------------------------------------------------------ *)
(** Translation of the original typing into [ty]/[oty] *)

Lemma t1_trans_aux Σ : gctx_wf Σ ->
  (forall Γ e l τ, typing Σ Γ e l τ -> ty Σ Γ e l τ) /\
  (forall Γ τ κ, kinding Σ Γ τ κ -> t1_AO κ -> oty Σ Γ τ).
Proof.
  intros Hwf.
  apply (t1_typing_mutind Σ (fun Γ e l τ _ => ty Σ Γ e l τ)
    (fun Γ τ κ _ => t1_AO κ -> oty Σ Γ τ)); cbv beta.
  - intros Γ x l τ κ H k _. apply ty_fvar; auto. exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros. constructor.
  - intros. constructor.
  - intros Γ x l τ e H. apply ty_fun with (e := e); auto. exact (proj1 (t1_wf_fun _ _ _ _ _ Hwf H)).
  - intros Γ l1 l2 e τ1 τ2 κ L _ IH k _. eapply ty_abs; [exact IH|].
    exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ l1 l2 l e1 e2 τ1 τ2 L _ IH1 _ IH2 Heq. eapply ty_let; eauto.
  - intros Γ l1 l2 e1 e2 τ1 τ2 _ IH1 _ IH2. eapply ty_app; eauto.
  - intros Γ l1 l2 l e1 e2 τ1 τ2 _ IH1 _ IH2 Heq. eapply ty_pair; eauto.
  - intros Γ l b e τ1 τ2 _ IH. eapply ty_proj; eauto.
  - intros Γ l b e τ1 τ2 κ _ IH k _. apply ty_inj; auto.
    exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ l1 l2 l e0 e1 e2 τ κ _ IH0 _ IH1 _ IH2 k _ Heq. eapply ty_if; eauto.
    exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ l0 l1 l2 l e0 e1 e2 τ _ IH0 _ IH1 _ IH2 Heq. eapply ty_if_nodep; eauto.
  - intros Γ l1 l2 l e0 e1 e2 τ1 τ2 τ κ L1 L2 _ IH0 _ IH1 _ IH2 k _ Heq.
    eapply ty_case; [exact IH0|exact IH1|exact IH2| |exact Heq].
    exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ κ L1 L2 _ IH0 _ IH1 _ IH2 k _ Heq.
    eapply ty_case_nodep; [exact IH0|exact IH1|exact IH2| |exact Heq].
    exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ l X e τ H _ IH. eapply ty_fold; eauto.
  - intros Γ l X e τ H _ IH. eapply ty_unfold; eauto. exact (proj1 (t1_wf_adt _ _ _ Hwf H)).
  - intros Γ l e _ IH. apply ty_sec; auto.
  - intros Γ e0 e1 e2 τ _ IH0 _ IH1 _ IH2 k _. eapply ty_mux; eauto.
    + exact (proj1 (t1_kinding_reg _ _ _ _ k)).
    + eapply t1_kinding_ob; [exact k|]. exact t1_AO_O.
  - intros Γ b e τ1 τ2 _ IH k IHk. apply ty_oinj; auto. apply IHk. exact t1_AO_O.
  - intros Γ l1 l2 e0 e1 e2 τ κ _ IH0 _ IH1 _ IH2 k _. eapply ty_oif; eauto.
    exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ l1 l2 e0 e1 e2 τ1 τ2 τ κ L1 L2 _ IH0 _ IH1 _ IH2 k _.
    eapply ty_ocase; [exact IH0|exact IH1|exact IH2|].
    exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ l e τ _ IH k _. eapply ty_tape; eauto.
    + exact (proj1 (t1_kinding_reg _ _ _ _ k)).
    + eapply t1_kinding_ob; [exact k|]. exact t1_AO_O.
  - intros. constructor.
  - intros. constructor. auto.
  - intros Γ l l' e τ τ' κ _ IH Hc k _ Hle. eapply ty_conv; eauto.
    + apply pr_conv_equiv; auto.
    + exact (proj1 (t1_kinding_reg _ _ _ _ k)).
  - intros Γ X τ H HAO. destruct HAO as [H1|H1]; discriminate.
  - intros Γ HAO. constructor.
  - intros Γ l HAO. destruct l; simpl in *; [constructor|destruct HAO as [H|H]; discriminate].
  - intros Γ l τ1 τ2 κ1 κ2 L _ _ _ _ HAO. destruct HAO as [H|H]; discriminate.
  - intros Γ τ1 τ2 κ _ IH1 _ IH2 HAO. constructor; auto.
  - intros Γ τ1 τ2 κ _ IH1 _ IH2 HAO. destruct κ; destruct HAO as [H|H]; simpl in H; discriminate.
  - intros Γ τ1 τ2 _ IH1 _ IH2 HAO. constructor; [apply IH1|apply IH2]; exact t1_AO_O.
  - intros Γ e' e τ X H _ IH HAO. eapply oty_oadt; eauto.
  - intros Γ e0 τ1 τ2 _ IH0 _ IH1 _ IH2 HAO. apply oty_if; [exact IH0|apply IH1|apply IH2]; exact t1_AO_O.
  - intros Γ e0 τ1 τ2 τ1' τ2' L1 L2 _ IH0 _ IH1 _ IH2 HAO.
    eapply oty_case with (L1 := L1) (L2 := L2); [exact IH0|intros x Hx; exact (IH1 x Hx t1_AO_O)|intros x Hx; exact (IH2 x Hx t1_AO_O)].
  - intros Γ e τ τ' L _ IH0 _ IH1 HAO.
    eapply oty_let with (L := L); [exact IH0|intros x Hx; exact (IH1 x Hx t1_AO_O)].
  - intros Γ τ κ κ' _ IH Hle HAO. apply IH. eapply t1_kind_le_AO; eauto.
Qed.

Definition ok (Σ : gctx) (e : expr) : Prop :=
  (exists l T, ty Σ ∅ e l T) \/ oty Σ ∅ e.

Lemma t1_gctx_ty Σ : gctx_typing Σ -> gctx_ty Σ.
Proof.
  intros Hg. pose proof (t1_gctx_wf _ Hg) as Hwf.
  pose proof (t1_trans_aux _ Hwf) as [Ht Hk].
  intros X d Hd. pose proof (Hg X d Hd) as H. simpl in H. simpl.
  destruct d as [τ | [l τ] e | τ e]; inversion H as [Σ0 τ0 H1 | Σ0 τ0 e0 L H1 H2 | Σ0 l0 τ0 e0 κ H1 H2]; subst.
  - exact (proj1 (t1_kinding_reg _ _ _ _ H1)).
  - split; [exact (proj1 (t1_kinding_reg _ _ _ _ H1))|]. apply Ht. auto.
  - split; [exact (proj1 (t1_kinding_reg _ _ _ _ H1))|].
    exists L. intros x Hx. apply (Hk _ _ _ (H2 x Hx) t1_AO_O).
Qed.

(** (T1) Erasure: well-typed programs satisfy the invariant. *)
Lemma ty_init Σ e τ :
  Σ; e ▷ τ -> gctx_wf Σ /\ gctx_ty Σ /\ ok Σ e.
Proof.
  intros [Hg Ht]. pose proof (t1_gctx_wf _ Hg) as Hwf.
  split; [exact Hwf|]. split; [apply t1_gctx_ty; auto|].
  left. exists false, τ. apply (proj1 (t1_trans_aux _ Hwf)). exact Ht.
Qed.
(* ======== Typing2a ======== *)


(** ---- the label order on bool ([implb]) ---- *)
Lemma inv_le_refl (l : bool) : l ⊑ l.
Proof. destruct l; reflexivity. Qed.
Lemma inv_le_trans (l1 l2 l3 : bool) : l1 ⊑ l2 -> l2 ⊑ l3 -> l1 ⊑ l3.
Proof. destruct l1, l2, l3; cbv; intuition congruence. Qed.
Lemma inv_false_le (l : bool) : false ⊑ l.
Proof. destruct l; reflexivity. Qed.
Lemma inv_le_true (l : bool) : l ⊑ true.
Proof. destruct l; reflexivity. Qed.
Lemma inv_true_le (l : bool) : true ⊑ l -> l = true.
Proof. destruct l; cbv; intuition congruence. Qed.
Lemma inv_le_false (l : bool) : l ⊑ false -> l = false.
Proof. destruct l; cbv; intuition congruence. Qed.
Lemma inv_le_join_l (l1 l2 : bool) : l1 ⊑ l1 ⊔ l2.
Proof. destruct l1, l2; reflexivity. Qed.
Lemma inv_le_join_r (l1 l2 : bool) : l2 ⊑ l1 ⊔ l2.
Proof. destruct l1, l2; reflexivity. Qed.
Lemma inv_join_le (l1 l2 l : bool) : l1 ⊔ l2 ⊑ l -> l1 ⊑ l /\ l2 ⊑ l.
Proof. destruct l1, l2, l; cbv; intuition congruence. Qed.

Lemma inv_conv_up Σ Γ e l l' T T' :
  ty Σ Γ e l' T' -> conv Σ T' T -> lc T -> l' ⊑ l -> ty Σ Γ e l T.
Proof. intros. eapply ty_conv; eauto. Qed.

Ltac t2a_base :=
  subst;
  repeat (match goal with |- exists _, _ => eexists end); repeat split;
  first [ eassumption | apply inv_le_refl | apply inv_le_join_l | reflexivity
        | (apply pr_conv_refl; eassumption) ].

Ltac t2a_fin Hwf Hc Hle :=
  repeat (match goal with |- exists _, _ => eexists end); repeat split;
  first [ eassumption
        | (eapply pr_conv_trans; [exact Hwf | | exact Hc]; eassumption)
        | (eapply inv_le_trans; [ | exact Hle]; eassumption)
        | (match goal with Hl' : ?l' = true |- _ = true => subst l'; apply inv_true_le; exact Hle end)
        ].

Ltac t2a_conv_case Hwf :=
  match goal with
  | H : ty _ _ _ _ _, Hc : conv _ _ _, Hle : _ ⊑ _ |- _ =>
      pose proof (t1_ty_lc _ _ _ _ _ H) as [_ t2a_Hl];
      match goal with
      | IH : _ -> _ -> _ |- _ =>
          first [ specialize (IH t2a_Hl ltac:(assumption)) | specialize (IH ltac:(assumption) t2a_Hl) ]
      end;
      repeat match goal with
             | H : exists _, _ |- _ => destruct H
             | H : _ /\ _ |- _ => destruct H
             | H : _ \/ _ |- _ => destruct H
             end;
      first [ (left; t2a_fin Hwf Hc Hle) | (right; t2a_fin Hwf Hc Hle) | t2a_fin Hwf Hc Hle ]
  end.

Ltac t2a_inv_start E :=
  intros Hwf H; pose proof (t1_ty_lc _ _ _ _ _ H) as [_ Hlc];
  remember E as t2a_e eqn:E0;
  induction H; try discriminate E0.

(** ---- terms ---- *)
Lemma inv_fvar Σ Γ x l T :
  gctx_wf Σ -> ty Σ Γ (EFVar x) l T ->
  exists l' T', Γ !! x = Some (l', T') /\ lc T' /\ conv Σ T' T /\ lc T /\ l' ⊑ l.
Proof.
  t2a_inv_start (EFVar x).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_gvar Σ Γ x l T :
  gctx_wf Σ -> ty Σ Γ (EGVar x) l T ->
  exists l' T' e, Σ !! x = Some (DFun (l', T') e) /\ lc T' /\ conv Σ T' T /\ lc T /\ l' ⊑ l.
Proof.
  t2a_inv_start (EGVar x).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_unit Σ Γ l T :
  gctx_wf Σ -> ty Σ Γ EUnitV l T -> conv Σ EUnitT T /\ lc T.
Proof.
  t2a_inv_start EUnitV.
  - t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_lit Σ Γ b l T :
  gctx_wf Σ -> ty Σ Γ (ELit b) l T -> conv Σ (EBool false) T /\ lc T.
Proof.
  t2a_inv_start (ELit b).
  - t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_abs Σ Γ l2 τ2 e l T :
  gctx_wf Σ -> ty Σ Γ (EAbs l2 τ2 e) l T ->
  exists l1 τ1 L,
    (forall x, x ∉ L -> ty Σ (<[x:=(l2, τ2)]>Γ) (open (EFVar x) e) l1 (open (EFVar x) τ1)) /\
    lc τ2 /\ conv Σ (EPi l2 τ2 τ1) T /\ lc T /\ l1 ⊑ l.
Proof.
  t2a_inv_start (EAbs l2 τ2 e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_let Σ Γ e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (ELet e1 e2) l T ->
  exists l1 l2 τ1 τ2 L,
    ty Σ Γ e1 l1 τ1 /\
    (forall x, x ∉ L -> ty Σ (<[x:=(l1, τ1)]>Γ) (open (EFVar x) e2) l2 (open (EFVar x) τ2)) /\
    conv Σ (open e1 τ2) T /\ lc T /\ (l1 ⊔ l2) ⊑ l.
Proof.
  t2a_inv_start (ELet e1 e2).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_app Σ Γ e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (EApp e1 e2) l T ->
  exists l1 l2 τ1 τ2,
    ty Σ Γ e1 l1 (EPi l2 τ2 τ1) /\ ty Σ Γ e2 l2 τ2 /\
    conv Σ (open e2 τ1) T /\ lc T /\ l1 ⊑ l.
Proof.
  t2a_inv_start (EApp e1 e2).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_pair Σ Γ e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (EPair e1 e2) l T ->
  exists l1 l2 τ1 τ2,
    ty Σ Γ e1 l1 τ1 /\ ty Σ Γ e2 l2 τ2 /\
    conv Σ (EProd τ1 τ2) T /\ lc T /\ (l1 ⊔ l2) ⊑ l.
Proof.
  t2a_inv_start (EPair e1 e2).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_proj Σ Γ b e l T :
  gctx_wf Σ -> ty Σ Γ (EProj b e) l T ->
  exists l' τ1 τ2,
    ty Σ Γ e l' (EProd τ1 τ2) /\
    conv Σ (if b then τ1 else τ2) T /\ lc T /\ l' ⊑ l.
Proof.
  t2a_inv_start (EProj b e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_inj Σ Γ b τ e l T :
  gctx_wf Σ -> ty Σ Γ (EInj false b τ e) l T ->
  exists l' τ1 τ2,
    τ = ESum false τ1 τ2 /\
    ty Σ Γ e l' (if b then τ1 else τ2) /\ lc τ /\
    conv Σ τ T /\ lc T /\ l' ⊑ l.
Proof.
  t2a_inv_start (EInj false b τ e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_if Σ Γ e0 e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (EIte false e0 e1 e2) l T ->
  (exists l1 l2 τ,
    ty Σ Γ e0 false (EBool false) /\
    ty Σ Γ e1 l1 (open (ELit true) τ) /\
    ty Σ Γ e2 l2 (open (ELit false) τ) /\
    lc (open e0 τ) /\
    conv Σ (open e0 τ) T /\ lc T /\ (l1 ⊔ l2) ⊑ l) \/
  (exists l0 l1 l2 τ,
    ty Σ Γ e0 l0 (EBool false) /\ ty Σ Γ e1 l1 τ /\ ty Σ Γ e2 l2 τ /\
    conv Σ τ T /\ lc T /\ (l0 ⊔ l1 ⊔ l2) ⊑ l).
Proof.
  t2a_inv_start (EIte false e0 e1 e2).
  - inversion E0; subst. left. t2a_base.
  - inversion E0; subst. right. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_case Σ Γ e0 e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (ECase false e0 e1 e2) l T ->
  (exists l1 l2 τ1 τ2 τ L1 L2,
    ty Σ Γ e0 false (ESum false τ1 τ2) /\
    (forall x, x ∉ L1 -> ty Σ (<[x:=(false, τ1)]>Γ) (open (EFVar x) e1) l1
        (open (EInj false true (ESum false τ1 τ2) (EFVar x)) τ)) /\
    (forall x, x ∉ L2 -> ty Σ (<[x:=(false, τ2)]>Γ) (open (EFVar x) e2) l2
        (open (EInj false false (ESum false τ1 τ2) (EFVar x)) τ)) /\
    lc (open e0 τ) /\
    conv Σ (open e0 τ) T /\ lc T /\ (l1 ⊔ l2) ⊑ l) \/
  (exists l0 l1 l2 τ1 τ2 τ L1 L2,
    ty Σ Γ e0 l0 (ESum false τ1 τ2) /\
    (forall x, x ∉ L1 -> ty Σ (<[x:=(l0, τ1)]>Γ) (open (EFVar x) e1) l1 τ) /\
    (forall x, x ∉ L2 -> ty Σ (<[x:=(l0, τ2)]>Γ) (open (EFVar x) e2) l2 τ) /\
    lc τ /\
    conv Σ τ T /\ lc T /\ (l0 ⊔ l1 ⊔ l2) ⊑ l).
Proof.
  t2a_inv_start (ECase false e0 e1 e2).
  - inversion E0; subst. left. t2a_base.
  - inversion E0; subst. right. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_fold Σ Γ X e l T :
  gctx_wf Σ -> ty Σ Γ (EFold X e) l T ->
  exists l' τ,
    Σ !! X = Some (DADT τ) /\ ty Σ Γ e l' τ /\
    conv Σ (EGVar X) T /\ lc T /\ l' ⊑ l.
Proof.
  t2a_inv_start (EFold X e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_unfold Σ Γ X e l T :
  gctx_wf Σ -> ty Σ Γ (EUnfold X e) l T ->
  exists l' τ,
    Σ !! X = Some (DADT τ) /\ lc τ /\ ty Σ Γ e l' (EGVar X) /\
    conv Σ τ T /\ lc T /\ l' ⊑ l.
Proof.
  t2a_inv_start (EUnfold X e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_sec Σ Γ e l T :
  gctx_wf Σ -> ty Σ Γ (ESec e) l T ->
  exists l',
    ty Σ Γ e l' (EBool false) /\ conv Σ (EBool true) T /\ lc T /\ l' ⊑ l.
Proof.
  t2a_inv_start (ESec e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_mux Σ Γ e0 e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (EMux e0 e1 e2) l T ->
  exists τ,
    ty Σ Γ e0 false (EBool true) /\ ty Σ Γ e1 false τ /\ ty Σ Γ e2 false τ /\
    lc τ /\ ob Σ τ = true /\ conv Σ τ T /\ lc T.
Proof.
  t2a_inv_start (EMux e0 e1 e2).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_oinj Σ Γ b τ e l T :
  gctx_wf Σ -> ty Σ Γ (EInj true b τ e) l T ->
  exists τ1 τ2,
    τ = ESum true τ1 τ2 /\
    ty Σ Γ e false (if b then τ1 else τ2) /\ oty Σ Γ τ /\
    conv Σ τ T /\ lc T.
Proof.
  t2a_inv_start (EInj true b τ e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_oif Σ Γ e0 e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (EIte true e0 e1 e2) l T ->
  exists l1 l2 τ,
    ty Σ Γ e0 false (EBool true) /\ ty Σ Γ e1 l1 τ /\ ty Σ Γ e2 l2 τ /\ lc τ /\
    conv Σ τ T /\ lc T /\ l = true.
Proof.
  t2a_inv_start (EIte true e0 e1 e2).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_ocase Σ Γ e0 e1 e2 l T :
  gctx_wf Σ -> ty Σ Γ (ECase true e0 e1 e2) l T ->
  exists l1 l2 τ1 τ2 τ L1 L2,
    ty Σ Γ e0 false (ESum true τ1 τ2) /\
    (forall x, x ∉ L1 -> ty Σ (<[x:=(false, τ1)]>Γ) (open (EFVar x) e1) l1 τ) /\
    (forall x, x ∉ L2 -> ty Σ (<[x:=(false, τ2)]>Γ) (open (EFVar x) e2) l2 τ) /\
    lc τ /\ conv Σ τ T /\ lc T /\ l = true.
Proof.
  t2a_inv_start (ECase true e0 e1 e2).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_tape Σ Γ e l T :
  gctx_wf Σ -> ty Σ Γ (ETape e) l T ->
  exists l' τ,
    ty Σ Γ e l' τ /\ lc τ /\ ob Σ τ = true /\ conv Σ τ T /\ lc T.
Proof.
  t2a_inv_start (ETape e).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_boxed_lit Σ Γ b l T :
  gctx_wf Σ -> ty Σ Γ (EBoxedLit b) l T -> conv Σ (EBool true) T /\ lc T.
Proof.
  t2a_inv_start (EBoxedLit b).
  - t2a_base.
  - t2a_conv_case Hwf.
Qed.

Lemma inv_boxed_inj Σ Γ b τ v l T :
  gctx_wf Σ -> ty Σ Γ (EBoxedInj b τ v) l T ->
  ovalty (EBoxedInj b τ v) τ /\ conv Σ τ T /\ lc T.
Proof.
  t2a_inv_start (EBoxedInj b τ v).
  - inversion E0; subst. t2a_base.
  - t2a_conv_case Hwf.
Qed.

(** ---- type formers and bound variables are not typed by [ty] ---- *)
Ltac t2a_not E :=
  intros H; remember E as t2a_e eqn:E0; induction H; try discriminate E0;
  match goal with IH : _ -> False |- _ => apply IH; assumption end.

Lemma inv_not_bvar Σ Γ k l T : ty Σ Γ (EBVar k) l T -> False.
Proof. t2a_not (EBVar k). Qed.
Lemma inv_not_unitt Σ Γ l T : ty Σ Γ EUnitT l T -> False.
Proof. t2a_not EUnitT. Qed.
Lemma inv_not_bool Σ Γ b l T : ty Σ Γ (EBool b) l T -> False.
Proof. t2a_not (EBool b). Qed.
Lemma inv_not_prod Σ Γ a a2 l T : ty Σ Γ (EProd a a2) l T -> False.
Proof. t2a_not (EProd a a2). Qed.
Lemma inv_not_sum Σ Γ b0 a a2 l T : ty Σ Γ (ESum b0 a a2) l T -> False.
Proof. t2a_not (ESum b0 a a2). Qed.
Lemma inv_not_pi Σ Γ b0 a a2 l T : ty Σ Γ (EPi b0 a a2) l T -> False.
Proof. t2a_not (EPi b0 a a2). Qed.

(** ---- [oty] inversion ---- *)
Lemma inv_oty_unit Σ Γ : oty Σ Γ EUnitT.
Proof. constructor. Qed.
Lemma inv_oty_prod Σ Γ a a2 : oty Σ Γ (EProd a a2) -> oty Σ Γ a /\ oty Σ Γ a2.
Proof. intros H. inversion H; subst. auto. Qed.
Lemma inv_oty_sum Σ Γ l a a2 : oty Σ Γ (ESum l a a2) -> l = true /\ oty Σ Γ a /\ oty Σ Γ a2.
Proof. intros H. inversion H; subst. auto. Qed.
Lemma inv_oty_oadt Σ Γ e1 e2 : oty Σ Γ (EApp e1 e2) ->
  exists X τ body, e1 = EGVar X /\ Σ !! X = Some (DOADT τ body) /\ ty Σ Γ e2 false τ.
Proof. intros H. inversion H; subst. do 3 eexists; eauto. Qed.
Lemma inv_oty_if Σ Γ l e0 a a2 : oty Σ Γ (EIte l e0 a a2) ->
  l = false /\ ty Σ Γ e0 false (EBool false) /\ oty Σ Γ a /\ oty Σ Γ a2.
Proof. intros H. inversion H; subst. auto. Qed.
Lemma inv_oty_case Σ Γ l e0 a a2 : oty Σ Γ (ECase l e0 a a2) ->
  l = false /\ exists τ1 τ2 L1 L2,
    ty Σ Γ e0 false (ESum false τ1 τ2) /\
    (forall x, x ∉ L1 -> oty Σ (<[x:=(false, τ1)]>Γ) (open (EFVar x) a)) /\
    (forall x, x ∉ L2 -> oty Σ (<[x:=(false, τ2)]>Γ) (open (EFVar x) a2)).
Proof. intros H. inversion H; subst. split; [reflexivity|]. do 4 eexists; eauto. Qed.
Lemma inv_oty_let Σ Γ e a2 : oty Σ Γ (ELet e a2) ->
  exists τ L, ty Σ Γ e false τ /\
    (forall x, x ∉ L -> oty Σ (<[x:=(false, τ)]>Γ) (open (EFVar x) a2)).
Proof. intros H. inversion H; subst. do 2 eexists; eauto. Qed.
Lemma inv_oty_not_term_shape Σ Γ e : oty Σ Γ e ->
  match e with
  | EUnitT | EBool _ | EProd _ _ | ESum _ _ _ | EApp _ _ | EIte _ _ _ _ | ECase _ _ _ _ | ELet _ _ => True
  | _ => False
  end.
Proof. intros H. inversion H; subst; exact I. Qed.

(** ================== Part 3: ok_ectx ================== *)

Lemma t2a_gvar_step Σ X e' :
  step Σ (EGVar X) e' -> exists T e, Σ !! X = Some (DFun T e).
Proof.
  intros H. remember (EGVar X) as t eqn:E. destruct H; try discriminate E;
    try (destruct H; cbn in E; discriminate E).
  inversion E; subst; eauto.
Qed.

Ltac t2a_noshape H := apply inv_oty_not_term_shape in H; cbn in H; contradiction.

Lemma ok_ectx Σ (ℇ : expr -> expr) e :
  gctx_wf Σ -> gctx_ty Σ -> ectx ℇ -> (exists e', Σ ⊨ e -->! e') ->
  ok Σ (ℇ e) -> ok Σ e.
Proof.
  intros Hwf Hgty Hc Hst Hok. unfold ok in Hok.
  inversion Hc; subst; cbv beta in Hok;
    destruct Hok as [(l & T & Hy) | Hy].
  - exfalso; eapply inv_not_prod; exact Hy.
  - apply inv_oty_prod in Hy. right; tauto.
  - exfalso; eapply inv_not_prod; exact Hy.
  - apply inv_oty_prod in Hy. right; tauto.
  - exfalso; eapply inv_not_sum; exact Hy.
  - apply inv_oty_sum in Hy. right; tauto.
  - exfalso; eapply inv_not_sum; exact Hy.
  - apply inv_oty_sum in Hy. right; tauto.
  - (* App1 *)
    apply inv_app in Hy; [|auto]. destruct Hy as (l1 & l2 & τ1 & τ2 & Hy & _).
    left; do 2 eexists; eassumption.
  - apply inv_oty_oadt in Hy. destruct Hy as (X & τ & body & -> & HX & _).
    destruct Hst as [e' Hst]. apply t2a_gvar_step in Hst. destruct Hst as (? & ? & ?).
    congruence.
  - (* App2 *)
    apply inv_app in Hy; [|auto]. destruct Hy as (l1 & l2 & τ1 & τ2 & Hz1 & Hz2 & _).
    left; do 2 eexists; eassumption.
  - apply inv_oty_oadt in Hy. destruct Hy as (X & τ & body & -> & HX & Hy).
    left; do 2 eexists; eassumption.
  - (* Let *)
    apply inv_let in Hy; [|auto]. destruct Hy as (l1 & l2 & τ1 & τ2 & L & Hy & _).
    left; do 2 eexists; eassumption.
  - apply inv_oty_let in Hy. destruct Hy as (τ & L & Hy & _).
    left; do 2 eexists; eassumption.
  - (* Sec *)
    apply inv_sec in Hy; [|auto]. destruct Hy as (l' & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* If *)
    apply inv_if in Hy; [|auto]. destruct Hy as [(l1 & l2 & τ & Hy & _) | (l0 & l1 & l2 & τ & Hy & _)];
      left; do 2 eexists; eassumption.
  - apply inv_oty_if in Hy. destruct Hy as (_ & Hy & _). left; do 2 eexists; eassumption.
  - (* OIf1 *)
    apply inv_oif in Hy; [|auto]. destruct Hy as (l1 & l2 & τ & Hy & _).
    left; do 2 eexists; eassumption.
  - apply inv_oty_if in Hy. destruct Hy as (Hl & _). discriminate.
  - (* OIf2 *)
    apply inv_oif in Hy; [|auto]. destruct Hy as (l1 & l2 & τ & Hz0 & Hy & _).
    left; do 2 eexists; eassumption.
  - apply inv_oty_if in Hy. destruct Hy as (Hl & _). discriminate.
  - (* OIf3 *)
    apply inv_oif in Hy; [|auto]. destruct Hy as (l1 & l2 & τ & Hz0 & Hz1 & Hy & _).
    left; do 2 eexists; eassumption.
  - apply inv_oty_if in Hy. destruct Hy as (Hl & _). discriminate.
  - (* Pair1 *)
    apply inv_pair in Hy; [|auto]. destruct Hy as (l1 & l2 & τ1 & τ2 & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Pair2 *)
    apply inv_pair in Hy; [|auto]. destruct Hy as (l1 & l2 & τ1 & τ2 & Hz1 & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Proj *)
    apply inv_proj in Hy; [|auto]. destruct Hy as (l' & τ1 & τ2 & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Inj *)
    apply inv_inj in Hy; [|auto]. destruct Hy as (l' & τ1 & τ2 & _ & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* OInj1 : hole is the annotation *)
    apply inv_oinj in Hy; [|auto]. destruct Hy as (τ1 & τ2 & -> & _ & Hy & _).
    right; exact Hy.
  - t2a_noshape Hy.
  - (* OInj2 *)
    apply inv_oinj in Hy; [|auto]. destruct Hy as (τ1 & τ2 & _ & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Case *)
    apply inv_case in Hy; [|auto].
    destruct Hy as [(l1 & l2 & τ1 & τ2 & τ & L1 & L2 & Hy & _) | (l0 & l1 & l2 & τ1 & τ2 & τ & L1 & L2 & Hy & _)];
      left; do 2 eexists; eassumption.
  - apply inv_oty_case in Hy. destruct Hy as (_ & τ1 & τ2 & L1 & L2 & Hy & _).
    left; do 2 eexists; eassumption.
  - (* OCase *)
    apply inv_ocase in Hy; [|auto]. destruct Hy as (l1 & l2 & τ1 & τ2 & τ & L1 & L2 & Hy & _).
    left; do 2 eexists; eassumption.
  - apply inv_oty_case in Hy. destruct Hy as (Hl & _). discriminate.
  - (* Fold *)
    apply inv_fold in Hy; [|auto]. destruct Hy as (l' & τ & _ & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Unfold *)
    apply inv_unfold in Hy; [|auto]. destruct Hy as (l' & τ & _ & _ & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Tape *)
    apply inv_tape in Hy; [|auto]. destruct Hy as (l' & τ & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Mux1 *)
    apply inv_mux in Hy; [|auto]. destruct Hy as (τ & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Mux2 *)
    apply inv_mux in Hy; [|auto]. destruct Hy as (τ & Hz0 & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
  - (* Mux3 *)
    apply inv_mux in Hy; [|auto]. destruct Hy as (τ & Hz0 & Hz1 & Hy & _).
    left; do 2 eexists; eassumption.
  - t2a_noshape Hy.
Qed.

(** ================== Part 4: canonical forms and ok_mux ================== *)
Lemma t2a_rtc_trans {A} {R : A -> A -> Prop} {x y z : A} : rtc R x y -> rtc R y z -> rtc R x z.
Proof. intros. eapply rtc_trans; eauto. Qed.

Lemma t2a_ovalty_otval v ω : ovalty v ω -> otval ω.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor; auto.
  - destruct b; cbn in *; constructor; auto.
Qed.

Lemma t2a_otval_lc ω : otval ω -> lc ω.
Proof. induction 1; constructor; auto. Qed.

Lemma t2a_rtc_prod_l Σ a a' q :
  gctx_wf Σ -> lc q -> rtc (pared Σ) a a' -> rtc (pared Σ) (EProd a q) (EProd a' q).
Proof.
  intros Hwf Hq. induction 1 as [|x y z Hxy Hr IH].
  - apply rtc_refl.
  - eapply rtc_l; [|exact IH]. apply RCgrProd; [exact Hxy|]. apply RRefl; exact Hq.
Qed.

Lemma t2a_rtc_prod_r Σ a q q' :
  gctx_wf Σ -> lc a -> rtc (pared Σ) q q' -> rtc (pared Σ) (EProd a q) (EProd a q').
Proof.
  intros Hwf Ha. induction 1 as [|x y z Hxy Hr IH].
  - apply rtc_refl.
  - eapply rtc_l; [|exact IH]. apply RCgrProd; [|exact Hxy]. apply RRefl; exact Ha.
Qed.

Lemma t2a_rtc_prod Σ a a' q q' :
  gctx_wf Σ -> lc a -> lc q -> rtc (pared Σ) a a' -> rtc (pared Σ) q q' ->
  rtc (pared Σ) (EProd a q) (EProd a' q').
Proof.
  intros Hwf Ha Hq H1 H2.
  eapply t2a_rtc_trans.
  - apply t2a_rtc_prod_l; eauto.
  - apply t2a_rtc_prod_r; eauto. eapply pr_rtc_pared_lc; eauto.
Qed.

Lemma t2a_canon Σ e l T :
  gctx_wf Σ -> ty Σ ∅ e l T -> l = false -> wval e ->
  forall c, rtc (pared Σ) T c -> ob Σ c = true ->
  exists ω, ovalty e ω /\ rtc (pared Σ) c ω.
Proof.
  intros Hwf H. remember (∅ : tctx) as G eqn:EG. revert EG.
  induction H; intros EG Hl Hw c Hred Hob; subst; try (inversion Hw; fail).
  - (* unit *)
    apply pr_rtc_unitt in Hred; [|auto]. subst. exists EUnitT. split; [constructor|apply rtc_refl].
  - (* lit *)
    apply pr_rtc_bool in Hred; [|auto]. subst. discriminate Hob.
  - (* abs *)
    apply pr_rtc_pi in Hred; [|auto]. destruct Hred as (a' & b' & -> & _). discriminate Hob.
  - (* pair *)
    inversion Hw; subst.
    assert (l1 = false /\ l2 = false) as [-> ->] by (destruct l1, l2; cbn in Hl; try discriminate; auto).
    destruct (t1_ty_lc _ _ _ _ _ (ty_pair _ _ _ _ _ _ _ _ _ H H0 eq_refl)) as [_ HlcT].
    apply pr_rtc_prod in Hred; [|auto]. destruct Hred as (a' & b' & -> & Ra & Rb).
    cbn in Hob. apply andb_true_iff in Hob as [Oa Ob].
    destruct (IHty1 eq_refl eq_refl H3 a' Ra Oa) as (ω1 & V1 & R1).
    destruct (IHty2 eq_refl eq_refl H4 b' Rb Ob) as (ω2 & V2 & R2).
    exists (EProd ω1 ω2). split; [constructor; auto|].
    destruct (t1_ty_lc _ _ _ _ _ H) as [_ lc1].
    destruct (t1_ty_lc _ _ _ _ _ H0) as [_ lc2].
    assert (Hlca' : lc a') by (eapply pr_rtc_pared_lc; eauto).
    assert (Hlcb' : lc b') by (eapply pr_rtc_pared_lc; eauto).
    apply t2a_rtc_prod; auto.
  - (* inj *)
    apply pr_rtc_sum in Hred; [|auto]. destruct Hred as (a' & b' & -> & _). discriminate Hob.
  - (* fold *)
    eapply pr_rtc_adt in Hred; [|exact Hwf|exact H]. subst. discriminate Hob.
  - (* oif *)
    discriminate Hl.
  - (* boxed_lit *)
    apply pr_rtc_bool in Hred; [|auto]. subst. exists (EBool true). split; [constructor|apply rtc_refl].
  - (* boxed_inj *)
    exists ω. split; [assumption|].
    apply t2a_ovalty_otval in H.
    apply pr_otval_rtc in Hred; [|auto|auto]. subst. apply rtc_refl.
  - (* conv *)
    assert (l' = false) by (subst; apply inv_le_false; assumption). subst l'.
    destruct H0 as (d & R1 & R2).
    destruct (pr_confluence _ _ _ _ Hwf R2 Hred) as (f & Rd & Rc).
    assert (ob Σ f = true) by (eapply pr_ob_rtc; eauto).
    destruct (IHty eq_refl eq_refl Hw f (t2a_rtc_trans R1 Rd) H0)
      as (ω & V & Rf).
    exists ω. split; [assumption|]. eapply t2a_rtc_trans; eauto.
Qed.

Lemma t2a_ovalty_indist v1 v2 ω : ovalty v1 ω -> ovalty v2 ω -> v1 ≈ v2.
Proof.
  intros H1. revert v2. induction H1; intros w2 H2; inversion H2; subst.
  - constructor.
  - constructor.
  - constructor; eauto.
  - constructor.
Qed.

Lemma ok_mux Σ b v1 v2 :
  gctx_wf Σ -> gctx_ty Σ -> ok Σ (EMux (EBoxedLit b) v1 v2) ->
  wval v1 -> wval v2 -> v1 ≈ v2.
Proof.
  intros Hwf Hgty Hok W1 W2. destruct Hok as [(l & T & H) | H].
  2: { apply inv_oty_not_term_shape in H. cbn in H. contradiction. }
  apply inv_mux in H; [|auto].
  destruct H as (τ & _ & H1 & H2 & Hlc & Hob & _).
  destruct (t2a_canon _ _ _ _ Hwf H1 eq_refl W1 τ (rtc_refl _ _) Hob) as (ω1 & V1 & R1).
  destruct (t2a_canon _ _ _ _ Hwf H2 eq_refl W2 τ (rtc_refl _ _) Hob) as (ω2 & V2 & R2).
  destruct (pr_confluence _ _ _ _ Hwf R1 R2) as (d & D1 & D2).
  pose proof (t2a_ovalty_otval _ _ V1) as O1.
  pose proof (t2a_ovalty_otval _ _ V2) as O2.
  apply pr_otval_rtc in D1; [|auto|auto]. apply pr_otval_rtc in D2; [|auto|auto].
  subst. eapply t2a_ovalty_indist; eauto.
Qed.

(** ================== Part 2: ok_bwf ================== *)
Lemma t2a_bwf_open_ e : forall kk xx, bwf (open_ kk (EFVar xx) e) -> bwf e.
Proof.
  induction e; intros kk xx H; cbn in H |- *;
    try exact I; try exact H;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (destruct l; cbn in *);
    repeat split; eauto;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; eauto.
Qed.

Lemma t2a_bwf_cof L e :
  (forall x, x ∉ L -> bwf (open (EFVar x) e)) -> bwf e.
Proof.
  intros H. pose proof (H (fresh L) (is_fresh L)) as H1.
  exact (t2a_bwf_open_ e 0 _ H1).
Qed.

Scheme t2a_ty_ind2 := Induction for ty Sort Prop
  with t2a_oty_ind2 := Induction for oty Sort Prop.
Combined Scheme t2a_ty_oty_ind from t2a_ty_ind2, t2a_oty_ind2.

Lemma t2a_bwf_mut Σ :
  (forall Γ e l T, ty Σ Γ e l T -> bwf e) /\ (forall Γ τ, oty Σ Γ τ -> bwf τ).
Proof.
  apply (t2a_ty_oty_ind Σ (fun Γ e l T _ => bwf e) (fun Γ τ _ => bwf τ));
    intros; cbn in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split;
    first [ assumption | exact I | (eapply t2a_bwf_cof; eassumption) ].
Qed.

Lemma ok_bwf Σ e : ok Σ e -> bwf e.
Proof.
  intros [(l & T & H) | H].
  - exact (proj1 (t2a_bwf_mut Σ) _ _ _ _ H).
  - exact (proj2 (t2a_bwf_mut Σ) _ _ H).
Qed.
(* ======== Typing2b1 ======== *)
(** Preservation for base redexes, group A; prefix [t2b1_]. *)


(** ---- generic helpers ---- *)
Lemma t2b1_conv_open_cof Σ L (a a' : expr) s :
  gctx_wf Σ -> lc s ->
  (forall x, x ∉ L -> conv Σ (open (EFVar x) a) (open (EFVar x) a')) ->
  conv Σ (open s a) (open s a').
Proof.
  intros Hwf Hs H.
  set (x := fresh (L ∪ fv a ∪ fv a')).
  assert (Hx : x ∉ L ∪ fv a ∪ fv a') by apply is_fresh.
  apply pr_conv_open with (x := x); auto; set_solver.
Qed.

Lemma t2b1_open_branch Σ L l1 τ1 τ s e l :
  gctx_wf Σ -> lc τ ->
  (forall x, x ∉ L -> ty Σ (<[x:=(l1, τ1)]> ∅) (open (EFVar x) e) l τ) ->
  ty Σ ∅ s l1 τ1 -> ty Σ ∅ (open s e) l τ.
Proof.
  intros Hwf Hlc H Hs.
  pose proof (t1_ty_open Σ L l1 τ1 s e l τ Hwf) as H1.
  rewrite (open_lc τ) in H1 by exact Hlc.
  apply H1; auto. intros x Hx. rewrite (open_lc τ) by exact Hlc. auto.
Qed.

Lemma t2b1_lc_sum Σ Γ e l l1 l2 b : ty Σ Γ e l (ESum b l1 l2) -> lc l1 /\ lc l2.
Proof.
  intros H. apply t1_ty_lc in H. destruct H as [_ H]. inversion H; subst. auto.
Qed.

Lemma t2b1_le_trans3 (a b c d : bool) : a ⊑ b -> b ⊑ c -> c ⊑ d -> a ⊑ d.
Proof. intros. eapply inv_le_trans; [|eauto]. eapply inv_le_trans; eauto. Qed.

(** ---- red_app ---- *)
Lemma red_app Σ l0 τ e v l T :
  gctx_wf Σ -> gctx_ty Σ -> wval v ->
  ty Σ ∅ (EApp (EAbs l0 τ e) v) l T -> ty Σ ∅ (open v e) l T.
Proof.
  intros Hwf Hgt Hv H.
  apply inv_app in H; [|exact Hwf].
  destruct H as (l1 & l2 & τ1 & τ2 & Hf & Hx & Hc & HlcT & Hl).
  apply inv_abs in Hf; [|exact Hwf].
  destruct Hf as (l1' & τ1' & L & Hb & Hlcτ & Hcp & Hlcpi & Hl1).
  apply pr_conv_pi_inv in Hcp; [|exact Hwf].
  destruct Hcp as (-> & Hcτ & L' & Hcb).
  pose proof (t1_ty_lc _ _ _ _ _ Hx) as [Hlcv Hlcτ2].
  assert (Hxv : ty Σ ∅ v l2 τ).
  { eapply inv_conv_up; [exact Hx| |exact Hlcτ|apply inv_le_refl].
    apply pr_conv_sym; auto. }
  pose proof (t1_ty_open Σ L l2 τ v e l1' τ1' Hwf Hb Hxv) as H1.
  eapply inv_conv_up; [exact H1| |exact HlcT|].
  - eapply pr_conv_trans; [exact Hwf| |exact Hc].
    apply t2b1_conv_open_cof with (L := L'); auto.
  - eapply inv_le_trans; eauto.
Qed.

Lemma red_let Σ v e l T :
  gctx_wf Σ -> gctx_ty Σ -> wval v ->
  ty Σ ∅ (ELet v e) l T -> ty Σ ∅ (open v e) l T.
Proof.
  intros Hwf Hgt Hv H.
  apply inv_let in H; [|exact Hwf].
  destruct H as (l1 & l2 & τ1 & τ2 & L & H1 & H2 & Hc & HlcT & Hl).
  pose proof (t1_ty_open Σ L l1 τ1 v e l2 τ2 Hwf H2 H1) as H3.
  eapply inv_conv_up; [exact H3|exact Hc|exact HlcT|].
  eapply inv_le_trans; [apply inv_le_join_r|exact Hl].
Qed.

Lemma red_if Σ b e1 e2 l T :
  gctx_wf Σ -> gctx_ty Σ ->
  ty Σ ∅ (EIte false (ELit b) e1 e2) l T -> ty Σ ∅ (if b then e1 else e2) l T.
Proof.
  intros Hwf Hgt H.
  apply inv_if in H; [|exact Hwf].
  destruct H as [(l1 & l2 & τ & H0 & H1 & H2 & Hlc & Hc & HlcT & Hl)
    | (l0 & l1 & l2 & τ & H0 & H1 & H2 & Hc & HlcT & Hl)].
  - destruct b; (eapply inv_conv_up; [eassumption|exact Hc|exact HlcT|]);
      (eapply inv_le_trans; [|exact Hl]);
      [apply inv_le_join_l|apply inv_le_join_r].
  - destruct b; (eapply inv_conv_up; [eassumption|exact Hc|exact HlcT|]);
      (eapply inv_le_trans; [|exact Hl]);
      [eapply inv_le_trans; [apply inv_le_join_r|apply inv_le_join_l]
      |apply inv_le_join_r].
Qed.

Lemma red_proj Σ b v1 v2 l T :
  gctx_wf Σ -> gctx_ty Σ -> wval v1 -> wval v2 ->
  ty Σ ∅ (EProj b (EPair v1 v2)) l T -> ty Σ ∅ (if b then v1 else v2) l T.
Proof.
  intros Hwf Hgt Hv1 Hv2 H.
  apply inv_proj in H; [|exact Hwf].
  destruct H as (l' & τ1 & τ2 & Hp & Hc & HlcT & Hl).
  apply inv_pair in Hp; [|exact Hwf].
  destruct Hp as (la & lb & τa & τb & Ha & Hb & Hcp & _ & Hlab).
  apply pr_conv_prod_inv in Hcp; [|exact Hwf].
  destruct Hcp as [Hca Hcb].
  destruct b.
  - eapply inv_conv_up; [exact Ha| |exact HlcT|].
    + eapply pr_conv_trans; eauto.
    + eapply t2b1_le_trans3; [apply inv_le_join_l|exact Hlab|exact Hl].
  - eapply inv_conv_up; [exact Hb| |exact HlcT|].
    + eapply pr_conv_trans; eauto.
    + eapply t2b1_le_trans3; [apply inv_le_join_r|exact Hlab|exact Hl].
Qed.

Lemma red_unfold Σ X X' v l T :
  gctx_wf Σ -> gctx_ty Σ -> wval v ->
  ty Σ ∅ (EUnfold X (EFold X' v)) l T -> ty Σ ∅ v l T.
Proof.
  intros Hwf Hgt Hv H.
  apply inv_unfold in H; [|exact Hwf].
  destruct H as (l' & τ & HX & Hlcτ & Hf & Hc & HlcT & Hl).
  apply inv_fold in Hf; [|exact Hwf].
  destruct Hf as (l'' & τ'' & HX' & Hv' & Hcg & _ & Hl'').
  assert (X' = X) by (eapply pr_conv_adt_inv; eauto). subst X'.
  rewrite HX in HX'. injection HX' as <-.
  eapply inv_conv_up; [exact Hv'|exact Hc|exact HlcT|].
  eapply inv_le_trans; eauto.
Qed.

Lemma red_fun Σ x T0 e l T :
  gctx_wf Σ -> gctx_ty Σ -> Σ !! x = Some (DFun T0 e) ->
  ty Σ ∅ (EGVar x) l T -> ty Σ ∅ e l T.
Proof.
  intros Hwf Hgt Hx H. destruct T0 as [l0 T0].
  apply inv_gvar in H; [|exact Hwf].
  destruct H as (l' & T' & e' & Hx' & Hlc & Hc & HlcT & Hl).
  rewrite Hx in Hx'. injection Hx' as <- <- <-.
  pose proof (Hgt _ _ Hx) as [_ Hty]. simpl in Hty.
  eapply inv_conv_up; [exact Hty|exact Hc|exact HlcT|exact Hl].
Qed.

Lemma red_oadt_not_ty Σ X τ' τ v l T :
  gctx_wf Σ -> gctx_ty Σ -> Σ !! X = Some (DOADT τ' τ) ->
  ty Σ ∅ (EApp (EGVar X) v) l T -> False.
Proof.
  intros Hwf Hgt Hx H.
  apply inv_app in H; [|exact Hwf].
  destruct H as (l1 & l2 & τ1 & τ2 & Hf & _).
  apply inv_gvar in Hf; [|exact Hwf].
  destruct Hf as (l' & T' & e & Hx' & _). rewrite Hx in Hx'. discriminate.
Qed.

Lemma red_sec Σ b l T :
  gctx_wf Σ -> gctx_ty Σ ->
  ty Σ ∅ (ESec (ELit b)) l T -> ty Σ ∅ (EBoxedLit b) l T.
Proof.
  intros Hwf Hgt H.
  apply inv_sec in H; [|exact Hwf].
  destruct H as (l' & _ & Hc & HlcT & _).
  eapply inv_conv_up; [apply ty_boxed_lit|exact Hc|exact HlcT|apply inv_false_le].
Qed.

Lemma red_mux Σ b v1 v2 l T :
  gctx_wf Σ -> gctx_ty Σ -> wval v1 -> wval v2 ->
  ty Σ ∅ (EMux (EBoxedLit b) v1 v2) l T -> ty Σ ∅ (if b then v1 else v2) l T.
Proof.
  intros Hwf Hgt Hv1 Hv2 H.
  apply inv_mux in H; [|exact Hwf].
  destruct H as (τ & _ & H1 & H2 & _ & _ & Hc & HlcT).
  destruct b; (eapply inv_conv_up; [eassumption|exact Hc|exact HlcT|apply inv_false_le]).
Qed.

(** ---- oty versions ---- *)
Lemma red_oty_oadt Σ X τ' τ v :
  gctx_wf Σ -> gctx_ty Σ -> wval v -> Σ !! X = Some (DOADT τ' τ) ->
  oty Σ ∅ (EApp (EGVar X) v) -> oty Σ ∅ (open v τ).
Proof.
  intros Hwf Hgt Hv Hx H.
  apply inv_oty_oadt in H.
  destruct H as (X0 & τ0 & body & Heq & Hx0 & Hty).
  injection Heq as <-. rewrite Hx in Hx0. injection Hx0 as <- <-.
  pose proof (Hgt _ _ Hx) as [_ [L HL]].
  eapply t1_oty_open; eauto.
Qed.
(** Local oty inversions with expression-valued binders
    (the InvApi versions use [b : bool] through the implicit type, which
    coerces to [ELit b]). *)
Lemma t2b1_oty_if Σ Γ l e0 (a a' : expr) : oty Σ Γ (EIte l e0 a a') ->
  l = false /\ ty Σ Γ e0 false (EBool false) /\ oty Σ Γ a /\ oty Σ Γ a'.
Proof. intros H. inversion H; subst. auto. Qed.

Lemma t2b1_oty_case Σ Γ l e0 (a a' : expr) : oty Σ Γ (ECase l e0 a a') ->
  l = false /\ exists τ1 τ2 L1 L2,
    ty Σ Γ e0 false (ESum false τ1 τ2) /\
    (forall x, x ∉ L1 -> oty Σ (<[x:=(false, τ1)]>Γ) (open (EFVar x) a)) /\
    (forall x, x ∉ L2 -> oty Σ (<[x:=(false, τ2)]>Γ) (open (EFVar x) a')).
Proof.
  intros H. inversion H; subst. split; [reflexivity|].
  eexists _, _, _, _. eauto.
Qed.

Lemma t2b1_oty_let Σ Γ e (b' : expr) : oty Σ Γ (ELet e b') ->
  exists τ L, ty Σ Γ e false τ /\
    (forall x, x ∉ L -> oty Σ (<[x:=(false, τ)]>Γ) (open (EFVar x) b')).
Proof. intros H. inversion H; subst. eexists _, _. eauto. Qed.

Lemma red_oty_if Σ b (a c : expr) :
  gctx_wf Σ -> gctx_ty Σ ->
  oty Σ ∅ (EIte false (ELit b) a c) -> oty Σ ∅ (if b then a else c).
Proof.
  intros Hwf Hgt H.
  apply t2b1_oty_if in H. destruct H as (_ & _ & Ha & Hc).
  destruct b; assumption.
Qed.

Lemma red_oty_let Σ v (b : expr) :
  gctx_wf Σ -> gctx_ty Σ -> wval v ->
  oty Σ ∅ (ELet v b) -> oty Σ ∅ (open v b).
Proof.
  intros Hwf Hgt Hv H.
  apply t2b1_oty_let in H. destruct H as (τ & L & Hv' & Hb).
  eapply t1_oty_open; eauto.
Qed.
Lemma t2b1_lc_subst_inv y s (e : expr) : lc s -> lc (subst y s e) -> lc e.
Proof.
  intros Hs H. remember (subst y s e) as t eqn:Heq. revert e Heq.
  induction H; intros f Heq; destruct f; simpl in Heq;
    try discriminate Heq;
    try (case_decide; [subst; constructor|discriminate Heq]; fail);
    try (inversion Heq; subst; constructor; eauto; fail).
  - inversion Heq; subst. eapply LCPi with (L := L ∪ {[y]}); [|eapply IHlc; reflexivity].
    intros x Hx. eapply (H0 x); [set_solver|].
    symmetry. apply subst_open_var; [set_solver|exact Hs].
  - inversion Heq; subst. eapply LCAbs with (L := L ∪ {[y]}); [|eapply IHlc; reflexivity].
    intros x Hx. eapply (H0 x); [set_solver|].
    symmetry. apply subst_open_var; [set_solver|exact Hs].
  - inversion Heq; subst. eapply LCLet with (L := L ∪ {[y]}); [|eapply IHlc; reflexivity].
    intros x Hx. eapply (H0 x); [set_solver|].
    symmetry. apply subst_open_var; [set_solver|exact Hs].
  - inversion Heq; subst. eapply LCCase with (L1 := L1 ∪ {[y]}) (L2 := L2 ∪ {[y]}); [| |eapply IHlc; reflexivity].
    + intros x Hx. eapply (H0 x); [set_solver|].
      symmetry. apply subst_open_var; [set_solver|exact Hs].
    + intros x Hx. eapply (H2 x); [set_solver|].
      symmetry. apply subst_open_var; [set_solver|exact Hs].
Qed.

Lemma t2b1_body_of_lc_open (τ s : expr) : lc s -> lc (open s τ) -> body τ.
Proof.
  intros Hs H. exists ∅. intros x _.
  set (y := fresh (fv τ)). assert (Hy : y ∉ fv τ) by apply is_fresh.
  assert (Hlc : lc (open (EFVar y) τ)).
  { eapply t2b1_lc_subst_inv with (y := y) (s := s); [exact Hs|].
    rewrite <- subst_intro by exact Hy. exact H. }
  rewrite (subst_intro τ y (EFVar x) Hy). apply lc_subst; [exact Hlc|constructor].
Qed.

Lemma t2b1_conv_inj Σ l b (A A' v : expr) :
  gctx_wf Σ -> lc v -> conv Σ A A' -> conv Σ (EInj l b A v) (EInj l b A' v).
Proof.
  intros Hwf Hv (c & H1 & H2). exists (EInj l b c v).
  assert (Hg : forall d, rtc (pared Σ) A d -> rtc (pared Σ) (EInj l b A v) (EInj l b d v)).
  { intros d Hd. apply (rtc_congruence (R := pared Σ) (fun t => EInj l b t v) (pared Σ) A d); [|exact Hd].
    intros x y Hxy. apply RCgrInj; [apply pr_pared_refl; auto|exact Hxy]. }
  assert (Hg' : forall d, rtc (pared Σ) A' d -> rtc (pared Σ) (EInj l b A' v) (EInj l b d v)).
  { intros d Hd. apply (rtc_congruence (R := pared Σ) (fun t => EInj l b t v) (pared Σ) A' d); [|exact Hd].
    intros x y Hxy. apply RCgrInj; [apply pr_pared_refl; auto|exact Hxy]. }
  split; auto.
Qed.

Lemma t2b1_inj_branch Σ L l1 b τ1 (S v e1 τ0 : expr) :
  gctx_wf Σ ->
  (forall x, x ∉ L -> ty Σ (<[x:=(false, τ1)]> ∅) (open (EFVar x) e1) l1
      (open (EInj false b S (EFVar x)) τ0)) ->
  ty Σ ∅ v false τ1 ->
  ty Σ ∅ (open v e1) l1 (open (EInj false b S v) τ0).
Proof.
  intros Hwf H Hv. pose proof (t1_ty_lc _ _ _ _ _ Hv) as [Hlcv _].
  assert (Hex : exists x, x ∉ L ∪ fv e1 ∪ fv τ0 ∪ fv τ1 ∪ fv S).
  { exists (fresh (L ∪ fv e1 ∪ fv τ0 ∪ fv τ1 ∪ fv S)). apply is_fresh. }
  destruct Hex as [x Hx].
  pose proof (t1_ty_subst Σ x false τ1 v (open (EFVar x) e1) l1 _ Hwf
    (H x ltac:(set_solver)) ltac:(set_solver) Hv) as H1.
  rewrite <- subst_intro in H1 by set_solver.
  rewrite subst_open in H1 by exact Hlcv. simpl in H1.
  rewrite (subst_fresh τ0 x v), (subst_fresh S x v) in H1 by set_solver.
  rewrite decide_True in H1 by reflexivity.
  exact H1.
Qed.

Lemma red_case Σ b τ v e1 e2 l T :
  gctx_wf Σ -> gctx_ty Σ -> wval v ->
  ty Σ ∅ (ECase false (EInj false b τ v) e1 e2) l T ->
  ty Σ ∅ (if b then open v e1 else open v e2) l T.
Proof.
  intros Hwf Hgt Hv H.
  apply inv_case in H; [|exact Hwf].
  destruct H as [(l1 & l2 & τ1 & τ2 & τ0 & L1 & L2 & H0 & H1 & H2 & Hlc0 & Hc & HlcT & Hl)
    | (l0 & l1 & l2 & τ1 & τ2 & τ0 & L1 & L2 & H0 & H1 & H2 & Hlc0 & Hc & HlcT & Hl)].
  - pose proof (t1_ty_lc _ _ _ _ _ H0) as [Hlce0 HlcS].
    apply inv_inj in H0; [|exact Hwf].
    destruct H0 as (l' & τ1' & τ2' & -> & Hv' & Hlcτ & Hcs & _ & Hl').
    apply inv_le_false in Hl'. subst l'.
    pose proof (pr_conv_sym _ _ _ Hwf Hcs) as Hcs'.
    apply pr_conv_sum_inv in Hcs; [|exact Hwf]. destruct Hcs as (_ & Hc1 & Hc2).
    inversion HlcS; subst.
    assert (Hbody : body τ0) by (eapply t2b1_body_of_lc_open; [exact Hlce0|exact Hlc0]).
    assert (Hcv : lc v) by (inversion Hlce0; auto).
    destruct b.
    + simpl.
      assert (Hv1 : ty Σ ∅ v false τ1).
      { eapply inv_conv_up; [exact Hv'|exact Hc1|assumption|apply inv_le_refl]. }
      pose proof (t2b1_inj_branch _ _ _ _ _ _ _ _ _ Hwf H1 Hv1) as Hq.
      eapply inv_conv_up; [exact Hq| |exact HlcT|].
      * eapply pr_conv_trans; [exact Hwf| |exact Hc].
        apply pr_conv_open_arg; [exact Hwf|exact Hbody|].
        apply t2b1_conv_inj; [exact Hwf|exact Hcv|exact Hcs'].
      * eapply inv_le_trans; [apply inv_le_join_l|exact Hl].
    + simpl.
      assert (Hv1 : ty Σ ∅ v false τ2).
      { eapply inv_conv_up; [exact Hv'|exact Hc2|assumption|apply inv_le_refl]. }
      pose proof (t2b1_inj_branch _ _ _ _ _ _ _ _ _ Hwf H2 Hv1) as Hq.
      eapply inv_conv_up; [exact Hq| |exact HlcT|].
      * eapply pr_conv_trans; [exact Hwf| |exact Hc].
        apply pr_conv_open_arg; [exact Hwf|exact Hbody|].
        apply t2b1_conv_inj; [exact Hwf|exact Hcv|exact Hcs'].
      * eapply inv_le_trans; [apply inv_le_join_r|exact Hl].
  - pose proof (t1_ty_lc _ _ _ _ _ H0) as [Hlce0 HlcS].
    apply inv_inj in H0; [|exact Hwf].
    destruct H0 as (l' & τ1' & τ2' & -> & Hv' & Hlcτ & Hcs & _ & Hl').
    apply pr_conv_sum_inv in Hcs; [|exact Hwf]. destruct Hcs as (_ & Hc1 & Hc2).
    inversion HlcS; subst.
    destruct b.
    + simpl.
      assert (Hv1 : ty Σ ∅ v l0 τ1).
      { eapply inv_conv_up; [exact Hv'|exact Hc1|assumption|exact Hl']. }
      pose proof (t2b1_open_branch _ _ _ _ _ _ _ _ Hwf Hlc0 H1 Hv1) as Hq.
      eapply inv_conv_up; [exact Hq|exact Hc|exact HlcT|].
      eapply inv_le_trans; [|exact Hl].
      eapply inv_le_trans; [apply inv_le_join_r|apply inv_le_join_l].
    + simpl.
      assert (Hv1 : ty Σ ∅ v l0 τ2).
      { eapply inv_conv_up; [exact Hv'|exact Hc2|assumption|exact Hl']. }
      pose proof (t2b1_open_branch _ _ _ _ _ _ _ _ Hwf Hlc0 H2 Hv1) as Hq.
      eapply inv_conv_up; [exact Hq|exact Hc|exact HlcT|].
      eapply inv_le_trans; [|exact Hl]. apply inv_le_join_r.
Qed.

Lemma red_oty_case Σ b τ v (a c : expr) :
  gctx_wf Σ -> gctx_ty Σ -> wval v ->
  oty Σ ∅ (ECase false (EInj false b τ v) a c) ->
  oty Σ ∅ (if b then open v a else open v c).
Proof.
  intros Hwf Hgt Hv H.
  apply t2b1_oty_case in H. destruct H as (_ & τ1 & τ2 & L1 & L2 & H0 & Ha & Hc).
  apply inv_inj in H0; [|exact Hwf].
  destruct H0 as (l' & τ1' & τ2' & -> & Hv' & Hlcτ & Hcs & HlcS & Hl').
  apply pr_conv_sum_inv in Hcs; [|exact Hwf]. destruct Hcs as (_ & Hc1 & Hc2).
  inversion HlcS; subst.
  destruct b; simpl.
  - assert (Hv1 : ty Σ ∅ v false τ1).
    { eapply inv_conv_up; [exact Hv'|exact Hc1|assumption|exact Hl']. }
    eapply t1_oty_open; eauto.
  - assert (Hv1 : ty Σ ∅ v false τ2).
    { eapply inv_conv_up; [exact Hv'|exact Hc2|assumption|exact Hl']. }
    eapply t1_oty_open; eauto.
Qed.

(** ---- canonical forms for oblivious values ---- *)
Lemma t2b1_conv_otval Σ a ω :
  gctx_wf Σ -> otval ω -> conv Σ a ω -> rtc (pared Σ) a ω.
Proof.
  intros Hwf Hot (c & H1 & H2).
  pose proof (pr_otval_rtc Σ ω c Hwf Hot H2) as ->. exact H1.
Qed.

Lemma t2b1_canon Σ v :
  gctx_wf Σ -> oval v ->
  forall l T w, ty Σ ∅ v l T -> otval w -> conv Σ T w -> ovalty v w.
Proof.
  intros Hwf Hov. induction Hov; intros l T w Hty Hot Hc.
  - apply inv_unit in Hty; [|exact Hwf]. destruct Hty as [Hc1 _].
    pose proof (pr_conv_trans _ _ _ _ Hwf Hc1 Hc) as Hc2.
    apply t2b1_conv_otval in Hc2; [|assumption|assumption].
    apply pr_rtc_unitt in Hc2; [|exact Hwf]. subst. constructor.
  - apply inv_boxed_lit in Hty; [|exact Hwf]. destruct Hty as [Hc1 _].
    pose proof (pr_conv_trans _ _ _ _ Hwf Hc1 Hc) as Hc2.
    apply t2b1_conv_otval in Hc2; [|assumption|assumption].
    apply pr_rtc_bool in Hc2; [|exact Hwf]. subst. constructor.
  - apply inv_pair in Hty; [|exact Hwf].
    destruct Hty as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hc1 & _).
    pose proof (pr_conv_trans _ _ _ _ Hwf Hc1 Hc) as Hc2.
    apply t2b1_conv_otval in Hc2; [|assumption|assumption].
    apply pr_rtc_prod in Hc2; [|exact Hwf].
    destruct Hc2 as (a' & b' & -> & Hr1 & Hr2).
    inversion Hot; subst.
    constructor.
    + eapply IHHov1; [exact H1|assumption|]. apply pr_conv_rtc; auto.
    + eapply IHHov2; [exact H2|assumption|]. apply pr_conv_rtc; auto.
  - apply inv_boxed_inj in Hty; [|exact Hwf].
    destruct Hty as (Ho & Hc1 & _).
    pose proof (pr_conv_trans _ _ _ _ Hwf Hc1 Hc) as Hc2.
    apply t2b1_conv_otval in Hc2; [|assumption|assumption].
    pose proof (pr_otval_rtc Σ _ _ Hwf H Hc2) as <-. exact Ho.
Qed.

Lemma red_oinj Σ b ω v l T :
  gctx_wf Σ -> gctx_ty Σ -> otval ω -> oval v ->
  ty Σ ∅ (EInj true b ω v) l T -> ty Σ ∅ (EBoxedInj b ω v) l T.
Proof.
  intros Hwf Hgt Hot Hov H.
  apply inv_oinj in H; [|exact Hwf].
  destruct H as (τ1 & τ2 & -> & Hv & _ & Hc & HlcT).
  inversion Hot; subst.
  pose proof (t1_ty_lc _ _ _ _ _ Hv) as [_ Hlcb].
  assert (Hov' : ovalty v (if b then τ1 else τ2)).
  { eapply t2b1_canon; [exact Hwf|exact Hov|exact Hv| |].
    - destruct b; assumption.
    - apply pr_conv_refl; auto. }
  assert (Hot' : otval (if b then τ2 else τ1)) by (destruct b; assumption).
  assert (Hbi : ovalty (EBoxedInj b (ESum true τ1 τ2) v) (ESum true τ1 τ2))
    by (apply OTOSum; assumption).
  eapply inv_conv_up; [apply ty_boxed_inj; exact Hbi|exact Hc|exact HlcT|apply inv_false_le].
Qed.
(* ======== Typing2b2 ======== *)
(** Preservation for base redexes, group B; prefix [t2b2_]. *)


Lemma t2b2_ovalty_ty Σ Γ v ω : ovalty v ω -> ty Σ Γ v false ω.
Proof.
  intros H. induction H.
  - apply ty_unit.
  - apply ty_boxed_lit.
  - eapply ty_pair; eauto.
  - apply ty_boxed_inj. constructor; auto.
Qed.

Lemma t2b2_lc_sum Σ Γ e l l1 l2 : ty Σ Γ e l (ESum false l1 l2) -> lc l1 /\ lc l2.
Proof.
  intros H. apply t1_ty_lc in H. destruct H as [_ H]. inversion H; subst. auto.
Qed.

Lemma t2b2_lc_osum Σ Γ e l l1 l2 : ty Σ Γ e l (ESum true l1 l2) -> lc l1 /\ lc l2.
Proof.
  intros H. apply t1_ty_lc in H. destruct H as [_ H]. inversion H; subst. auto.
Qed.

(** typing the body of a branch at a value *)
Lemma t2b2_open_branch Σ L l1 τ1 s e l T :
  gctx_wf Σ -> lc T ->
  (forall x, x ∉ L -> ty Σ (<[x:=(l1, τ1)]> ∅) (open (EFVar x) e) l (open (EFVar x) T)) ->
  ty Σ ∅ s l1 τ1 -> ty Σ ∅ (open s e) l T.
Proof.
  intros Hwf Hlc H Hs. pose proof (t1_ty_open _ _ _ _ _ _ _ _ Hwf H Hs) as H1.
  rewrite (open_lc T) in H1 by exact Hlc. exact H1.
Qed.

Lemma t2b2_open_branch' Σ L l1 τ1 τ s e l :
  gctx_wf Σ -> lc τ ->
  (forall x, x ∉ L -> ty Σ (<[x:=(l1, τ1)]> ∅) (open (EFVar x) e) l τ) ->
  ty Σ ∅ s l1 τ1 -> ty Σ ∅ (open s e) l τ.
Proof.
  intros Hwf Hlc H Hs. refine (t2b2_open_branch Σ L l1 τ1 s e l τ Hwf Hlc _ Hs).
  intros x Hx. rewrite (open_lc τ) by exact Hlc. auto.
Qed.

Lemma red_ocase Σ b ω1 ω2 v e1 e2 v1 v2 l T :
  gctx_wf Σ -> gctx_ty Σ -> oval v -> ovalty v1 ω1 -> ovalty v2 ω2 ->
  ty Σ ∅ (ECase true (EBoxedInj b (ESum true ω1 ω2) v) e1 e2) l T ->
  ty Σ ∅ (EIte true (EBoxedLit b)
            (if b then open v e1 else open v1 e1)
            (if b then open v2 e2 else open v e2)) l T.
Proof.
  intros Hwf Hgt Hv Hv1 Hv2 Hty.
  apply inv_ocase in Hty; [|exact Hwf].
  destruct Hty as (l1 & l2 & τ1 & τ2 & τ & L1 & L2 & H0 & H1 & H2 & Hlcτ & Hconv & HlcT & Hl).
  subst l.
  pose proof (inv_boxed_inj _ _ _ _ _ _ _ Hwf H0) as (Hov & Hc & _).
  pose proof (pr_conv_sum_inv _ _ _ _ _ _ _ Hwf Hc) as (_ & Hc1 & Hc2).
  destruct (t2b2_lc_osum _ _ _ _ _ _ H0) as [Hlc1 Hlc2].
  inversion Hov; subst.

  assert (Hb1 : ty Σ ∅ v1 false τ1).
  { eapply ty_conv; [apply t2b2_ovalty_ty; exact Hv1|exact Hc1|exact Hlc1|apply inv_le_refl]. }
  assert (Hb2 : ty Σ ∅ v2 false τ2).
  { eapply ty_conv; [apply t2b2_ovalty_ty; exact Hv2|exact Hc2|exact Hlc2|apply inv_le_refl]. }
  assert (Hvv : ty Σ ∅ v false (if b then ω1 else ω2)).
  { destruct b; simpl in *; apply t2b2_ovalty_ty; assumption. }
  assert (Hvτ : ty Σ ∅ v false (if b then τ1 else τ2)).
  { destruct b; simpl in *; (eapply ty_conv; [exact Hvv|assumption|assumption|apply inv_le_refl]). }
  eapply inv_conv_up; [|exact Hconv|exact HlcT|apply inv_le_refl].
  destruct b; simpl in *.
  - eapply ty_oif; [apply ty_boxed_lit| | |exact Hlcτ].
    + eapply t2b2_open_branch'; [exact Hwf|exact Hlcτ|exact H1|exact Hvτ].
    + eapply t2b2_open_branch'; [exact Hwf|exact Hlcτ|exact H2|exact Hb2].
  - eapply ty_oif; [apply ty_boxed_lit| | |exact Hlcτ].
    + eapply t2b2_open_branch'; [exact Hwf|exact Hlcτ|exact H1|exact Hb1].
    + eapply t2b2_open_branch'; [exact Hwf|exact Hlcτ|exact H2|exact Hvτ].
Qed.

Lemma red_tape_oif Σ b v1 v2 l T :
  gctx_wf Σ -> gctx_ty Σ -> woval v1 -> woval v2 ->
  ty Σ ∅ (ETape (EIte true (EBoxedLit b) v1 v2)) l T ->
  ty Σ ∅ (EMux (EBoxedLit b) (ETape v1) (ETape v2)) l T.
Proof.
  intros Hwf Hgt Hw1 Hw2 Hty.
  apply inv_tape in Hty; [|exact Hwf].
  destruct Hty as (l' & τ & Hi & Hlcτ & Hob & Hconv & HlcT).
  apply inv_oif in Hi; [|exact Hwf].
  destruct Hi as (l1 & l2 & τ' & H0 & H1 & H2 & Hlc' & Hc & _ & _).
  eapply inv_conv_up; [|exact Hconv|exact HlcT|apply inv_false_le].
  apply ty_mux; auto.
  - eapply ty_tape; [|exact Hlcτ|exact Hob].
    eapply ty_conv; [exact H1|exact Hc|exact Hlcτ|apply inv_le_true].
  - eapply ty_tape; [|exact Hlcτ|exact Hob].
    eapply ty_conv; [exact H2|exact Hc|exact Hlcτ|apply inv_le_true].
Qed.

Lemma red_tape_pair Σ v1 v2 l T :
  gctx_wf Σ -> gctx_ty Σ -> woval v1 -> woval v2 ->
  ty Σ ∅ (ETape (EPair v1 v2)) l T ->
  ty Σ ∅ (EPair (ETape v1) (ETape v2)) l T.
Proof.
  intros Hwf Hgt Hw1 Hw2 Hty.
  apply inv_tape in Hty; [|exact Hwf].
  destruct Hty as (l' & τ & Hp & Hlcτ & Hob & Hconv & HlcT).
  apply inv_pair in Hp; [|exact Hwf].
  destruct Hp as (la & lb & τ1 & τ2 & Ha & Hb & Hc & _ & _).
  destruct Hc as (c & Hc1 & Hc2).
  destruct (pr_rtc_prod _ _ _ _ Hwf Hc1) as (c1 & c2 & -> & Hr1 & Hr2).
  pose proof (pr_ob_rtc _ _ _ Hwf Hob Hc2) as Hobc.
  simpl in Hobc. apply andb_true_iff in Hobc as [Hob1 Hob2].
  pose proof (t1_ty_lc _ _ _ _ _ Ha) as [_ Hlc1].
  pose proof (t1_ty_lc _ _ _ _ _ Hb) as [_ Hlc2].
  pose proof (pr_rtc_pared_lc _ _ _ Hwf Hr1 Hlc1) as Hlcc1.
  pose proof (pr_rtc_pared_lc _ _ _ Hwf Hr2 Hlc2) as Hlcc2.
  assert (Hconvτ : conv Σ (EProd c1 c2) T).
  { eapply pr_conv_trans; [exact Hwf| |exact Hconv].
    apply pr_conv_sym; [exact Hwf|]. apply pr_conv_rtc; [exact Hwf|exact Hc2]. }
  eapply inv_conv_up; [|exact Hconvτ|exact HlcT|apply inv_false_le].
  refine (ty_pair Σ _ false false false _ _ _ _ _ _ eq_refl).
  - eapply ty_tape; [|exact Hlcc1|exact Hob1].
    eapply ty_conv; [exact Ha| |exact Hlcc1|apply inv_le_true].
    apply pr_conv_rtc; [exact Hwf|exact Hr1].
  - eapply ty_tape; [|exact Hlcc2|exact Hob2].
    eapply ty_conv; [exact Hb| |exact Hlcc2|apply inv_le_true].
    apply pr_conv_rtc; [exact Hwf|exact Hr2].
Qed.

Lemma red_tape_unit Σ l T :
  gctx_wf Σ -> gctx_ty Σ -> ty Σ ∅ (ETape EUnitV) l T -> ty Σ ∅ EUnitV l T.
Proof.
  intros Hwf Hgt Hty.
  apply inv_tape in Hty; [|exact Hwf].
  destruct Hty as (l' & τ & Hu & _ & _ & Hconv & HlcT).
  apply inv_unit in Hu; [|exact Hwf]. destruct Hu as [Hu _].
  eapply inv_conv_up; [apply ty_unit| |exact HlcT|apply inv_false_le].
  eapply pr_conv_trans; [exact Hwf|exact Hu|exact Hconv].
Qed.

Lemma red_tape_boxed_lit Σ b l T :
  gctx_wf Σ -> gctx_ty Σ -> ty Σ ∅ (ETape (EBoxedLit b)) l T -> ty Σ ∅ (EBoxedLit b) l T.
Proof.
  intros Hwf Hgt Hty.
  apply inv_tape in Hty; [|exact Hwf].
  destruct Hty as (l' & τ & Hu & _ & _ & Hconv & HlcT).
  apply inv_boxed_lit in Hu; [|exact Hwf]. destruct Hu as [Hu _].
  eapply inv_conv_up; [apply ty_boxed_lit| |exact HlcT|apply inv_false_le].
  eapply pr_conv_trans; [exact Hwf|exact Hu|exact Hconv].
Qed.

Lemma red_tape_boxed_inj Σ b ω v l T :
  gctx_wf Σ -> gctx_ty Σ -> otval ω -> oval v ->
  ty Σ ∅ (ETape (EBoxedInj b ω v)) l T -> ty Σ ∅ (EBoxedInj b ω v) l T.
Proof.
  intros Hwf Hgt _ _ Hty.
  apply inv_tape in Hty; [|exact Hwf].
  destruct Hty as (l' & τ & Hu & _ & _ & Hconv & HlcT).
  apply inv_boxed_inj in Hu; [|exact Hwf]. destruct Hu as (Hov & Hu & _).
  eapply inv_conv_up; [apply ty_boxed_inj; exact Hov| |exact HlcT|apply inv_false_le].
  eapply pr_conv_trans; [exact Hwf|exact Hu|exact Hconv].
Qed.

Lemma t2b2_oif_wrap Σ b e1 e2 l1 l2 τ l T :
  gctx_wf Σ ->
  ty Σ ∅ e1 l1 τ -> ty Σ ∅ e2 l2 τ -> lc τ -> conv Σ τ T -> lc T -> true ⊑ l ->
  ty Σ ∅ (EIte true (EBoxedLit b) e1 e2) l T.
Proof.
  intros Hwf H1 H2 Hlc Hc HlcT Hl.
  eapply inv_conv_up; [|exact Hc|exact HlcT|exact Hl].
  eapply ty_oif; [apply ty_boxed_lit|exact H1|exact H2|exact Hlc].
Qed.

Lemma t2b2_up_true Σ e l' τ' τ :
  ty Σ ∅ e l' τ' -> conv Σ τ' τ -> lc τ -> ty Σ ∅ e true τ.
Proof.
  intros H Hc Hlc. eapply ty_conv; [exact H|exact Hc|exact Hlc|apply inv_le_true].
Qed.

Lemma red_oif Σ (ℇ : expr -> expr) b v1 v2 l T :
  gctx_wf Σ -> gctx_ty Σ -> lectx ℇ -> wval v1 -> wval v2 ->
  ty Σ ∅ (ℇ (EIte true (EBoxedLit b) v1 v2)) l T ->
  ty Σ ∅ (EIte true (EBoxedLit b) (ℇ v1) (ℇ v2)) l T.
Proof.
  intros Hwf Hgt Hl Hw1 Hw2 Hty.
  destruct Hl; cbv beta in Hty |- *.
  - (* app *)
    apply inv_app in Hty; [|exact Hwf].
    destruct Hty as (l1 & l2 & τ1 & τ2 & Hi & Ha & Hc & HlcT & Hl1).
    apply inv_oif in Hi; [|exact Hwf].
    destruct Hi as (la & lb & τ & H0 & H1 & H2 & Hlcτ & Hcτ & Hlcpi & Hl1'). subst l1.
    pose proof (t2b2_up_true _ _ _ _ _ H1 Hcτ Hlcpi) as G1.
    pose proof (t2b2_up_true _ _ _ _ _ H2 Hcτ Hlcpi) as G2.
    pose proof (ty_app Σ ∅ true l2 _ _ τ1 τ2 G1 Ha) as A1.
    pose proof (ty_app Σ ∅ true l2 _ _ τ1 τ2 G2 Ha) as A2.
    destruct (t1_ty_lc _ _ _ _ _ A1) as [_ Hlc].
    eapply t2b2_oif_wrap; eauto.
  - (* sec *)
    apply inv_sec in Hty; [|exact Hwf].
    destruct Hty as (l' & Hi & Hc & HlcT & Hl').
    apply inv_oif in Hi; [|exact Hwf].
    destruct Hi as (la & lb & τ & H0 & H1 & H2 & Hlcτ & Hcτ & Hlcb & Hl1'). subst l'.
    pose proof (t2b2_up_true _ _ _ _ _ H1 Hcτ Hlcb) as G1.
    pose proof (t2b2_up_true _ _ _ _ _ H2 Hcτ Hlcb) as G2.
    pose proof (ty_sec Σ ∅ true _ G1) as A1.
    pose proof (ty_sec Σ ∅ true _ G2) as A2.
    eapply t2b2_oif_wrap; eauto. constructor.
  - (* public if *)
    apply inv_if in Hty; [|exact Hwf].
    destruct Hty as [Hty|Hty].
    + destruct Hty as (l1 & l2 & τ & H0 & _).
      apply inv_oif in H0; [|exact Hwf].
      destruct H0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hf). discriminate.
    + destruct Hty as (l0 & l1 & l2 & τ & H0 & H1 & H2 & Hc & HlcT & Hl0).
      apply inv_oif in H0; [|exact Hwf].
      destruct H0 as (la & lb & τ' & H0 & Hb1 & Hb2 & Hlcτ' & Hcτ' & Hlcb & Hl0'). subst l0.
      pose proof (t2b2_up_true _ _ _ _ _ Hb1 Hcτ' Hlcb) as G1.
      pose proof (t2b2_up_true _ _ _ _ _ Hb2 Hcτ' Hlcb) as G2.
      apply inv_join_le in Hl0 as [Hl0 _]. apply inv_join_le in Hl0 as [Hl0 _].
      pose proof (ty_if_nodep Σ ∅ true l1 l2 _ _ _ _ τ G1 H1 H2 eq_refl) as A1.
      pose proof (ty_if_nodep Σ ∅ true l1 l2 _ _ _ _ τ G2 H1 H2 eq_refl) as A2.
      destruct (t1_ty_lc _ _ _ _ _ H1) as [_ Hlc].
      eapply t2b2_oif_wrap; [exact Hwf|exact A1|exact A2|exact Hlc|exact Hc|exact HlcT|].
      simpl. exact Hl0.
  - (* proj *)
    apply inv_proj in Hty; [|exact Hwf].
    destruct Hty as (l' & τ1 & τ2 & Hi & Hc & HlcT & Hl').
    apply inv_oif in Hi; [|exact Hwf].
    destruct Hi as (la & lb & τ & H0 & H1 & H2 & Hlcτ & Hcτ & Hlcb & Hl1'). subst l'.
    pose proof (t2b2_up_true _ _ _ _ _ H1 Hcτ Hlcb) as G1.
    pose proof (t2b2_up_true _ _ _ _ _ H2 Hcτ Hlcb) as G2.
    pose proof (ty_proj Σ ∅ true b0 _ _ _ G1) as A1.
    pose proof (ty_proj Σ ∅ true b0 _ _ _ G2) as A2.
    destruct (t1_ty_lc _ _ _ _ _ A1) as [_ Hlc].
    eapply t2b2_oif_wrap; eauto.
  - (* public case *)
    apply inv_case in Hty; [|exact Hwf].
    destruct Hty as [Hty|Hty].
    + destruct Hty as (l1 & l2 & τ1 & τ2 & τ & L1 & L2 & H0 & _).
      apply inv_oif in H0; [|exact Hwf].
      destruct H0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hf). discriminate.
    + destruct Hty as (l0 & l1 & l2 & τ1 & τ2 & τ & L1 & L2 & H0 & H1 & H2 & Hlcτ & Hc & HlcT & Hl0).
      apply inv_oif in H0; [|exact Hwf].
      destruct H0 as (la & lb & τ' & H0 & Hb1 & Hb2 & Hlcτ' & Hcτ' & Hlcb & Hl0'). subst l0.
      pose proof (t2b2_up_true _ _ _ _ _ Hb1 Hcτ' Hlcb) as G1.
      pose proof (t2b2_up_true _ _ _ _ _ Hb2 Hcτ' Hlcb) as G2.
      apply inv_join_le in Hl0 as [Hl0 _]. apply inv_join_le in Hl0 as [Hl0 _].
      pose proof (ty_case_nodep Σ ∅ true l1 l2 _ _ _ _ τ1 τ2 τ L1 L2 G1 H1 H2 Hlcτ eq_refl) as A1.
      pose proof (ty_case_nodep Σ ∅ true l1 l2 _ _ _ _ τ1 τ2 τ L1 L2 G2 H1 H2 Hlcτ eq_refl) as A2.
      eapply t2b2_oif_wrap; [exact Hwf|exact A1|exact A2|exact Hlcτ|exact Hc|exact HlcT|].
      simpl. exact Hl0.
  - (* unfold *)
    apply inv_unfold in Hty; [|exact Hwf].
    destruct Hty as (l' & τ & HX & Hlcτ & Hi & Hc & HlcT & Hl').
    apply inv_oif in Hi; [|exact Hwf].
    destruct Hi as (la & lb & τ' & H0 & H1 & H2 & Hlcτ' & Hcτ & Hlcb & Hl1'). subst l'.
    pose proof (t2b2_up_true _ _ _ _ _ H1 Hcτ Hlcb) as G1.
    pose proof (t2b2_up_true _ _ _ _ _ H2 Hcτ Hlcb) as G2.
    pose proof (ty_unfold Σ ∅ true X _ _ HX Hlcτ G1) as A1.
    pose proof (ty_unfold Σ ∅ true X _ _ HX Hlcτ G2) as A2.
    eapply t2b2_oif_wrap; eauto.
Qed.
(* ======== Typing2c ======== *)
(** Subject reduction for [ty]/[oty]: proves [ok_step] (prefix [t2c_]). *)




Lemma t2c_lc_subst_inv y s c : lc s -> lc c -> forall a, c = subst y s a -> lc a.
Proof.
  intros Hs Hc. induction Hc; intros a Ha; destruct a; try (constructor; fail);
    simpl in Ha; try discriminate; inj_all; subst.
  - eapply LCPi with (L := L ∪ {[y]}); [|eauto].
    intros x Hx. eapply (H0 x); [set_solver|]. symmetry. apply subst_open_var; [set_solver|auto].
  - eapply LCAbs with (L := L ∪ {[y]}); [|eauto].
    intros x Hx. eapply (H0 x); [set_solver|]. symmetry. apply subst_open_var; [set_solver|auto].
  - eapply LCLet with (L := L ∪ {[y]}); [|eauto].
    intros x Hx. eapply (H0 x); [set_solver|]. symmetry. apply subst_open_var; [set_solver|auto].
  - eapply LCCase with (L1 := L1 ∪ {[y]}) (L2 := L2 ∪ {[y]}); [| |eauto].
    + intros x Hx. eapply (H0 x); [set_solver|]. symmetry. apply subst_open_var; [set_solver|auto].
    + intros x Hx. eapply (H2 x); [set_solver|]. symmetry. apply subst_open_var; [set_solver|auto].
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; eauto.
  - constructor; auto.
Qed.

Lemma t2c_body_of_lc_open τ s : lc s -> lc (open s τ) -> body τ.
Proof.
  intros Hs H.
  set (y := fresh (fv τ)). assert (Hy : y ∉ fv τ) by apply is_fresh.
  rewrite (subst_intro τ y s) in H by auto.
  assert (Hl : lc (open (EFVar y) τ)) by exact (t2c_lc_subst_inv y s _ Hs H _ eq_refl).
  exists ∅. intros x _. rewrite (subst_intro τ y (EFVar x)) by auto.
  apply lc_subst; [auto | constructor].
Qed.

(** ---------------------------------------------------------------- *)
(** Generic helpers *)

Definition t2c_P (Σ : gctx) (e e' : expr) : Prop :=
  (forall l T, ty Σ ∅ e l T -> ty Σ ∅ e' l T) /\ (oty Σ ∅ e -> oty Σ ∅ e').

Ltac t2c_vac :=
  match goal with Ho : oty _ _ _ |- _ => exfalso; exact (inv_oty_not_term_shape _ _ _ Ho) end.

Lemma t2c_conv_open_arg Σ a s s' :
  gctx_wf Σ -> body a -> pared Σ s s' -> conv Σ (open s' a) (open s a).
Proof.
  intros Hwf Hb Hp. apply pr_conv_sym; [exact Hwf|].
  apply pr_conv_open_arg; [exact Hwf|exact Hb|]. apply pr_conv_pared; auto.
Qed.

Lemma t2c_pared_ty Σ e e' l T :
  gctx_wf Σ -> ty Σ ∅ e l T -> step Σ e e' -> pared Σ e e'.
Proof.
  intros Hwf H Hst. eapply pr_step_pared; eauto.
  exact (proj1 (t1_ty_lc _ _ _ _ _ H)).
Qed.

Lemma t2c_step_gvar Σ X e' :
  step Σ (EGVar X) e' -> exists T e, Σ !! X = Some (DFun T e).
Proof.
  intros H. remember (EGVar X) as g eqn:Hg.
  destruct H; try discriminate.
  - injection Hg; intros; subst; eauto.
  - match goal with Hc : lectx _ |- _ => inversion Hc; subst; discriminate end.
  - match goal with Hc : ectx _ |- _ => inversion Hc; subst; discriminate end.
Qed.

(** ---------------------------------------------------------------- *)
(** Contexts in type position *)

Lemma t2c_ctx_prod1 Σ τ2 τ1 τ1' :
  t2c_P Σ τ1 τ1' -> t2c_P Σ (EProd τ1 τ2) (EProd τ1' τ2).
Proof.
  intros [_ IH]. split.
  - intros l T H. exfalso. exact (inv_not_prod _ _ _ _ _ _ H).
  - intros Ho. destruct (inv_oty_prod _ _ _ _ Ho) as [H1 H2]. apply oty_prod; auto.
Qed.

Lemma t2c_ctx_prod2 Σ ω1 τ2 τ2' :
  t2c_P Σ τ2 τ2' -> t2c_P Σ (EProd ω1 τ2) (EProd ω1 τ2').
Proof.
  intros [_ IH]. split.
  - intros l T H. exfalso. exact (inv_not_prod _ _ _ _ _ _ H).
  - intros Ho. destruct (inv_oty_prod _ _ _ _ Ho) as [H1 H2]. apply oty_prod; auto.
Qed.

Lemma t2c_ctx_osum1 Σ τ2 τ1 τ1' :
  t2c_P Σ τ1 τ1' -> t2c_P Σ (ESum true τ1 τ2) (ESum true τ1' τ2).
Proof.
  intros [_ IH]. split.
  - intros l T H. exfalso. exact (inv_not_sum _ _ _ _ _ _ _ H).
  - intros Ho. destruct (inv_oty_sum _ _ _ _ _ Ho) as (_ & H1 & H2). apply oty_osum; auto.
Qed.

Lemma t2c_ctx_osum2 Σ ω1 τ2 τ2' :
  t2c_P Σ τ2 τ2' -> t2c_P Σ (ESum true ω1 τ2) (ESum true ω1 τ2').
Proof.
  intros [_ IH]. split.
  - intros l T H. exfalso. exact (inv_not_sum _ _ _ _ _ _ _ H).
  - intros Ho. destruct (inv_oty_sum _ _ _ _ _ Ho) as (_ & H1 & H2). apply oty_osum; auto.
Qed.

(** ---------------------------------------------------------------- *)
(** Application *)

Lemma t2c_ctx_app1 Σ v2 e e' :
  gctx_wf Σ -> step Σ e e' -> t2c_P Σ e e' -> t2c_P Σ (EApp e v2) (EApp e' v2).
Proof.
  intros Hwf Hst [IH _]. split.
  - intros l T H.
    destruct (inv_app _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_app _ _ _ _ _ _ _ _ (IH _ _ H1) H2) Hc HT Hle).
  - intros Ho. destruct (inv_oty_oadt _ _ _ _ Ho) as (X & τ & bd & -> & HX & _).
    destruct (t2c_step_gvar _ _ _ Hst) as (T & e0 & HT). congruence.
Qed.

Lemma t2c_ctx_app2 Σ e1 e2 e2' :
  gctx_wf Σ -> step Σ e2 e2' -> t2c_P Σ e2 e2' -> t2c_P Σ (EApp e1 e2) (EApp e1 e2').
Proof.
  intros Hwf Hst [IH _]. split.
  - intros l T H.
    destruct (inv_app _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hc & HT & Hle).
    assert (Hp := t2c_pared_ty _ _ _ _ _ Hwf H2 Hst).
    assert (Hb : body τ1).
    { pose proof (proj2 (t1_ty_lc _ _ _ _ _ H1)) as Hl. inversion Hl; subst. eexists; eauto. }
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_app _ _ _ _ _ _ _ _ H1 (IH _ _ H2))
              (pr_conv_trans _ _ _ _ Hwf (t2c_conv_open_arg _ _ _ _ Hwf Hb Hp) Hc) HT Hle).
  - intros Ho. destruct (inv_oty_oadt _ _ _ _ Ho) as (X & τ & bd & -> & HX & H2).
    eapply oty_oadt; [exact HX | apply IH; exact H2].
Qed.

(** ---------------------------------------------------------------- *)
(** Let *)

Lemma t2c_ctx_let Σ e2 e1 e1' :
  gctx_wf Σ -> step Σ e1 e1' -> t2c_P Σ e1 e1' -> t2c_P Σ (ELet e1 e2) (ELet e1' e2).
Proof.
  intros Hwf Hst [IH _]. split.
  - intros l T H.
    destruct (inv_let _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ1 & τ2 & L & H1 & Hb & Hc & HT & Hle).
    assert (Hp := t2c_pared_ty _ _ _ _ _ Hwf H1 Hst).
    assert (Hbd : body τ2).
    { exists L. intros x Hx. exact (proj2 (t1_ty_lc _ _ _ _ _ (Hb x Hx))). }
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_let _ _ l1 l2 (l1 ⊔ l2) _ _ _ _ L (IH _ _ H1) Hb eq_refl)
              (pr_conv_trans _ _ _ _ Hwf (t2c_conv_open_arg _ _ _ _ Hwf Hbd Hp) Hc) HT Hle).
  - intros Ho. destruct (inv_oty_let _ _ _ _ Ho) as (τ & L & H1 & Hb).
    eapply oty_let; [apply IH; exact H1 | exact Hb].
Qed.

(** ---------------------------------------------------------------- *)
(** Sec *)

Lemma t2c_ctx_sec Σ e e' :
  gctx_wf Σ -> t2c_P Σ e e' -> t2c_P Σ (ESec e) (ESec e').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H. destruct (inv_sec _ _ _ _ _ Hwf H) as (l' & H1 & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_sec _ _ _ _ (IH _ _ H1)) Hc HT Hle).
  - intros Ho. t2c_vac.
Qed.

(** ---------------------------------------------------------------- *)
(** Public if *)

Lemma t2c_ctx_if Σ e1 e2 e0 e0' :
  gctx_wf Σ -> step Σ e0 e0' -> t2c_P Σ e0 e0' ->
  t2c_P Σ (EIte false e0 e1 e2) (EIte false e0' e1 e2).
Proof.
  intros Hwf Hst [IH _]. split.
  - intros l T H.
    destruct (inv_if _ _ _ _ _ _ _ Hwf H) as
      [(l1 & l2 & τ & H0 & H1 & H2 & Hlc & Hc & HT & Hle)
      |(l0 & l1 & l2 & τ & H0 & H1 & H2 & Hc & HT & Hle)].
    + assert (Hp := t2c_pared_ty _ _ _ _ _ Hwf H0 Hst).
      pose proof (proj1 (t1_ty_lc _ _ _ _ _ H0)) as Hlc0.
      assert (Hb : body τ) by (eapply t2c_body_of_lc_open; eauto).
      pose proof (IH _ _ H0) as H0'.
      pose proof (proj1 (t1_ty_lc _ _ _ _ _ H0')) as Hlc0'.
      refine (inv_conv_up _ _ _ _ _ _ _
                (ty_if _ _ l1 l2 (l1 ⊔ l2) _ _ _ _ H0' H1 H2 (lc_open_body _ _ Hb Hlc0') eq_refl)
                (pr_conv_trans _ _ _ _ Hwf (t2c_conv_open_arg _ _ _ _ Hwf Hb Hp) Hc) HT Hle).
    + refine (inv_conv_up _ _ _ _ _ _ _
                (ty_if_nodep _ _ l0 l1 l2 (l0 ⊔ l1 ⊔ l2) _ _ _ _ (IH _ _ H0) H1 H2 eq_refl) Hc HT Hle).
  - intros Ho. destruct (inv_oty_if _ _ _ _ _ _ Ho) as (_ & H0 & H1 & H2).
    eapply oty_if; [apply IH; exact H0|exact H1|exact H2].
Qed.

(** ---------------------------------------------------------------- *)
(** Oblivious if *)

Lemma t2c_ctx_oif1 Σ e1 e2 e0 e0' :
  gctx_wf Σ -> t2c_P Σ e0 e0' -> t2c_P Σ (EIte true e0 e1 e2) (EIte true e0' e1 e2).
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_oif _ _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ & H0 & H1 & H2 & Hlc & Hc & HT & Hl).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_oif _ _ l1 l2 _ _ _ _ (IH _ _ H0) H1 H2 Hlc) Hc HT
              (eq_ind_r (fun l => true ⊑ l) (inv_le_refl true) Hl)).
  - intros Ho. destruct (inv_oty_if _ _ _ _ _ _ Ho) as (Hl & _). discriminate.
Qed.

Lemma t2c_ctx_oif2 Σ v0 e2 e1 e1' :
  gctx_wf Σ -> t2c_P Σ e1 e1' -> t2c_P Σ (EIte true v0 e1 e2) (EIte true v0 e1' e2).
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_oif _ _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ & H0 & H1 & H2 & Hlc & Hc & HT & Hl).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_oif _ _ l1 l2 _ _ _ _ H0 (IH _ _ H1) H2 Hlc) Hc HT
              (eq_ind_r (fun l => true ⊑ l) (inv_le_refl true) Hl)).
  - intros Ho. destruct (inv_oty_if _ _ _ _ _ _ Ho) as (Hl & _). discriminate.
Qed.

Lemma t2c_ctx_oif3 Σ v0 v1 e2 e2' :
  gctx_wf Σ -> t2c_P Σ e2 e2' -> t2c_P Σ (EIte true v0 v1 e2) (EIte true v0 v1 e2').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_oif _ _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ & H0 & H1 & H2 & Hlc & Hc & HT & Hl).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_oif _ _ l1 l2 _ _ _ _ H0 H1 (IH _ _ H2) Hlc) Hc HT
              (eq_ind_r (fun l => true ⊑ l) (inv_le_refl true) Hl)).
  - intros Ho. destruct (inv_oty_if _ _ _ _ _ _ Ho) as (Hl & _). discriminate.
Qed.

(** ---------------------------------------------------------------- *)
(** Pairs, projections *)

Lemma t2c_ctx_pair1 Σ e2 e1 e1' :
  gctx_wf Σ -> t2c_P Σ e1 e1' -> t2c_P Σ (EPair e1 e2) (EPair e1' e2).
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_pair _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_pair _ _ l1 l2 (l1 ⊔ l2) _ _ _ _ (IH _ _ H1) H2 eq_refl) Hc HT Hle).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_pair2 Σ v1 e2 e2' :
  gctx_wf Σ -> t2c_P Σ e2 e2' -> t2c_P Σ (EPair v1 e2) (EPair v1 e2').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_pair _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ1 & τ2 & H1 & H2 & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_pair _ _ l1 l2 (l1 ⊔ l2) _ _ _ _ H1 (IH _ _ H2) eq_refl) Hc HT Hle).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_proj Σ b e e' :
  gctx_wf Σ -> t2c_P Σ e e' -> t2c_P Σ (EProj b e) (EProj b e').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_proj _ _ _ _ _ _ Hwf H) as (l' & τ1 & τ2 & H1 & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_proj _ _ _ _ _ _ _ (IH _ _ H1)) Hc HT Hle).
  - intros Ho. t2c_vac.
Qed.

(** ---------------------------------------------------------------- *)
(** Injections *)

Lemma t2c_ctx_inj Σ b τ e e' :
  gctx_wf Σ -> t2c_P Σ e e' -> t2c_P Σ (EInj false b τ e) (EInj false b τ e').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_inj _ _ _ _ _ _ _ Hwf H) as (l' & τ1 & τ2 & -> & H1 & Hlc & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_inj _ _ _ _ _ _ _ (IH _ _ H1) Hlc) Hc HT Hle).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_oinj1 Σ b e τ τ' :
  gctx_wf Σ -> step Σ τ τ' -> t2c_P Σ τ τ' ->
  t2c_P Σ (EInj true b τ e) (EInj true b τ' e).
Proof.
  intros Hwf Hst [_ IH]. split.
  - intros l T H.
    destruct (inv_oinj _ _ _ _ _ _ _ Hwf H) as (τ1 & τ2 & -> & He & Ho & Hc & HT).
    pose proof (t1_oty_lc _ _ _ Ho) as Hlc.
    pose proof (pr_step_pared _ _ _ Hwf Hlc Hst) as Hp.
    pose proof (IH Ho) as Ho'.
    pose proof (t1_oty_lc _ _ _ Ho') as Hlc'.
    destruct (pr_rtc_sum _ _ _ _ _ Hwf (rtc_once _ _ Hp)) as (τ1' & τ2' & -> & R1 & R2).
    assert (Hc1 := pr_conv_rtc _ _ _ Hwf R1).
    assert (Hc2 := pr_conv_rtc _ _ _ Hwf R2).
    inversion Hlc; subst. inversion Hlc'; subst.
    assert (Hcb : conv Σ (if b then τ1 else τ2) (if b then τ1' else τ2')).
    { destruct b; assumption. }
    assert (Hlcb : lc (if b then τ1' else τ2')) by (destruct b; assumption).
    assert (He' := inv_conv_up _ _ _ _ _ _ _ He Hcb Hlcb (inv_le_refl false)).
    assert (Hcs : conv Σ (ESum true τ1' τ2') (ESum true τ1 τ2)).
    { apply pr_conv_sym; [exact Hwf|]. apply pr_conv_sum; auto. }
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_oinj _ _ _ _ _ _ He' Ho')
              (pr_conv_trans _ _ _ _ Hwf Hcs Hc) HT (inv_false_le _)).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_oinj2 Σ b τ e e' :
  gctx_wf Σ -> t2c_P Σ e e' -> t2c_P Σ (EInj true b τ e) (EInj true b τ e').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_oinj _ _ _ _ _ _ _ Hwf H) as (τ1 & τ2 & -> & He & Ho & Hc & HT).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_oinj _ _ _ _ _ _ (IH _ _ He) Ho) Hc HT (inv_false_le _)).
  - intros Ho. t2c_vac.
Qed.

(** ---------------------------------------------------------------- *)
(** Case *)

Lemma t2c_ctx_case Σ e1 e2 e0 e0' :
  gctx_wf Σ -> step Σ e0 e0' -> t2c_P Σ e0 e0' ->
  t2c_P Σ (ECase false e0 e1 e2) (ECase false e0' e1 e2).
Proof.
  intros Hwf Hst [IH _]. split.
  - intros l T H.
    destruct (inv_case _ _ _ _ _ _ _ Hwf H) as
      [(l1 & l2 & τ1 & τ2 & τ & L1 & L2 & H0 & B1 & B2 & Hlc & Hc & HT & Hle)
      |(l0 & l1 & l2 & τ1 & τ2 & τ & L1 & L2 & H0 & B1 & B2 & Hlc & Hc & HT & Hle)].
    + assert (Hp := t2c_pared_ty _ _ _ _ _ Hwf H0 Hst).
      pose proof (proj1 (t1_ty_lc _ _ _ _ _ H0)) as Hlc0.
      assert (Hb : body τ) by (eapply t2c_body_of_lc_open; eauto).
      pose proof (IH _ _ H0) as H0'.
      pose proof (proj1 (t1_ty_lc _ _ _ _ _ H0')) as Hlc0'.
      refine (inv_conv_up _ _ _ _ _ _ _
                (ty_case _ _ l1 l2 (l1 ⊔ l2) _ _ _ _ _ _ L1 L2 H0' B1 B2 (lc_open_body _ _ Hb Hlc0') eq_refl)
                (pr_conv_trans _ _ _ _ Hwf (t2c_conv_open_arg _ _ _ _ Hwf Hb Hp) Hc) HT Hle).
    + refine (inv_conv_up _ _ _ _ _ _ _
                (ty_case_nodep _ _ l0 l1 l2 (l0 ⊔ l1 ⊔ l2) _ _ _ _ _ _ L1 L2 (IH _ _ H0) B1 B2 Hlc eq_refl)
                Hc HT Hle).
  - intros Ho. destruct (inv_oty_case _ _ _ _ _ _ Ho) as (_ & τ1 & τ2 & L1 & L2 & H0 & B1 & B2).
    eapply oty_case; [apply IH; exact H0 | exact B1 | exact B2].
Qed.

Lemma t2c_ctx_ocase Σ e1 e2 e0 e0' :
  gctx_wf Σ -> t2c_P Σ e0 e0' ->
  t2c_P Σ (ECase true e0 e1 e2) (ECase true e0' e1 e2).
Proof.
  intros Hwf [IH _]. split.
  - intros l T H.
    destruct (inv_ocase _ _ _ _ _ _ _ Hwf H) as (l1 & l2 & τ1 & τ2 & τ & L1 & L2 & H0 & B1 & B2 & Hlc & Hc & HT & Hl).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_ocase _ _ l1 l2 _ _ _ _ _ _ L1 L2 (IH _ _ H0) B1 B2 Hlc) Hc HT
              (eq_ind_r (fun l => true ⊑ l) (inv_le_refl true) Hl)).
  - intros Ho. destruct (inv_oty_case _ _ _ _ _ _ Ho) as (Hl & _). discriminate.
Qed.

(** ---------------------------------------------------------------- *)
(** Fold / unfold / tape / mux *)

Lemma t2c_ctx_fold Σ X e e' :
  gctx_wf Σ -> t2c_P Σ e e' -> t2c_P Σ (EFold X e) (EFold X e').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H. destruct (inv_fold _ _ _ _ _ _ Hwf H) as (l' & τ & HX & H1 & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_fold _ _ _ _ _ _ HX (IH _ _ H1)) Hc HT Hle).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_unfold Σ X e e' :
  gctx_wf Σ -> t2c_P Σ e e' -> t2c_P Σ (EUnfold X e) (EUnfold X e').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H. destruct (inv_unfold _ _ _ _ _ _ Hwf H) as (l' & τ & HX & Hlc & H1 & Hc & HT & Hle).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_unfold _ _ _ _ _ _ HX Hlc (IH _ _ H1)) Hc HT Hle).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_tape Σ e e' :
  gctx_wf Σ -> t2c_P Σ e e' -> t2c_P Σ (ETape e) (ETape e').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H. destruct (inv_tape _ _ _ _ _ Hwf H) as (l' & τ & H1 & Hlc & Hob & Hc & HT).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_tape _ _ _ _ _ (IH _ _ H1) Hlc Hob) Hc HT (inv_false_le _)).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_mux1 Σ e1 e2 e0 e0' :
  gctx_wf Σ -> t2c_P Σ e0 e0' -> t2c_P Σ (EMux e0 e1 e2) (EMux e0' e1 e2).
Proof.
  intros Hwf [IH _]. split.
  - intros l T H. destruct (inv_mux _ _ _ _ _ _ _ Hwf H) as (τ & H0 & H1 & H2 & Hlc & Hob & Hc & HT).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_mux _ _ _ _ _ _ (IH _ _ H0) H1 H2 Hlc Hob) Hc HT (inv_false_le _)).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_mux2 Σ v0 e2 e1 e1' :
  gctx_wf Σ -> t2c_P Σ e1 e1' -> t2c_P Σ (EMux v0 e1 e2) (EMux v0 e1' e2).
Proof.
  intros Hwf [IH _]. split.
  - intros l T H. destruct (inv_mux _ _ _ _ _ _ _ Hwf H) as (τ & H0 & H1 & H2 & Hlc & Hob & Hc & HT).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_mux _ _ _ _ _ _ H0 (IH _ _ H1) H2 Hlc Hob) Hc HT (inv_false_le _)).
  - intros Ho. t2c_vac.
Qed.

Lemma t2c_ctx_mux3 Σ v0 v1 e2 e2' :
  gctx_wf Σ -> t2c_P Σ e2 e2' -> t2c_P Σ (EMux v0 v1 e2) (EMux v0 v1 e2').
Proof.
  intros Hwf [IH _]. split.
  - intros l T H. destruct (inv_mux _ _ _ _ _ _ _ Hwf H) as (τ & H0 & H1 & H2 & Hlc & Hob & Hc & HT).
    refine (inv_conv_up _ _ _ _ _ _ _ (ty_mux _ _ _ _ _ _ H0 H1 (IH _ _ H2) Hlc Hob) Hc HT (inv_false_le _)).
  - intros Ho. t2c_vac.
Qed.

(** ---------------------------------------------------------------- *)
(** The [oty] half for [SOIf]: the redex context is never an [oty] shape *)

Lemma t2c_oif_not_oty Σ ℇ b v1 v2 :
  gctx_wf Σ -> lectx ℇ -> oty Σ ∅ (ℇ (EIte true (EBoxedLit b) v1 v2)) -> False.
Proof.
  intros Hwf H Ho. inversion H; subst; cbv beta in Ho.
  - destruct (inv_oty_oadt _ _ _ _ Ho) as (X & τ & bd & Hc & _). discriminate.
  - t2c_vac.
  - destruct (inv_oty_if _ _ _ _ _ _ Ho) as (_ & H0 & _).
    destruct (inv_oif _ _ _ _ _ _ _ Hwf H0) as (l1 & l2 & τ & _ & _ & _ & _ & _ & _ & Hl).
    discriminate.
  - t2c_vac.
  - destruct (inv_oty_case _ _ _ _ _ _ Ho) as (_ & τ1 & τ2 & L1 & L2 & H0 & _).
    destruct (inv_oif _ _ _ _ _ _ _ Hwf H0) as (l1 & l2 & τ & _ & _ & _ & _ & _ & _ & Hl).
    discriminate.
  - t2c_vac.
Qed.

(** ---------------------------------------------------------------- *)
(** Preservation *)

Lemma t2c_pres Σ e e' :
  gctx_wf Σ -> gctx_ty Σ -> step Σ e e' -> t2c_P Σ e e'.
Proof.
  intros Hwf Hty Hst. induction Hst.
  - (* SApp *)
    split.
    + intros ll TT Ht. eapply red_app; eauto.
    + intros Ho. destruct (inv_oty_oadt _ _ _ _ Ho) as (X & τ0 & bd & Hc & _). discriminate.
  - (* SLet *)
    split.
    + intros ll TT Ht. eapply red_let; eauto.
    + intros Ho. eapply red_oty_let; eauto.
  - (* SIf *)
    split.
    + intros ll TT Ht. eapply red_if; eauto.
    + intros Ho. eapply red_oty_if; eauto.
  - (* SCase *)
    split.
    + intros ll TT Ht. eapply red_case; eauto.
    + intros Ho. eapply red_oty_case; eauto.
  - (* SProj *)
    split.
    + intros ll TT Ht. eapply red_proj; eauto.
    + intros Ho. t2c_vac.
  - (* SUnfold *)
    split.
    + intros ll TT Ht. eapply red_unfold; eauto.
    + intros Ho. t2c_vac.
  - (* SFun *)
    split.
    + intros ll TT Ht. eapply red_fun; eauto.
    + intros Ho. t2c_vac.
  - (* SOADT *)
    split.
    + intros ll TT Ht. exfalso. eapply red_oadt_not_ty; eauto.
    + intros Ho. eapply red_oty_oadt; eauto.
  - (* SSec *)
    split.
    + intros ll TT Ht. eapply red_sec; eauto.
    + intros Ho. t2c_vac.
  - (* SOInj *)
    split.
    + intros ll TT Ht. eapply red_oinj; eauto.
    + intros Ho. t2c_vac.
  - (* SMux *)
    split.
    + intros ll TT Ht. eapply red_mux; eauto.
    + intros Ho. t2c_vac.
  - (* SOCase *)
    split.
    + intros ll TT Ht. eapply red_ocase; eauto.
    + intros Ho. destruct (inv_oty_case _ _ _ _ _ _ Ho) as (Hl & _). discriminate.
  - (* STapeOIf *)
    split.
    + intros ll TT Ht. eapply red_tape_oif; eauto.
    + intros Ho. t2c_vac.
  - (* STapePair *)
    split.
    + intros ll TT Ht. eapply red_tape_pair; eauto.
    + intros Ho. t2c_vac.
  - (* STapeUnitV *)
    split.
    + intros ll TT Ht. eapply red_tape_unit; eauto.
    + intros Ho. t2c_vac.
  - (* STapeBoxedLit *)
    split.
    + intros ll TT Ht. eapply red_tape_boxed_lit; eauto.
    + intros Ho. t2c_vac.
  - (* STapeBoxedInj *)
    split.
    + intros ll TT Ht. eapply red_tape_boxed_inj; eauto.
    + intros Ho. t2c_vac.
  - (* SOIf *)
    split.
    + intros ll TT Ht. eapply red_oif; eauto.
    + intros Ho. exfalso. eapply t2c_oif_not_oty; eauto.
  - (* SCtx *)
    match goal with Hc : ectx _ |- _ => inversion Hc; subst; cbv beta end.
    + eapply t2c_ctx_prod1; eauto.
    + eapply t2c_ctx_prod2; eauto.
    + eapply t2c_ctx_osum1; eauto.
    + eapply t2c_ctx_osum2; eauto.
    + eapply t2c_ctx_app1; eauto.
    + eapply t2c_ctx_app2; eauto.
    + eapply t2c_ctx_let; eauto.
    + eapply t2c_ctx_sec; eauto.
    + eapply t2c_ctx_if; eauto.
    + eapply t2c_ctx_oif1; eauto.
    + eapply t2c_ctx_oif2; eauto.
    + eapply t2c_ctx_oif3; eauto.
    + eapply t2c_ctx_pair1; eauto.
    + eapply t2c_ctx_pair2; eauto.
    + eapply t2c_ctx_proj; eauto.
    + eapply t2c_ctx_inj; eauto.
    + eapply t2c_ctx_oinj1; eauto.
    + eapply t2c_ctx_oinj2; eauto.
    + eapply t2c_ctx_case; eauto.
    + eapply t2c_ctx_ocase; eauto.
    + eapply t2c_ctx_fold; eauto.
    + eapply t2c_ctx_unfold; eauto.
    + eapply t2c_ctx_tape; eauto.
    + eapply t2c_ctx_mux1; eauto.
    + eapply t2c_ctx_mux2; eauto.
    + eapply t2c_ctx_mux3; eauto.
Qed.

Lemma ok_step Σ e e' :
  gctx_wf Σ -> gctx_ty Σ -> ok Σ e -> Σ ⊨ e -->! e' -> ok Σ e'.
Proof.
  intros Hwf Hty Hok Hst. destruct (t2c_pres _ _ _ Hwf Hty Hst) as [H1 H2].
  destruct Hok as [(l & T & H) | H].
  - left. eexists _, _. apply H1. exact H.
  - right. apply H2. exact H.
Qed.
(* ======== Lockstep ======== *)


(** ---------- ≈ is an equivalence ---------- *)

Lemma ls_refl e : e ≈ e.
Proof. induction e; constructor; auto. Qed.

Lemma ls_sym e e' : e ≈ e' -> e' ≈ e.
Proof. intros H; induction H; constructor; auto. Qed.

Lemma ls_trans e1 e2 e3 : e1 ≈ e2 -> e2 ≈ e3 -> e1 ≈ e3.
Proof.
  intros H; revert e3; induction H; intros e3 H3; inversion H3; subst;
    constructor; eauto.
Qed.

Lemma ls_open_ e e' : e ≈ e' -> forall k v v', v ≈ v' -> open_ k v e ≈ open_ k v' e'.
Proof.
  intros H; induction H; intros j v v' Hv; simpl; try constructor; eauto using ls_refl.
  destruct (decide (j = k)); [assumption | constructor].
Qed.

Lemma ls_open e e' v v' : e ≈ e' -> v ≈ v' -> open v e ≈ open v' e'.
Proof. intros; apply ls_open_; auto. Qed.

Lemma ls_ite b e1 e1' e2 e2' :
  e1 ≈ e1' -> e2 ≈ e2' -> (if b then e1 else e2) ≈ (if b then e1' else e2').
Proof. destruct b; auto. Qed.

(** ---------- ovalty ---------- *)


Lemma ls_ovalty_otval v ω : ovalty v ω -> otval ω.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor; auto.
  - destruct b; simpl in *; constructor; auto.
Qed.

Lemma ls_ovalty_oval v ω : ovalty v ω -> oval v.
Proof.
  induction 1.
  - constructor.
  - constructor.
  - constructor; auto.
  - apply OVBoxedInj; auto.
    pose proof (ls_ovalty_otval _ _ H).
    destruct b; simpl in *; constructor; auto.
Qed.

Lemma ls_ovalty_unique v v' ω : ovalty v ω -> ovalty v' ω -> v ≈ v'.
Proof.
  intros H; revert v'; induction H; intros v' H'; inversion H'; subst; constructor; auto.
Qed.

Lemma ls_bwf_boxed b τ v : bwf (EBoxedInj b τ v) -> otval τ /\ oval (EBoxedInj b τ v).
Proof.
  simpl; intros H; split.
  - eapply ls_ovalty_otval; eauto.
  - eapply ls_ovalty_oval; eauto.
Qed.

Lemma ls_oval_inv_boxed b τ v : oval (EBoxedInj b τ v) -> otval τ /\ oval v.
Proof. intros H; inversion H; auto. Qed.

(** ---------- transfers ---------- *)

Lemma ls_oval_wval v : oval v -> wval v.
Proof. induction 1; constructor; auto. Qed.

Lemma ls_woval_wval v : woval v -> wval v.
Proof. induction 1; try constructor; auto. Qed.

Lemma ls_otval_eq ω ω' : otval ω -> ω ≈ ω' -> ω' = ω.
Proof. intros H; revert ω'; induction H; intros ω' H'; inversion H'; subst; f_equal; auto. Qed.

Lemma ls_otval_tr ω ω' : otval ω -> ω ≈ ω' -> otval ω'.
Proof. intros H H'; rewrite (ls_otval_eq _ _ H H'); auto. Qed.

Ltac ls_boxlit :=
  repeat match goal with H : EBoxedLit _ ≈ _ |- _ => inversion H; subst; clear H end.

Lemma ls_oval_tr v v' : oval v -> v ≈ v' -> bwf v' -> oval v'.
Proof.
  intros H; revert v'; induction H; intros v' H' Hb; inversion H'; subst; simpl in Hb;
    try (decompose [and] Hb; constructor; eauto; fail).
  eapply ls_bwf_boxed; simpl; eauto.
Qed.
Lemma ls_wval_tr v v' : wval v -> v ≈ v' -> bwf v' -> wval v'.
Proof.
  intros H; revert v'; induction H; intros v' H' Hb; inversion H'; subst; simpl in Hb;
    try (decompose [and] Hb; constructor; eauto; fail).
  all: first
    [ (apply ls_bwf_boxed in Hb as [Hb1 Hb2]; apply ls_oval_wval in Hb2; exact Hb2)
    | (ls_boxlit; decompose [and] Hb; constructor; eauto) ].
Qed.

Lemma ls_woval_tr v v' : woval v -> v ≈ v' -> bwf v' -> woval v'.
Proof.
  intros H; revert v'; induction H; intros v' H' Hb; inversion H'; subst; simpl in Hb;
    try (decompose [and] Hb; constructor; eauto; fail).
  all: first
    [ (apply ls_bwf_boxed in Hb as [Hb1 Hb2]; inversion Hb2; subst; constructor; auto)
    | (ls_boxlit; decompose [and] Hb; constructor; eauto) ].
Qed.

(** ---------- values do not step ---------- *)

Ltac ls_beta := try (cbv beta in *).

Ltac ls_ce :=
  repeat match goal with
    | H : ectx _ |- _ => inversion H; subst; clear H; ls_beta; try discriminate
    | H : lectx _ |- _ => inversion H; subst; clear H; ls_beta; try discriminate
    end.

Ltac ls_eqs :=
  repeat match goal with
    | E : @eq expr _ _ |- _ => inversion E; subst; clear E
    end.

Section nostep.
Context (Σ : gctx).

Lemma ls_boxedlit_nostep b e' : ~ step Σ (EBoxedLit b) e'.
Proof.
  intros H; inversion H; subst; ls_ce.
Qed.

Lemma ls_wval_nostep e : wval e -> forall e', ~ step Σ e e'.
Proof.
  induction 1; intros e' Hs; inversion Hs; subst; ls_ce; ls_eqs;
    try (exfalso; eapply ls_boxedlit_nostep; eassumption); firstorder eauto.
Qed.

Lemma ls_otval_nostep e : otval e -> forall e', ~ step Σ e e'.
Proof.
  induction 1; intros e' Hs; inversion Hs; subst; ls_ce; ls_eqs;
    firstorder eauto using ls_boxedlit_nostep.
Qed.

End nostep.

Lemma ls_oval_nostep Σ e : oval e -> forall e', ~ step Σ e e'.
Proof. intros; apply ls_wval_nostep; apply ls_oval_wval; auto. Qed.

Lemma ls_woval_nostep Σ e : woval e -> forall e', ~ step Σ e e'.
Proof. intros; apply ls_wval_nostep; apply ls_woval_wval; auto. Qed.

(** ---------- decomposing contexts under ≈ ---------- *)

Ltac ls_wvtr :=
  match goal with |- wval ?v' =>
    match goal with Hq : ?v ≈ v' |- _ =>
      exact (ls_wval_tr v v' ltac:(assumption) Hq ltac:(assumption)) end end.

Ltac ls_ottr :=
  match goal with |- otval ?v' =>
    match goal with Hq : ?v ≈ v' |- _ =>
      exact (ls_otval_tr v v' ltac:(assumption) Hq) end end.

Ltac ls_dc :=
  refine (conj _ (conj eq_refl _));
  [ constructor; try ls_wvtr; try ls_ottr
  | refine (conj _ (conj _ _));
    [ assumption | assumption
    | intros p q Hxy; cbv beta; constructor; auto using ls_refl ] ].

Lemma ls_ectx_dec ℇ e e2 : ectx ℇ -> ℇ e ≈ e2 -> bwf e2 ->
  exists ℇ' h, ectx ℇ' /\ e2 = ℇ' h /\ e ≈ h /\ bwf h /\
    forall p q, p ≈ q -> ℇ p ≈ ℇ' q.
Proof.
  intros Hc H Hb. inversion Hc; subst; cbv beta in H; inversion H; subst; simpl in Hb;
    repeat match goal with Hh : _ /\ _ |- _ => destruct Hh end.
  - eexists (fun a => EProd a _), _; ls_dc.
  - eexists (fun a => EProd _ a), _; ls_dc.
  - eexists (fun a => ESum true a _), _; ls_dc.
  - eexists (fun a => ESum true _ a), _; ls_dc.
  - eexists (fun a => EApp a _), _; ls_dc.
  - eexists (fun a => EApp _ a), _; ls_dc.
  - eexists (fun a => ELet a _), _; ls_dc.
  - eexists (fun a => ESec a), _; ls_dc.
  - eexists (fun a => EIte false a _ _), _; ls_dc.
  - eexists (fun a => EIte true a _ _), _; ls_dc.
  - eexists (fun a => EIte true _ a _), _; ls_dc.
  - eexists (fun a => EIte true _ _ a), _; ls_dc.
  - eexists (fun a => EPair a _), _; ls_dc.
  - eexists (fun a => EPair _ a), _; ls_dc.
  - eexists (fun a => EProj _ a), _; ls_dc.
  - eexists (fun a => EInj false _ _ a), _; ls_dc.
  - eexists (fun a => EInj true _ a _), _; ls_dc.
  - eexists (fun a => EInj true _ _ a), _; ls_dc.
  - eexists (fun a => ECase false a _ _), _; ls_dc.
  - eexists (fun a => ECase true a _ _), _; ls_dc.
  - eexists (fun a => EFold _ a), _; ls_dc.
  - eexists (fun a => EUnfold _ a), _; ls_dc.
  - eexists (fun a => ETape a), _; ls_dc.
  - eexists (fun a => EMux a _ _), _; ls_dc.
  - eexists (fun a => EMux _ a _), _; ls_dc.
  - eexists (fun a => EMux _ _ a), _; ls_dc.
Qed.

Lemma ls_lectx_dec ℇ e e2 : lectx ℇ -> ℇ e ≈ e2 -> bwf e2 ->
  exists ℇ' h, lectx ℇ' /\ e2 = ℇ' h /\ e ≈ h /\ bwf h /\
    forall p q, p ≈ q -> ℇ p ≈ ℇ' q.
Proof.
  intros Hc H Hb. inversion Hc; subst; cbv beta in H; inversion H; subst; simpl in Hb;
    repeat match goal with Hh : _ /\ _ |- _ => destruct Hh end.
  all: [> eexists (fun a => EApp a _), _ | eexists (fun a => ESec a), _
        | eexists (fun a => EIte false a _ _), _ | eexists (fun a => EProj _ a), _
        | eexists (fun a => ECase false a _ _), _ | eexists (fun a => EUnfold _ a), _ ].
  all: ls_dc.
Qed.

Lemma ls_lectx_ectx ℇ : lectx ℇ -> ectx ℇ.
Proof. intros H; inversion H; subst; constructor; auto. Qed.

(** ---------- determinism up to ≈ ---------- *)

Ltac ls_wv :=
  solve [ repeat first [ eassumption | apply ls_oval_wval; eassumption
                       | apply ls_woval_wval; eassumption
                       | (eapply ls_ovalty_otval; eassumption) | constructor ] ].

Ltac ls_contra :=
  match goal with
  | Hs : step ?Σ ?x _ |- _ =>
    first [ exfalso; exact (ls_wval_nostep Σ x ltac:(ls_wv) _ Hs)
          | exfalso; exact (ls_otval_nostep Σ x ltac:(solve [eassumption | constructor; eassumption]) _ Hs) ]
  end.

Ltac ls_sigma :=
  repeat match goal with
  | H1 : ?m !! ?k = Some ?a, H2 : ?m !! ?k = Some ?b |- _ =>
    assert (a = b) as Eab by congruence; clear H2; inversion Eab; subst; clear Eab
  end.

Ltac ls_gvar :=
  match goal with
  | Hs : step ?Σ (EGVar _) _ |- _ => inversion Hs; subst; ls_ce; ls_eqs; ls_sigma
  end.

Ltac ls_uniq :=
  repeat match goal with
  | H1 : ovalty ?a ?w, H2 : ovalty ?a' ?w |- _ =>
    lazymatch goal with
    | _ : a ≈ a' |- _ => fail
    | _ => pose proof (ls_ovalty_unique _ _ _ H1 H2)
    end
  end.

Ltac ls_fin :=
  cbv beta;
  repeat first [ assumption | apply ls_refl | apply ls_ite | apply ls_open | constructor ].

Section det.
Context (Σ : gctx).

Lemma ls_det e e1 : step Σ e e1 -> forall e2, step Σ e e2 -> e1 ≈ e2.
Proof.
  induction 1; intros z0 H2; inversion H2; subst; ls_ce; ls_eqs; ls_sigma;
    try ls_contra; try ls_gvar; ls_uniq.
  all: try match goal with
       | IH : forall zz, step _ ?x zz -> _, Hs : step _ ?x ?y |- _ => specialize (IH _ Hs)
       end.
  all: ls_fin.
Qed.

End det.

(** ---------- one-step simulation ---------- *)

Ltac ls_inv :=
  repeat match goal with
    | H : ?a ≈ _ |- _ =>
      tryif is_var a then fail else
      (tryif (match a with ?f _ => is_var f end) then fail else (inversion H; subst; clear H))
    end.

Ltac ls_bw H :=
  simpl in H;
  repeat match goal with Hh : _ /\ _ |- _ => destruct Hh end.

Ltac ls_wovtr :=
  match goal with |- woval ?v' =>
    match goal with Hq : ?v ≈ v' |- _ =>
      exact (ls_woval_tr v v' ltac:(assumption) Hq ltac:(assumption)) end end.

Ltac ls_ovtr :=
  match goal with |- oval ?v' =>
    match goal with Hq : ?v ≈ v' |- _ =>
      exact (ls_oval_tr v v' ltac:(assumption) Hq ltac:(assumption)) end end.

Ltac ls_side := first [ eassumption | ls_wvtr | ls_wovtr | ls_ovtr | ls_ottr ].

Ltac ls_oteq :=
  repeat match goal with
    | Ho : otval ?w, Hq : ?w ≈ ?w' |- _ =>
      let E := fresh "E" in
      assert (E : w' = w) by (apply ls_otval_eq; assumption); subst w'; clear Hq
    end.

Ltac ls_base c := eexists; split; [ eapply c; ls_side | ls_fin ].

Lemma ls_sim Σ : gctx_wf Σ -> gctx_ty Σ -> forall e1 e1', step Σ e1 e1' ->
  forall e2, e1 ≈ e2 -> bwf e2 -> ok Σ e1 -> exists e2', step Σ e2 e2' /\ e1' ≈ e2'.
Proof.
  intros Hwf Hty e1 e1' Hs. induction Hs; intros z0 H12 Hb Hok; ls_inv; ls_bw Hb.
  - ls_base SApp.
  - ls_base SLet.
  - ls_base SIf.
  - ls_base SCase.
  - ls_base SProj.
  - ls_base SUnfold.
  - ls_base SFun.
  - ls_base SOADT.
  - ls_base SSec.
  - (* SOInj *) ls_oteq. ls_base SOInj.
  - (* SMux *)
    pose proof (ok_mux _ _ _ _ Hwf Hty Hok ltac:(assumption) ltac:(assumption)) as Hv.
    eexists; split; [ apply SMux; ls_side | ].
    destruct b, b'; simpl; eauto using ls_trans, ls_sym.
  - (* SOCase *) pose proof (ok_bwf _ _ Hok) as Hb1; ls_bw Hb1.
    pose proof (ls_ovalty_oval _ _ H2) as Ho2; inversion Ho2; subst.
    inversion H2; subst. inversion H5; subst.
    eexists; split; [ eapply SOCase; eassumption | ].
    destruct b, b'; simpl in *; ls_uniq; ls_fin.
  - ls_base STapeOIf.
  - ls_base STapePair.
  - ls_base STapeUnitV.
  - ls_base STapeBoxedLit.
  - (* STapeBoxedInj *)
    pose proof (ls_ovalty_oval _ _ Hb) as Ho; inversion Ho; subst.
    ls_base STapeBoxedInj.
  - (* SOIf *)
    destruct (ls_lectx_dec _ _ _ H H12 Hb) as (ℇ' & h & Hl' & -> & Hh & Hbh & Hmono).
    inversion Hh; subst; clear Hh. ls_inv. ls_bw Hbh.
    eexists; split; [ eapply SOIf; [ exact Hl' | ls_side | ls_side ] | ].
    constructor; [ constructor | apply Hmono; assumption | apply Hmono; assumption ].
  - (* SCtx *)
    destruct (ls_ectx_dec _ _ _ H H12 Hb) as (ℇ' & h & Hc' & -> & Hh & Hbh & Hmono).
    destruct (IHHs h Hh Hbh (ok_ectx _ _ _ Hwf Hty H (ex_intro _ _ Hs) Hok)) as (h' & Hs' & Hh').
    exists (ℇ' h'); split; [ eapply SCtx; eauto | apply Hmono; assumption ].
Qed.

(** ---------- iteration ---------- *)

Lemma ls_nsteps Σ : gctx_wf Σ -> gctx_ty Σ -> forall n e1 e1',
  nsteps (step Σ) n e1 e1' ->
  forall e2, e1 ≈ e2 -> ok Σ e1 -> ok Σ e2 ->
  (exists e2', nsteps (step Σ) n e2 e2') /\
  (forall e2', nsteps (step Σ) n e2 e2' -> e1' ≈ e2').
Proof.
  intros Hwf Hty n e1 e1' Hn.
  induction Hn as [x | n x y z Hxy Hn IH]; intros e2 H12 Hok1 Hok2.
  - split; [ eexists; constructor | intros e2' H; inversion H; subst; assumption ].
  - destruct (ls_sim _ Hwf Hty _ _ Hxy e2 H12 (ok_bwf _ _ Hok2) Hok1)
      as (ya & Hya & Hyya).
    pose proof (ok_step _ _ _ Hwf Hty Hok1 Hxy) as Hoky.
    pose proof (ok_step _ _ _ Hwf Hty Hok2 Hya) as Hokya.
    destruct (IH ya Hyya Hoky Hokya) as ((z' & Hz') & _).
    split.
    + exists z'. econstructor; eauto.
    + intros e2' H. inversion H as [|n' x' y0 z0 Hs0 Hn0]; subst.
      pose proof (ls_det _ _ _ Hya _ Hs0) as Hd.
      pose proof (ok_step _ _ _ Hwf Hty Hok2 Hs0) as Hok0.
      destruct (IH y0 (ls_trans _ _ _ Hyya Hd) Hoky Hok0) as (_ & Hf).
      apply Hf; assumption.
Qed.

Lemma ls_core Σ e1 e2 :
  gctx_wf Σ -> gctx_ty Σ -> ok Σ e1 -> ok Σ e2 -> e1 ≈ e2 ->
  trace_indistinguishable Σ e1 e2.
Proof.
  intros Hwf Hty Hok1 Hok2 H12 n e1' Hn.
  exact (ls_nsteps Σ Hwf Hty n e1 e1' Hn e2 H12 Hok1 Hok2).
Qed.


Theorem obliviousness Σ e1 e2 τ1 τ2 :
  Σ; e1 ▷ τ1 ->
  Σ; e2 ▷ τ2 ->
  e1 ≈ e2 ->
  trace_indistinguishable Σ e1 e2.
Proof.
  intros H1 H2 H12.
  destruct (ty_init _ _ _ H1) as (Hwf & Hty & Hok1).
  destruct (ty_init _ _ _ H2) as (_ & _ & Hok2).
  eapply ls_core; eauto.
Qed.
