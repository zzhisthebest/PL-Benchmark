From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.syntax.

From oadt Require Import lang_oadt.semantics.

From oadt Require Import lang_oadt.typing.

Import syntax.notations.

Import semantics.notations.

Import typing.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Coercion EFVar : atom >-> expr.

(** * Locally nameless infrastructure *)

Fixpoint fv (e : expr) : aset :=
  match e with
  | EFVar x => {[x]}
  | EPi _ τ1 τ2 | EAbs _ τ1 τ2 | EApp τ1 τ2 | ELet τ1 τ2 | EProd τ1 τ2
  | EPair τ1 τ2 | ESum _ τ1 τ2 | EInj _ _ τ1 τ2 => fv τ1 ∪ fv τ2
  | EIte _ e0 e1 e2 | ECase _ e0 e1 e2 | EMux e0 e1 e2 => fv e0 ∪ fv e1 ∪ fv e2
  | EProj _ e | EFold _ e | EUnfold _ e | ESec e | ETape e => fv e
  | _ => ∅
  end.

Fixpoint subst (x : atom) (s : expr) (e : expr) : expr :=
  match e with
  | EFVar y => if decide (x = y) then s else e
  | EPi l τ1 τ2 => EPi l (subst x s τ1) (subst x s τ2)
  | EAbs l τ e => EAbs l (subst x s τ) (subst x s e)
  | EApp e1 e2 => EApp (subst x s e1) (subst x s e2)
  | ELet e1 e2 => ELet (subst x s e1) (subst x s e2)
  | EProd e1 e2 => EProd (subst x s e1) (subst x s e2)
  | EPair e1 e2 => EPair (subst x s e1) (subst x s e2)
  | ESum l e1 e2 => ESum l (subst x s e1) (subst x s e2)
  | EInj l b e1 e2 => EInj l b (subst x s e1) (subst x s e2)
  | EIte l e0 e1 e2 => EIte l (subst x s e0) (subst x s e1) (subst x s e2)
  | ECase l e0 e1 e2 => ECase l (subst x s e0) (subst x s e1) (subst x s e2)
  | EMux e0 e1 e2 => EMux (subst x s e0) (subst x s e1) (subst x s e2)
  | EProj b e => EProj b (subst x s e)
  | EFold X e => EFold X (subst x s e)
  | EUnfold X e => EUnfold X (subst x s e)
  | ESec e => ESec (subst x s e)
  | ETape e => ETape (subst x s e)
  | _ => e
  end.

Fixpoint close_ (k : nat) (x : atom) (e : expr) : expr :=
  match e with
  | EFVar y => if decide (x = y) then EBVar k else e
  | EPi l τ1 τ2 => EPi l (close_ k x τ1) (close_ (S k) x τ2)
  | EAbs l τ e => EAbs l (close_ k x τ) (close_ (S k) x e)
  | EApp e1 e2 => EApp (close_ k x e1) (close_ k x e2)
  | ELet e1 e2 => ELet (close_ k x e1) (close_ (S k) x e2)
  | EProd e1 e2 => EProd (close_ k x e1) (close_ k x e2)
  | EPair e1 e2 => EPair (close_ k x e1) (close_ k x e2)
  | ESum l e1 e2 => ESum l (close_ k x e1) (close_ k x e2)
  | EInj l b e1 e2 => EInj l b (close_ k x e1) (close_ k x e2)
  | EIte l e0 e1 e2 => EIte l (close_ k x e0) (close_ k x e1) (close_ k x e2)
  | ECase l e0 e1 e2 => ECase l (close_ k x e0) (close_ (S k) x e1) (close_ (S k) x e2)
  | EMux e0 e1 e2 => EMux (close_ k x e0) (close_ k x e1) (close_ k x e2)
  | EProj b e => EProj b (close_ k x e)
  | EFold X e => EFold X (close_ k x e)
  | EUnfold X e => EUnfold X (close_ k x e)
  | ESec e => ESec (close_ k x e)
  | ETape e => ETape (close_ k x e)
  | _ => e
  end.

Definition tctx_fv (Γ : tctx) : aset :=
  ⋃ ((λ kv : atom * lexpr, fv kv.2.2) <$> map_to_list Γ).

Lemma tctx_fv_spec Γ z :
  z ∈ tctx_fv Γ <-> exists y l τ, Γ !! y = Some (l, τ) /\ z ∈ fv τ.
Proof.
  unfold tctx_fv. rewrite elem_of_union_list. split.
  - intros (Sx & HS & Hz). apply list_elem_of_fmap in HS as ([y [l τ]] & -> & Hin).
    apply elem_of_map_to_list in Hin. eauto.
  - intros (y & l & τ & Hl & Hz). exists (fv τ). split; auto.
    apply list_elem_of_fmap. exists (y, (l, τ)). split; auto.
    apply elem_of_map_to_list. auto.
Qed.

Lemma tctx_fv_lookup Γ y l τ :
  Γ !! y = Some (l, τ) -> fv τ ⊆ tctx_fv Γ.
Proof.
  intros H z Hz. apply tctx_fv_spec. eauto.
Qed.

Lemma tctx_fv_insert Γ y l τ :
  tctx_fv (<[y:=(l, τ)]>Γ) ⊆ fv τ ∪ tctx_fv Γ.
Proof.
  intros z Hz. apply tctx_fv_spec in Hz as (y' & l' & τ' & Hl & Hz).
  destruct (decide (y = y')); subst.
  - rewrite lookup_insert_eq in Hl. simplify_eq. set_solver.
  - rewrite lookup_insert_ne in Hl by auto.
    apply elem_of_union_r. apply tctx_fv_spec. eauto.
Qed.

(** ** Freshness tactics *)

Ltac gather_atoms_with F :=
  let rec gather V :=
    match goal with
    | H : _ |- _ =>
        let FH := constr:(F H) in
        lazymatch V with
        | context [FH] => fail
        | _ => gather (FH ∪ V)
        end
    | _ => V
    end in
  let L := gather (∅ : aset) in eval simpl in L.

Ltac gather_atoms :=
  let A := gather_atoms_with (fun s : aset => s) in
  let B := gather_atoms_with (fun x : atom => ({[x]} : aset)) in
  let C := gather_atoms_with (fun e : expr => fv e) in
  let D := gather_atoms_with (fun Γ : tctx => dom Γ ∪ tctx_fv Γ) in
  constr:(A ∪ B ∪ C ∪ D).

Ltac split_fresh :=
  repeat match goal with
  | H : _ ∉ _ ∪ _ |- _ => apply not_elem_of_union in H; destruct H
  | H : ?x ∉ {[?y]} |- _ => apply not_elem_of_singleton_1 in H
  end.

Tactic Notation "pick" "fresh" ident(x) :=
  let L := gather_atoms in
  destruct (exist_fresh L) as [x ?]; split_fresh.

Tactic Notation "pick" "fresh" ident(x) "for" constr(L) :=
  destruct (exist_fresh L) as [x ?]; split_fresh.

Ltac fsolve := split_fresh; set_solver.

(** ** Basic lemmas *)

Lemma open_lc_core e : forall i j u v,
  i <> j -> open_ j u (open_ i v e) = open_ i v e -> open_ j u e = e.
Proof.
  induction e; simpl; intros i j u v Hne H; try solve [f_equal; eauto; congruence];
    try (injection H; intros; f_equal; eauto).
  - repeat case_decide; subst; simpl in *; try case_decide; congruence.
Qed.

Lemma open_lc e k s : lc e -> open_ k s e = e.
Proof.
  intros H. revert k. induction H; intros n; simpl; f_equal; eauto;
    match goal with
    | |- open_ ?k _ ?e = ?e =>
        let x := fresh "x" in
        pick fresh x; eapply (open_lc_core e 0 k _ (EFVar x)); eauto
    end.
Qed.

Lemma subst_fresh x s e : x ∉ fv e -> subst x s e = e.
Proof.
  induction e; simpl; intros; try case_decide; subst; f_equal; eauto; set_solver.
Qed.

Lemma subst_open_distr x s u e k :
  lc s -> subst x s (open_ k u e) = open_ k (subst x s u) (subst x s e).
Proof.
  intros Hs. revert k. induction e; intros n; simpl;
    repeat (case_decide; subst; simpl); f_equal; eauto.
  - rewrite open_lc; auto.
Qed.

Lemma subst_open_comm x y s e :
  x <> y -> lc s -> subst x s (open y e) = open y (subst x s e).
Proof.
  intros. unfold open. rewrite subst_open_distr by auto. simpl.
  case_decide; congruence.
Qed.

Lemma subst_intro_ x s e k :
  x ∉ fv e -> subst x s (open_ k (EFVar x) e) = open_ k s e.
Proof.
  revert k. induction e; intros n Hx; simpl in *;
    repeat (case_decide; subst; simpl); f_equal; eauto; set_solver.
Qed.

Lemma subst_intro x s e :
  x ∉ fv e -> subst x s (open x e) = open s e.
Proof. apply subst_intro_. Qed.

Lemma subst_id x e : subst x x e = e.
Proof. induction e; simpl; try case_decide; subst; f_equal; eauto. Qed.

Lemma fv_open_sub e s k : fv (open_ k s e) ⊆ fv e ∪ fv s.
Proof.
  revert k. induction e; intros n; simpl; try case_decide; simpl;
    repeat match goal with H : forall k : nat, _ |- _ =>
      pose proof (H n) as ?; pose proof (H (S n)) as ?; clear H end;
    set_solver.
Qed.

Lemma fv_open_super e s k : fv e ⊆ fv (open_ k s e).
Proof.
  revert k. induction e; intros n; simpl; try case_decide; simpl;
    repeat match goal with H : forall k : nat, _ |- _ =>
      pose proof (H n) as ?; pose proof (H (S n)) as ?; clear H end;
    set_solver.
Qed.

Lemma fv_open_sub' e s : fv (open s e) ⊆ fv e ∪ fv s.
Proof. apply fv_open_sub. Qed.

Lemma fv_open_super' e s : fv e ⊆ fv (open s e).
Proof. apply fv_open_super. Qed.

Lemma fv_subst_sub x s e : fv (subst x s e) ⊆ (fv e ∖ {[x]}) ∪ fv s.
Proof.
  induction e; simpl; try case_decide; subst; simpl; set_solver.
Qed.

Lemma fv_subst_super x s e : fv e ∖ {[x]} ⊆ fv (subst x s e).
Proof.
  induction e; simpl; try case_decide; subst; simpl; set_solver.
Qed.

Lemma lc_subst x s e : lc e -> lc s -> lc (subst x s e).
Proof.
  intros H Hs. induction H; simpl; try case_decide; eauto using lc;
    match goal with
    | |- lc (EPi _ _ _) => apply LCPi with (L ∪ {[x]})
    | |- lc (EAbs _ _ _) => apply LCAbs with (L ∪ {[x]})
    | |- lc (ELet _ _) => apply LCLet with (L ∪ {[x]})
    | |- lc (ECase _ _ _ _) => apply LCCase with (L1 ∪ {[x]}) (L2 ∪ {[x]})
    end; auto;
    intros y ?; rewrite <- subst_open_comm by (auto; set_solver); auto with set_solver.
Qed.

Definition body (e : expr) : Prop := exists L, forall x, x ∉ L -> lc (open x e).

Lemma lc_open L e s :
  (forall x, x ∉ L -> lc (open x e)) -> lc s -> lc (open s e).
Proof.
  intros H Hs. pick fresh x for (L ∪ fv e).
  rewrite <- (subst_intro x) by auto. apply lc_subst; auto.
Qed.

Lemma lc_open_body e s : body e -> lc s -> lc (open s e).
Proof. intros [L H]. eauto using lc_open. Qed.

Lemma close_open_gen u x e : forall k,
  (forall s, open_ k s e = e) -> open_ k u (close_ k x e) = subst x u e.
Proof.
  induction e; intros n H; simpl;
    try (case_decide; subst; simpl; [| auto]);
    try solve [specialize (H EUnitV); simpl in H; case_decide; congruence];
    try case_decide; try congruence;
    f_equal;
    match goal with
    | IH : _ |- _ => eapply IH; intros s; specialize (H s); simpl in H; congruence
    end.
Qed.

Lemma close_open_lc u x e k :
  lc e -> open_ k u (close_ k x e) = subst x u e.
Proof.
  intros. apply close_open_gen. intros. apply open_lc. auto.
Qed.

Lemma open_close_var x e : lc e -> open x (close_ 0 x e) = e.
Proof.
  intros. unfold open. rewrite close_open_lc by auto. apply subst_id.
Qed.

Lemma fv_close x e k : x ∉ fv (close_ k x e).
Proof.
  revert k. induction e; intros n; simpl; try case_decide; simpl; set_solver.
Qed.

Lemma lc_body_pi l τ1 τ2 : lc (EPi l τ1 τ2) -> body τ2.
Proof. inversion 1; subst; eexists; eauto. Qed.

(* ---- B ---- *)

(** * Values *)

Lemma otval_lc ω : otval ω -> lc ω.
Proof. induction 1; eauto using lc. Qed.

Lemma oval_lc v : oval v -> lc v.
Proof. induction 1; eauto using lc. Qed.

Lemma otval_fv ω : otval ω -> fv ω ≡ ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma oval_fv v : oval v -> fv v ≡ ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma woval_fv v : woval v -> fv v ≡ ∅.
Proof. induction 1; simpl; set_solver. Qed.

Lemma woval_lc v : woval v -> lc v.
Proof. induction 1; eauto using lc. Qed.

Lemma ovalty_otval v ω : ovalty v ω -> otval ω.
Proof.
  induction 1; eauto using otval. destruct b; simpl in *; eauto using otval.
Qed.

Lemma ovalty_oval v ω : ovalty v ω -> oval v.
Proof.
  induction 1; eauto using oval.
  constructor; auto. destruct b; simpl in *; eauto using otval, ovalty_otval.
Qed.

Lemma ovalty_exists ω : otval ω -> exists v, ovalty v ω.
Proof.
  induction 1; eauto using ovalty;
    destruct IHotval1 as [v1 ?]; destruct IHotval2 as [v2 ?]; eauto using ovalty.
  exists <{ [inl<ω1 ~+ ω2> v1] }>. econstructor; simpl; eauto.
  Unshelve. all: exact true.
Qed.

Lemma subst_closed x s e : fv e ≡ ∅ -> subst x s e = e.
Proof. intros. apply subst_fresh. set_solver. Qed.

Lemma oval_woval v : oval v -> woval v.
Proof. induction 1; eauto using woval. Qed.

#[export] Hint Resolve otval_lc oval_lc woval_lc ovalty_oval ovalty_otval oval_woval : lc.

(** * Well-formed global contexts *)

Definition gdef_wf (D : gdef) : Prop :=
  match D with
  | DADT τ => lc τ /\ fv τ ≡ ∅
  | DOADT τ e => lc τ /\ fv τ ≡ ∅ /\ body e /\ fv e ≡ ∅
  | DFun (_, τ) e => lc τ /\ fv τ ≡ ∅ /\ lc e /\ fv e ≡ ∅
  end.

Definition gctx_wf (Σ : gctx) : Prop := map_Forall (fun _ D => gdef_wf D) Σ.

Lemma subst_open x s u e :
  lc s -> subst x s (open u e) = open (subst x s u) (subst x s e).
Proof. apply subst_open_distr. Qed.

Lemma subst_ite x s b e1 e2 :
  subst x s (if b then e1 else e2) = if b then subst x s e1 else subst x s e2.
Proof. destruct b; auto. Qed.

Lemma lc_ite b e1 e2 : lc e1 -> lc e2 -> lc (if b then e1 else e2).
Proof. destruct b; auto. Qed.

#[export] Hint Resolve lc_ite : lc.

Ltac split_cof :=
  repeat match goal with
  | H : forall x, x ∉ ?L -> @?A x /\ @?B x |- _ =>
      let Ha := fresh "Ha" in let Hb := fresh "Hb" in
      assert (Ha : forall x, x ∉ L -> A x) by (intros; eapply proj1, H; eauto);
      assert (Hb : forall x, x ∉ L -> B x) by (intros; eapply proj2, H; eauto);
      simpl in Ha, Hb; clear H
  end.

Ltac lc_solve :=
  repeat (try assumption;
    match goal with
    | |- lc (EPi _ _ ?e) =>
        match goal with H : forall x, x ∉ ?L -> lc (open (EFVar x) e) |- _ =>
          apply (LCPi _ _ _ L H) end
    | |- lc (EAbs _ _ ?e) =>
        match goal with H : forall x, x ∉ ?L -> lc (open (EFVar x) e) |- _ =>
          apply (LCAbs _ _ _ L H) end
    | |- lc (ELet _ ?e) =>
        match goal with H : forall x, x ∉ ?L -> lc (open (EFVar x) e) |- _ =>
          apply (LCLet _ _ L H) end
    | |- lc (ECase _ _ ?e1 ?e2) =>
        match goal with H1 : forall x, x ∉ ?L1 -> lc (open (EFVar x) e1) |- _ =>
        match goal with H2 : forall x, x ∉ ?L2 -> lc (open (EFVar x) e2) |- _ =>
          apply (LCCase _ _ _ _ L1 L2 H1 H2) end end
    | |- lc (open _ ?e) =>
        match goal with H : forall x, x ∉ ?L -> lc (open (EFVar x) e) |- _ =>
          apply (lc_open L _ _ H) end
    | |- lc (if ?b then _ else _) => destruct b
    | |- lc _ => constructor
    | |- otval (EProd _ _) => constructor
    | |- otval (ESum _ _ _) => constructor
    end); eauto with lc.

Section pared.

Context (Σ : gctx) (Hwf : gctx_wf Σ).

Lemma wf_fun x l τ e : Σ !! x = Some (DFun (l, τ) e) -> lc τ /\ fv τ ≡ ∅ /\ lc e /\ fv e ≡ ∅.
Proof. intros H. apply (map_Forall_lookup_1 _ _ _ _ Hwf H). Qed.

Lemma wf_oadt X τ e : Σ !! X = Some (DOADT τ e) -> lc τ /\ fv τ ≡ ∅ /\ body e /\ fv e ≡ ∅.
Proof. intros H. apply (map_Forall_lookup_1 _ _ _ _ Hwf H). Qed.

Lemma wf_adt X τ : Σ !! X = Some (DADT τ) -> lc τ /\ fv τ ≡ ∅.
Proof. intros H. apply (map_Forall_lookup_1 _ _ _ _ Hwf H). Qed.

Lemma pared_lc e e' : Σ ⊢ e ⇛ e' -> lc e /\ lc e'.
Proof.
  induction 1; split_cof; try destruct_and!;
    repeat match goal with
           | H : Σ !! _ = Some (DFun ?T _) |- _ => destruct T; apply wf_fun in H
           | H : Σ !! _ = Some (DOADT _ _) |- _ => apply wf_oadt in H
           end; try destruct_and!;
    split; lc_solve; eauto using lc_open_body.
Qed.

Lemma pared_lc_l e e' : Σ ⊢ e ⇛ e' -> lc e.
Proof. intros H. apply pared_lc in H. tauto. Qed.

Lemma pared_lc_r e e' : Σ ⊢ e ⇛ e' -> lc e'.
Proof. intros H. apply pared_lc in H. tauto. Qed.

Lemma pared_refl_r e e' : Σ ⊢ e ⇛ e' -> Σ ⊢ e' ⇛ e'.
Proof. intros H. apply RRefl. eapply pared_lc_r; eauto. Qed.

Lemma pared_refl_l e e' : Σ ⊢ e ⇛ e' -> Σ ⊢ e ⇛ e.
Proof. intros H. apply RRefl. eapply pared_lc_l; eauto. Qed.

Lemma otval_pared ω ω' : otval ω -> Σ ⊢ ω ⇛ ω' -> ω' = ω.
Proof.
  intros H. revert ω'. induction H; intros ω' Hp; inversion Hp; subst; auto;
    f_equal; eauto.
Qed.

Lemma oval_pared v v' : oval v -> Σ ⊢ v ⇛ v' -> v' = v.
Proof.
  intros H. revert v'. induction H; intros v' Hp; inversion Hp; subst; auto;
    f_equal; eauto.
Qed.

Lemma woval_pared v v' : woval v -> Σ ⊢ v ⇛ v' -> woval v'.
Proof.
  intros H. revert v'. induction H; intros v' Hp; inversion Hp; subst;
    eauto using woval.
  - destruct b; eauto.
  - match goal with H : Σ ⊢ <{ [_] }> ⇛ _ |- _ => inversion H; subst; clear H end.
    eauto using woval.
Qed.

Lemma closed_subst_otval x s ω : otval ω -> subst x s ω = ω.
Proof. intros. apply subst_closed, otval_fv; auto. Qed.

Lemma closed_subst_oval x s v : oval v -> subst x s v = v.
Proof. intros. apply subst_closed, oval_fv; auto. Qed.

Lemma closed_subst_woval x s v : woval v -> subst x s v = v.
Proof. intros. apply subst_closed, woval_fv; auto. Qed.

Lemma lc_pared_subst x s s' e :
  lc e -> Σ ⊢ s ⇛ s' -> pared Σ (subst x s e) (subst x s' e).
Proof.
  intros H Hs. induction H; simpl; try case_decide; eauto using pared, lc;
    match goal with
    | |- pared _ (EPi _ _ _) _ => apply RCgrPi with (L ∪ {[x]})
    | |- pared _ (EAbs _ _ _) _ => apply RCgrAbs with (L ∪ {[x]})
    | |- pared _ (ELet _ _) _ => apply RCgrLet with (L ∪ {[x]})
    | |- pared _ (ECase _ _ _ _) _ => apply RCgrCase with (L1 ∪ {[x]}) (L2 ∪ {[x]})
    end; auto;
    intros y ?; rewrite <- !subst_open_comm by (eauto using pared_lc_l, pared_lc_r; set_solver);
    auto with set_solver.
Qed.

Ltac subst_simpl :=
  repeat first
         [ rewrite subst_open by (eauto using pared_lc_l, pared_lc_r with lc)
         | rewrite subst_ite
         | rewrite closed_subst_otval by eauto with lc
         | rewrite closed_subst_oval by eauto with lc
         | rewrite closed_subst_woval by eauto with lc ].

Lemma pared_subst x s s' e e' :
  Σ ⊢ e ⇛ e' -> Σ ⊢ s ⇛ s' -> pared Σ (subst x s e) (subst x s' e').
Proof.
  intros H Hs.
  assert (lc s) by eauto using pared_lc_l.
  assert (lc s') by eauto using pared_lc_r.
  induction H; simpl; subst_simpl; simpl;
    try solve [eauto using pared, lc_pared_subst, lc_subst];
    try match goal with
    | |- context [EPi] => apply RCgrPi with (L ∪ {[x]})
    | |- context [EAbs] => first [ apply RApp with (L ∪ {[x]}) | apply RCgrAbs with (L ∪ {[x]}) ]
    | |- context [ELet] => apply RCgrLet with (L ∪ {[x]})
    | |- context [ECase] => first [ apply RCase with (L1 ∪ {[x]}) (L2 ∪ {[x]})
                                 | apply ROCase with (L1 ∪ {[x]}) (L2 ∪ {[x]})
                                 | apply ROIfCase with (L1 ∪ {[x]}) (L2 ∪ {[x]})
                                 | apply RCgrCase with (L1 ∪ {[x]}) (L2 ∪ {[x]}) ]
    | |- pared _ (ELet _ _) _ => apply RLet with (L ∪ {[x]})
    end; eauto using lc_subst;
    try (intros y ?; rewrite <- !subst_open_comm by (auto; set_solver);
         auto with set_solver).
  - (* RFun *)
    destruct T; pose proof H as Hw; apply wf_fun in Hw as (?&?&?&?).
    rewrite subst_closed by auto. eauto using pared.
  - (* ROADT *)
    pose proof H as Hw. apply wf_oadt in Hw as (?&?&?&?).
    rewrite (subst_closed x s' τ) by auto. eauto using pared.
  - (* ROCase *)
    idtac.
    rewrite (closed_subst_oval x s' v) by auto.
    rewrite (closed_subst_oval x s' v1) by eauto with lc.
    rewrite (closed_subst_oval x s' v2) by eauto with lc.
    apply ROCase with (L1 ∪ {[x]}) (L2 ∪ {[x]}); auto;
      intros y ?; rewrite <- !subst_open_comm by (auto; set_solver);
      auto with set_solver.
  - (* RTapePair *)
    rewrite !closed_subst_woval in IHpared1, IHpared2 by auto. eauto using pared.
Qed.

Lemma pared_open L e e' s s' :
  (forall x, x ∉ L -> Σ ⊢ e^x ⇛ e'^x) -> Σ ⊢ s ⇛ s' -> Σ ⊢ e^s ⇛ e'^s'.
Proof.
  intros H Hs. pick fresh x for (L ∪ fv e ∪ fv e').
  rewrite <- (subst_intro x s e), <- (subst_intro x s' e') by auto.
  apply pared_subst; auto.
Qed.

Lemma pared_open_body e s s' :
  body e -> Σ ⊢ s ⇛ s' -> Σ ⊢ e^s ⇛ e^s'.
Proof.
  intros [L H] Hs. eapply (pared_open L); eauto. intros. apply RRefl. auto.
Qed.

Lemma pared_rename x e e' :
  x ∉ fv e ∪ fv e' -> Σ ⊢ e^x ⇛ e'^x -> forall y, Σ ⊢ e^y ⇛ e'^y.
Proof.
  intros Hx H y. rewrite <- (subst_intro x y e), <- (subst_intro x y e') by set_solver.
  apply pared_subst; [exact H | apply RRefl; constructor].
Qed.

Lemma pared_cofinite_join L e1 e2 :
  (forall x, x ∉ L -> exists e3, Σ ⊢ e1^x ⇛ e3 /\ Σ ⊢ e2^x ⇛ e3) ->
  exists t L', forall x, x ∉ L' -> Σ ⊢ e1^x ⇛ t^x /\ Σ ⊢ e2^x ⇛ t^x.
Proof.
  intros H. pick fresh x for (L ∪ fv e1 ∪ fv e2).
  destruct (H x) as (e3 & Hj1 & Hj2); auto.
  assert (lc e3) by eauto using pared_lc_r.
  exists (close_ 0 x e3), ({[x]} ∪ fv e1 ∪ fv e2).
  intros y Hy. unfold open at 2 4. rewrite close_open_lc by auto.
  rewrite <- (subst_intro x y e1), <- (subst_intro x y e2) by auto.
  split; apply pared_subst; first [eassumption | apply RRefl; constructor].
Qed.

End pared.

(* ---- C2 ---- *)

Section confluence.

Context (Σ : gctx) (Hwf : gctx_wf Σ).

Ltac lc_inv :=
  repeat match goal with
         | H : lc (_ _) |- _ => inversion H; subst; clear H
         | H : lc (_ _ _) |- _ => inversion H; subst; clear H
         | H : lc (_ _ _ _) |- _ => inversion H; subst; clear H
         | H : lc (_ _ _ _ _) |- _ => inversion H; subst; clear H
         end.

Lemma pinv_abs l τ e t :
  Σ ⊢ \:{l}τ => e ⇛ t ->
  exists τ' e' L, t = <{ \:{l}τ' => e' }> /\ Σ ⊢ τ ⇛ τ' /\
             forall x, x ∉ L -> Σ ⊢ e^x ⇛ e'^x.
Proof.
  inversion 1; subst; eauto 10.
  lc_inv. repeat eexists; eauto using pared.
Qed.

Lemma pinv_pi l τ e t :
  Σ ⊢ Π:{l}τ, e ⇛ t ->
  exists τ' e' L, t = <{ Π:{l}τ', e' }> /\ Σ ⊢ τ ⇛ τ' /\
             forall x, x ∉ L -> Σ ⊢ e^x ⇛ e'^x.
Proof.
  inversion 1; subst; eauto 10.
  lc_inv. repeat eexists; eauto using pared.
Qed.

Lemma pinv_pair e1 e2 t :
  Σ ⊢ (e1, e2) ⇛ t ->
  exists e1' e2', t = <{ (e1', e2') }> /\ Σ ⊢ e1 ⇛ e1' /\ Σ ⊢ e2 ⇛ e2'.
Proof.
  inversion 1; subst; eauto 10. lc_inv. eauto 10 using pared.
Qed.

Lemma pinv_prod e1 e2 t :
  Σ ⊢ e1 * e2 ⇛ t ->
  exists e1' e2', t = <{ e1' * e2' }> /\ Σ ⊢ e1 ⇛ e1' /\ Σ ⊢ e2 ⇛ e2'.
Proof.
  inversion 1; subst; eauto 10. lc_inv. eauto 10 using pared.
Qed.

Lemma pinv_sum l e1 e2 t :
  Σ ⊢ e1 +{l} e2 ⇛ t ->
  exists e1' e2', t = <{ e1' +{l} e2' }> /\ Σ ⊢ e1 ⇛ e1' /\ Σ ⊢ e2 ⇛ e2'.
Proof.
  inversion 1; subst; eauto 10. lc_inv. eauto 10 using pared.
Qed.

Lemma pinv_fold X e t :
  Σ ⊢ fold<X> e ⇛ t ->
  exists e', t = <{ fold<X> e' }> /\ Σ ⊢ e ⇛ e'.
Proof.
  inversion 1; subst; eauto 10. lc_inv. eauto 10 using pared.
Qed.

Lemma pinv_inj b τ e t :
  Σ ⊢ inj@b<τ> e ⇛ t ->
  exists τ' e', t = <{ inj@b<τ'> e' }> /\ Σ ⊢ τ ⇛ τ' /\ Σ ⊢ e ⇛ e'.
Proof.
  inversion 1; subst; eauto 10. lc_inv. eauto 10 using pared.
Qed.

Lemma pinv_oif b e1 e2 t :
  Σ ⊢ ~if [b] then e1 else e2 ⇛ t ->
  exists e1' e2', Σ ⊢ e1 ⇛ e1' /\ Σ ⊢ e2 ⇛ e2' /\
             (t = <{ ite b e1' e2' }> \/ t = <{ ~if [b] then e1' else e2' }>).
Proof.
  inversion 1; subst; eauto 10.
  - match goal with H : Σ ⊢ <{ [_] }> ⇛ _ |- _ => inversion H; subst end.
    eauto 10.
  - lc_inv. eauto 10 using pared.
Qed.

Lemma pinv_atom e t :
  Σ ⊢ e ⇛ t ->
  match e with
  | EBVar _ | EFVar _ | EUnitT | EBool _ | EUnitV | ELit _ | EBoxedLit _ | EBoxedInj _ _ _ => t = e
  | _ => True
  end.
Proof. inversion 1; subst; try destruct t; auto. Qed.

Lemma pinv_gvar X t :
  Σ ⊢ gvar X ⇛ t -> (forall T e, Σ !! X <> Some (DFun T e)) -> t = <{ gvar X }>.
Proof. inversion 1; subst; intros; auto. exfalso; eapply H0; eauto. Qed.

Lemma RIf_t e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ if true then e1 else e2 ⇛ e1'.
Proof. intros. eapply (RIf _ true); eauto. Qed.
Lemma RIf_f e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ if false then e1 else e2 ⇛ e2'.
Proof. intros. eapply (RIf _ false); eauto. Qed.
Lemma ROIf_t e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ ~if [true] then e1 else e2 ⇛ e1'.
Proof. intros. eapply (ROIf _ true); eauto. Qed.
Lemma ROIf_f e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ ~if [false] then e1 else e2 ⇛ e2'.
Proof. intros. eapply (ROIf _ false); eauto. Qed.
Lemma RMux_t e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ mux [true] e1 e2 ⇛ e1'.
Proof. intros. eapply (RMux _ true); eauto. Qed.
Lemma RMux_f e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ mux [false] e1 e2 ⇛ e2'.
Proof. intros. eapply (RMux _ false); eauto. Qed.
Lemma RProj_t e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ π@true (e1, e2) ⇛ e1'.
Proof. intros. eapply (RProj _ true); eauto. Qed.
Lemma RProj_f e1 e2 e1' e2' : Σ ⊢ e1 ⇛ e1' -> Σ ⊢ e2 ⇛ e2' -> Σ ⊢ π@false (e1, e2) ⇛ e2'.
Proof. intros. eapply (RProj _ false); eauto. Qed.
Lemma RCase_t τ e0 e1 e2 e0' e1' e2' L1 L2 :
  Σ ⊢ e0 ⇛ e0' ->
  (forall x, x ∉ L1 -> Σ ⊢ e1^x ⇛ e1'^x) ->
  (forall x, x ∉ L2 -> Σ ⊢ e2^x ⇛ e2'^x) ->
  lc τ -> Σ ⊢ case inj@true<τ> e0 of e1 | e2 ⇛ e1'^e0'.
Proof. intros. eapply (RCase _ true); eauto. Qed.
Lemma RCase_f τ e0 e1 e2 e0' e1' e2' L1 L2 :
  Σ ⊢ e0 ⇛ e0' ->
  (forall x, x ∉ L1 -> Σ ⊢ e1^x ⇛ e1'^x) ->
  (forall x, x ∉ L2 -> Σ ⊢ e2^x ⇛ e2'^x) ->
  lc τ -> Σ ⊢ case inj@false<τ> e0 of e1 | e2 ⇛ e2'^e0'.
Proof. intros. eapply (RCase _ false); eauto. Qed.
Lemma ROCase_t ω1 ω2 v v1 v2 e1 e2 e1' e2' L1 L2 :
  oval v -> ovalty v1 ω1 -> ovalty v2 ω2 ->
  (forall x, x ∉ L1 -> Σ ⊢ e1^x ⇛ e1'^x) ->
  (forall x, x ∉ L2 -> Σ ⊢ e2^x ⇛ e2'^x) ->
  Σ ⊢ ~case [inj@true<ω1 ~+ ω2> v] of e1 | e2 ⇛ ~if [true] then e1'^v else e2'^v2.
Proof. intros. eapply (ROCase _ true); eauto. Qed.
Lemma ROCase_f ω1 ω2 v v1 v2 e1 e2 e1' e2' L1 L2 :
  oval v -> ovalty v1 ω1 -> ovalty v2 ω2 ->
  (forall x, x ∉ L1 -> Σ ⊢ e1^x ⇛ e1'^x) ->
  (forall x, x ∉ L2 -> Σ ⊢ e2^x ⇛ e2'^x) ->
  Σ ⊢ ~case [inj@false<ω1 ~+ ω2> v] of e1 | e2 ⇛ ~if [false] then e1'^v1 else e2'^v.
Proof. intros. eapply (ROCase _ false); eauto. Qed.

Lemma wf_oadt_body X τ e : Σ !! X = Some (DOADT τ e) -> body e.
Proof. intros H. apply (wf_oadt Σ Hwf) in H. tauto. Qed.
Lemma wf_fun_lc X l τ e : Σ !! X = Some (DFun (l, τ) e) -> lc e.
Proof. intros H. apply (wf_fun Σ Hwf) in H. tauto. Qed.

End confluence.

Ltac plc := solve [lc_solve].

#[export] Hint Resolve RIf_t RIf_f ROIf_t ROIf_f RMux_t RMux_f RProj_t RProj_f
  RCase_t RCase_f ROCase_t ROCase_f pared_open pared_open_body
  wf_oadt_body wf_fun_lc : pj.
#[export] Hint Resolve RApp RFun ROADT RLet RProj RFold RIf RCase RMux RSec ROInj ROIf ROCase
  ROIfApp ROIfSec ROIfIf ROIfProj ROIfCase ROIfUnfold RTapeOIf RTapePair RTapeUnitV
  RTapeBoxedLit RTapeBoxedInj RCgrPi RCgrAbs RCgrApp RCgrLet RCgrSec RCgrIf RCgrProd
  RCgrPair RCgrProj RCgrSum RCgrInj RCgrCase RCgrFold RCgrUnfold RCgrMux RCgrTape : pj.
#[export] Hint Extern 4 (pared _ _ _) => apply RRefl; plc : pj.
#[export] Hint Extern 1 (lc _) => plc : pj.
#[export] Hint Extern 1 (woval _) => eapply woval_pared; [assumption | eassumption | eassumption] : pj.

Section confluence2.
Context (Σ : gctx) (Hwf : gctx_wf Σ).

Ltac woval_prop :=
  repeat match goal with
  | H : woval ?a, H' : Σ ⊢ ?a ⇛ ?b |- _ =>
      assert_fails (assert (woval b) by assumption);
      assert (woval b) by exact (woval_pared _ _ _ H H')
  end.

Ltac add_lc :=
  repeat match goal with
  | H : pared _ ?a ?b |- _ =>
      assert_fails (assert (lc a) by assumption);
      assert (lc a) by exact (pared_lc_l _ Hwf _ _ H)
  | H : pared _ ?a ?b |- _ =>
      assert_fails (assert (lc b) by assumption);
      assert (lc b) by exact (pared_lc_r _ Hwf _ _ H)
  | H : forall x, x ∉ ?L -> pared _ (open (EFVar x) ?a) (open (EFVar x) ?b) |- _ =>
      assert_fails (assert (forall x, x ∉ L -> lc (open (EFVar x) a)) by assumption);
      assert (forall x, x ∉ L -> lc (open (EFVar x) a))
        by (intros; eapply (pared_lc_l _ Hwf); eauto)
  | H : forall x, x ∉ ?L -> pared _ (open (EFVar x) ?a) (open (EFVar x) ?b) |- _ =>
      assert_fails (assert (forall x, x ∉ L -> lc (open (EFVar x) b)) by assumption);
      assert (forall x, x ∉ L -> lc (open (EFVar x) b))
        by (intros; eapply (pared_lc_r _ Hwf); eauto)
  end.

Definition joinable e1 e2 := exists e3, Σ ⊢ e1 ⇛ e3 /\ Σ ⊢ e2 ⇛ e3.

Fixpoint esize (e : expr) : nat :=
  match e with
  | EPi _ τ1 τ2 | EAbs _ τ1 τ2 | EApp τ1 τ2 | ELet τ1 τ2 | EProd τ1 τ2
  | EPair τ1 τ2 | ESum _ τ1 τ2 | EInj _ _ τ1 τ2 => S (esize τ1 + esize τ2)
  | EIte _ e0 e1 e2 | ECase _ e0 e1 e2 | EMux e0 e1 e2 => S (esize e0 + esize e1 + esize e2)
  | EProj _ e | EFold _ e | EUnfold _ e | ESec e | ETape e => S (esize e)
  | _ => 1
  end.

Lemma esize_open_var e x k : esize (open_ k (EFVar x) e) = esize e.
Proof.
  revert k. induction e; intros n; simpl; try case_decide; simpl; auto.
Qed.

Lemma esize_open_var' e x : esize (open x e) = esize e.
Proof. apply esize_open_var. Qed.

Ltac pinv1 H :=
  lazymatch type of H with
  | Σ ⊢ \:{_}_ => _ ⇛ _ =>
      apply pinv_abs in H; destruct H as (?&?&?&?&?&?); simplify_eq
  | Σ ⊢ Π:{_}_, _ ⇛ _ =>
      apply pinv_pi in H; destruct H as (?&?&?&?&?&?); simplify_eq
  | Σ ⊢ (_, _) ⇛ _ =>
      apply pinv_pair in H; destruct H as (?&?&?&?&?); simplify_eq
  | Σ ⊢ _ * _ ⇛ _ =>
      apply pinv_prod in H; destruct H as (?&?&?&?&?); simplify_eq
  | Σ ⊢ _ +{_} _ ⇛ _ =>
      apply pinv_sum in H; destruct H as (?&?&?&?&?); simplify_eq
  | Σ ⊢ fold<_> _ ⇛ _ =>
      apply pinv_fold in H; destruct H as (?&?&?); simplify_eq
  | Σ ⊢ inj@_<_> _ ⇛ _ =>
      apply pinv_inj in H; destruct H as (?&?&?&?&?); simplify_eq
  | Σ ⊢ ~if [_] then _ else _ ⇛ _ =>
      apply pinv_oif in H; destruct H as (?&?&?&?&[?|?]); simplify_eq
  | Σ ⊢ ?e ⇛ ?t =>
      lazymatch e with
      | EUnitT => idtac | EBool _ => idtac | EUnitV => idtac
      | ELit _ => idtac | EBoxedLit _ => idtac | EBoxedInj _ _ _ => idtac
      end;
      apply pinv_atom in H; simpl in H; simplify_eq
  end.

Ltac pinv :=
  repeat match goal with
  | H : Σ ⊢ _ ⇛ _ |- _ => pinv1 H
  | H : Σ ⊢ gvar ?X ⇛ _, H' : Σ !! ?X = Some (DOADT _ _) |- _ =>
      apply pinv_gvar in H; [subst | intros ? ? ?; congruence]
  | H : Σ ⊢ gvar ?X ⇛ _, H' : Σ !! ?X = Some (DADT _) |- _ =>
      apply pinv_gvar in H; [subst | intros ? ? ?; congruence]
  | H : otval ?ω, H' : Σ ⊢ ?ω ⇛ _ |- _ => apply otval_pared in H'; [subst | exact H]
  | H : oval ?v, H' : Σ ⊢ ?v ⇛ _ |- _ => apply oval_pared in H'; [subst | exact H]
  | H1 : Σ !! ?x = Some ?D1, H2 : Σ !! ?x = Some ?D2 |- _ =>
      rewrite H1 in H2; simplify_eq
  end.

Ltac use_IH IH :=
  repeat match goal with
  | H1 : Σ ⊢ ?a ⇛ ?b1, H2 : Σ ⊢ ?a ⇛ ?b2 |- _ =>
      let e3 := fresh "e3" in
      destruct (IH a ltac:(simpl in *; lia) _ _ H1 H2) as (e3 & ? & ?); clear H1 H2
  | H1 : forall x, x ∉ ?L1 -> pared _ (open (EFVar x) ?a) (open (EFVar x) ?b1),
    H2 : forall x, x ∉ ?L2 -> pared _ (open (EFVar x) ?a) (open (EFVar x) ?b2) |- _ =>
      let t := fresh "t" in let L'' := fresh "L" in
      destruct (pared_cofinite_join Σ Hwf (L1 ∪ L2) b1 b2
                  (fun x Hx => IH (open (EFVar x) a)
                                 ltac:(rewrite esize_open_var'; simpl in *; lia) _ _
                                 (H1 x ltac:(set_solver)) (H2 x ltac:(set_solver))))
        as (t & L'' & ?); clear H1 H2; split_cof
  end.

Lemma pared_diamond_aux n :
  forall e, esize e < n -> forall e1 e2, Σ ⊢ e ⇛ e1 -> Σ ⊢ e ⇛ e2 -> joinable e1 e2.
Proof.
  unfold joinable.
  induction n; intros e Hsz e1 e2 H1 H2; [lia|].
  inversion H1; subst;
    try solve [ exists e2; split; [exact H2 | eapply pared_refl_r; eauto] ];
    inversion H2; subst;
    try solve [ match goal with |- exists e3, Σ ⊢ ?r ⇛ e3 /\ _ =>
                exists r; split; [apply RRefl; eapply pared_lc_r; eauto | exact H1] end ];
    clear H1 H2; simpl in Hsz; pinv; woval_prop; use_IH IHn; add_lc.
  all: repeat match goal with |- context [if ?b then _ else _] => destruct b end; simpl in *.
  all: try timeout 30 (solve [eauto 6 with pj lc]).
  all: try timeout 30 (solve [eexists; split; [eapply RCgrIf | ]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [ | eapply RCgrIf]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RCgrIf | eapply ROCase_t]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RCgrIf | eapply ROCase_f]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply ROCase_t | eapply RCgrIf]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply ROCase_f | eapply RCgrIf]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply ROIf_t | eapply ROIf_t]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply ROIf_f | eapply ROIf_f]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RCgrPair | eapply RTapePair]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RTapePair | eapply RCgrPair]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RCgrMux | eapply RTapeOIf]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RTapeOIf | eapply RCgrMux]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply pared_open_body | eapply pared_open_body]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RCgrPair | eapply RCgrPair]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split; [eapply RCgrMux | eapply RCgrMux]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split;
    [eapply RCgrIf; [| eapply RCgrCase | eapply RCgrCase] | eapply RCgrIf; [| eapply RCgrCase | eapply RCgrCase]];
    eauto with pj]).
  all: try timeout 30 (solve [eexists; split;
    [eapply RCgrIf; [| eapply RCgrCase | eapply RCgrCase] | eapply ROIfCase]; eauto with pj]).
  all: try timeout 30 (solve [eexists; split;
    [eapply ROIfCase | eapply RCgrIf; [| eapply RCgrCase | eapply RCgrCase]]; eauto with pj]).
  all: try (match goal with H : Σ !! _ = Some (DFun ?T _) |- _ => destruct T end;
            eexists; split; apply RRefl; eauto with pj).
  Unshelve. all: exact String.EmptyString.
Qed.

End confluence2.

(* ---- D ---- *)

Section equiv.

Context (Σ : gctx) (Hwf : gctx_wf Σ).

Lemma pared_diamond e e1 e2 :
  Σ ⊢ e ⇛ e1 -> Σ ⊢ e ⇛ e2 -> exists e3, Σ ⊢ e1 ⇛ e3 /\ Σ ⊢ e2 ⇛ e3.
Proof. intros. eapply (pared_diamond_aux Σ Hwf (S (esize e))); eauto. Qed.

Lemma pared_strip e e1 e2 :
  Σ ⊢ e ⇛ e1 -> Σ ⊢ e ⇛* e2 -> exists e3, Σ ⊢ e1 ⇛* e3 /\ Σ ⊢ e2 ⇛ e3.
Proof.
  intros H1 H2. revert e1 H1. induction H2; intros e1 H1.
  - exists e1. split; [apply rtc_refl | auto].
  - destruct (pared_diamond _ _ _ H1 H) as (e4 & ? & ?).
    destruct (IHrtc _ H3) as (e5 & ? & ?).
    exists e5. split; auto. eapply rtc_l; eauto.
Qed.

Lemma pared_confluent e e1 e2 :
  Σ ⊢ e ⇛* e1 -> Σ ⊢ e ⇛* e2 -> exists e3, Σ ⊢ e1 ⇛* e3 /\ Σ ⊢ e2 ⇛* e3.
Proof.
  intros H1. revert e2. induction H1 as [|x y z Hxy Hyz IH]; intros e2 H2.
  - exists e2. split; auto. apply rtc_refl.
  - destruct (pared_strip _ _ _ Hxy H2) as (e4 & Hy4 & H24).
    destruct (IH _ Hy4) as (e5 & ? & ?).
    exists e5. split; auto. eapply rtc_l; eauto.
Qed.

Lemma pared_equiv_join e1 e2 :
  Σ ⊢ e1 ≡ e2 <-> exists c, Σ ⊢ e1 ⇛* c /\ Σ ⊢ e2 ⇛* c.
Proof.
  split.
  - induction 1.
    + exists e. split; apply rtc_refl.
    + destruct IHpared_equiv as (c & ? & ?). exists c. split; auto. eapply rtc_l; eauto.
    + destruct IHpared_equiv as (c & ? & ?). exists c. split; auto. eapply rtc_l; eauto.
  - intros (c & H1 & H2).
    assert (Σ ⊢ c ≡ e2). {
      clear H1. induction H2. apply QRRefl. eapply QRRedR; eauto. }
    clear H2. induction H1; auto. eapply QRRedL; eauto.
Qed.

Lemma pared_equiv_refl e : Σ ⊢ e ≡ e.
Proof. apply QRRefl. Qed.

Lemma pared_equiv_sym e1 e2 : Σ ⊢ e1 ≡ e2 -> Σ ⊢ e2 ≡ e1.
Proof.
  rewrite !pared_equiv_join. intros (c & ? & ?). eauto.
Qed.

Lemma pared_equiv_trans e1 e2 e3 : Σ ⊢ e1 ≡ e2 -> Σ ⊢ e2 ≡ e3 -> Σ ⊢ e1 ≡ e3.
Proof.
  rewrite !pared_equiv_join. intros (c1 & ? & ?) (c2 & ? & ?).
  destruct (pared_confluent e2 c1 c2) as (c & ? & ?); auto.
  exists c. split; etrans; eauto.
Qed.

Lemma pared_equiv_pared e1 e2 : Σ ⊢ e1 ⇛ e2 -> Σ ⊢ e1 ≡ e2.
Proof. intros. eapply QRRedL; eauto. apply QRRefl. Qed.

Lemma pared_equiv_pared_r e1 e2 : Σ ⊢ e1 ⇛ e2 -> Σ ⊢ e2 ≡ e1.
Proof. intros. apply pared_equiv_sym, pared_equiv_pared. auto. Qed.

Lemma pared_equiv_rtc e1 e2 : Σ ⊢ e1 ⇛* e2 -> Σ ⊢ e1 ≡ e2.
Proof. intros. apply pared_equiv_join. exists e2. split; auto. apply rtc_refl. Qed.

Lemma rtc_pared_subst x s e e' :
  lc s -> Σ ⊢ e ⇛* e' -> rtc (pared Σ) (subst x s e) (subst x s e').
Proof.
  induction 2. apply rtc_refl. eapply rtc_l; eauto.
  apply pared_subst; first [assumption | apply RRefl; assumption].
Qed.

Lemma pared_equiv_subst x s e e' :
  lc s -> Σ ⊢ e ≡ e' -> pared_equiv Σ (subst x s e) (subst x s e').
Proof.
  rewrite !pared_equiv_join. intros ? (c & ? & ?).
  exists (subst x s c). split; apply rtc_pared_subst; auto.
Qed.

Lemma rtc_pared_open_body e s s' :
  body e -> Σ ⊢ s ⇛* s' -> rtc (pared Σ) (open s e) (open s' e).
Proof.
  induction 2. apply rtc_refl. eapply rtc_l; eauto. apply pared_open_body; auto.
Qed.

Lemma pared_equiv_open_body e s s' :
  body e -> Σ ⊢ s ≡ s' -> Σ ⊢ e^s ≡ e^s'.
Proof.
  rewrite !pared_equiv_join. intros ? (c & ? & ?).
  exists (open c e). split; apply rtc_pared_open_body; auto.
Qed.

Lemma pared_equiv_open L e e' s :
  (forall x, x ∉ L -> Σ ⊢ e^x ≡ e'^x) -> lc s -> Σ ⊢ e^s ≡ e'^s.
Proof.
  intros H Hs. pick fresh x for (L ∪ fv e ∪ fv e').
  rewrite <- (subst_intro x s e), <- (subst_intro x s e') by auto.
  apply pared_equiv_subst; auto.
Qed.

(** Rigid heads *)

Definition rhead (e : expr) : option expr :=
  match e with
  | EUnitT => Some EUnitT
  | EBool l => Some (EBool l)
  | EPi l _ _ => Some (EPi l EUnitT EUnitT)
  | EProd _ _ => Some (EProd EUnitT EUnitT)
  | ESum l _ _ => Some (ESum l EUnitT EUnitT)
  | _ => None
  end.

Lemma rhead_pared e e' h : rhead e = Some h -> Σ ⊢ e ⇛ e' -> rhead e' = Some h.
Proof. intros H1 H2. destruct H2; simpl in *; try congruence. Qed.

Lemma rhead_rtc e e' h : rhead e = Some h -> Σ ⊢ e ⇛* e' -> rhead e' = Some h.
Proof. intros H1 H2. induction H2; eauto using rhead_pared. Qed.

Lemma rhead_equiv e1 e2 h1 h2 :
  rhead e1 = Some h1 -> rhead e2 = Some h2 -> Σ ⊢ e1 ≡ e2 -> h1 = h2.
Proof.
  intros ? ? H. apply pared_equiv_join in H as (c & ? & ?).
  assert (rhead c = Some h1) by eauto using rhead_rtc.
  assert (rhead c = Some h2) by eauto using rhead_rtc.
  congruence.
Qed.

Lemma rtc_pi l τ1 τ2 t :
  Σ ⊢ Π:{l}τ1, τ2 ⇛* t ->
  exists τ1' τ2' L, t = <{ Π:{l}τ1', τ2' }> /\ Σ ⊢ τ1 ⇛* τ1' /\
              forall x, x ∉ L -> Σ ⊢ τ2^x ⇛* τ2'^x.
Proof.
  intros H. remember <{ Π:{l}τ1, τ2 }> as e. revert τ1 τ2 Heqe.
  induction H; intros; subst.
  - eexists _, _, ∅. repeat split; intros; apply rtc_refl.
  - apply pinv_pi in H as (τ1' & τ2' & L & -> & ? & ?).
    edestruct IHrtc as (a & b & L' & -> & ? & ?); eauto.
    exists a, b, (L ∪ L'). repeat split; eauto using rtc_l.
    intros. eapply rtc_l; eauto with set_solver.
Qed.

Lemma rtc_prod τ1 τ2 t :
  Σ ⊢ τ1 * τ2 ⇛* t ->
  exists τ1' τ2', t = <{ τ1' * τ2' }> /\ Σ ⊢ τ1 ⇛* τ1' /\ Σ ⊢ τ2 ⇛* τ2'.
Proof.
  intros H. remember <{ τ1 * τ2 }> as e. revert τ1 τ2 Heqe.
  induction H; intros; subst.
  - eauto 10 using rtc_refl.
  - apply pinv_prod in H as (τ1' & τ2' & -> & ? & ?).
    edestruct IHrtc as (a & b & -> & ? & ?); eauto.
    exists a, b. repeat split; eauto using rtc_l.
Qed.

Lemma rtc_sum l τ1 τ2 t :
  Σ ⊢ τ1 +{l} τ2 ⇛* t ->
  exists τ1' τ2', t = <{ τ1' +{l} τ2' }> /\ Σ ⊢ τ1 ⇛* τ1' /\ Σ ⊢ τ2 ⇛* τ2'.
Proof.
  intros H. remember <{ τ1 +{l} τ2 }> as e. revert τ1 τ2 Heqe.
  induction H; intros; subst.
  - eauto 10 using rtc_refl.
  - apply pinv_sum in H as (τ1' & τ2' & -> & ? & ?).
    edestruct IHrtc as (a & b & -> & ? & ?); eauto.
    exists a, b. repeat split; eauto using rtc_l.
Qed.

Lemma pi_equiv_inv l1 l2 τ1 τ2 τ1' τ2' :
  Σ ⊢ Π:{l1}τ1, τ2 ≡ Π:{l2}τ1', τ2' ->
  l1 = l2 /\ Σ ⊢ τ1 ≡ τ1' /\ exists L, forall x, x ∉ L -> Σ ⊢ τ2^x ≡ τ2'^x.
Proof.
  rewrite pared_equiv_join. intros (c & H1 & H2).
  apply rtc_pi in H1 as (a1 & b1 & L1 & -> & ? & ?).
  apply rtc_pi in H2 as (a2 & b2 & L2 & ? & ? & ?). simplify_eq.
  repeat split; auto.
  - apply pared_equiv_join. eexists; split; eassumption.
  - exists (L1 ∪ L2). intros. apply pared_equiv_join. exists (open x b2).
    split; eauto with set_solver.
Qed.

Lemma prod_equiv_inv τ1 τ2 τ1' τ2' :
  Σ ⊢ τ1 * τ2 ≡ τ1' * τ2' -> Σ ⊢ τ1 ≡ τ1' /\ Σ ⊢ τ2 ≡ τ2'.
Proof.
  rewrite !pared_equiv_join. intros (c & H1 & H2).
  apply rtc_prod in H1 as (a1 & b1 & -> & ? & ?).
  apply rtc_prod in H2 as (a2 & b2 & ? & ? & ?). simplify_eq.
  split; eexists; split; eassumption.
Qed.

Lemma sum_equiv_inv l1 l2 τ1 τ2 τ1' τ2' :
  Σ ⊢ τ1 +{l1} τ2 ≡ τ1' +{l2} τ2' -> l1 = l2 /\ Σ ⊢ τ1 ≡ τ1' /\ Σ ⊢ τ2 ≡ τ2'.
Proof.
  rewrite !pared_equiv_join. intros (c & H1 & H2).
  apply rtc_sum in H1 as (a1 & b1 & -> & ? & ?).
  apply rtc_sum in H2 as (a2 & b2 & ? & ? & ?). simplify_eq.
  split; [reflexivity|]. split; eexists; split; eassumption.
Qed.

Lemma otval_rtc ω ω' : otval ω -> Σ ⊢ ω ⇛* ω' -> ω' = ω.
Proof.
  intros H1 H2. induction H2; auto.
  apply otval_pared in H; subst; auto.
Qed.

Lemma otval_equiv ω ω' : otval ω -> otval ω' -> Σ ⊢ ω ≡ ω' -> ω = ω'.
Proof.
  rewrite pared_equiv_join. intros ? ? (c & ? & ?).
  assert (c = ω) by eauto using otval_rtc.
  assert (c = ω') by eauto using otval_rtc. congruence.
Qed.

Lemma gvar_rtc X t :
  (forall T e, Σ !! X <> Some (DFun T e)) -> Σ ⊢ gvar X ⇛* t -> t = <{ gvar X }>.
Proof.
  intros H1 H2. remember <{ gvar X }> as e. induction H2; subst; auto.
  apply pinv_gvar in H; auto. subst. auto.
Qed.

Lemma adt_equiv X X' τ τ' :
  Σ !! X = Some (DADT τ) -> Σ !! X' = Some (DADT τ') ->
  Σ ⊢ gvar X ≡ gvar X' -> X = X'.
Proof.
  rewrite pared_equiv_join. intros ? ? (c & H1 & H2).
  apply gvar_rtc in H1; [| intros; congruence].
  apply gvar_rtc in H2; [| intros; congruence]. congruence.
Qed.

Lemma adt_rhead_equiv X τ e h :
  Σ !! X = Some (DADT τ) -> rhead e = Some h -> Σ ⊢ gvar X ≡ e -> False.
Proof.
  rewrite pared_equiv_join. intros ? ? (c & H1 & H2).
  apply gvar_rtc in H1; [| intros; congruence]. subst.
  eapply rhead_rtc in H2; eauto. simpl in H2. congruence.
Qed.

End equiv.

(* ---- E ---- *)

Scheme typing_kinding_ind := Minimality for typing Sort Prop
  with kinding_typing_ind := Minimality for kinding Sort Prop.
Combined Scheme typing_kinding_mutind from typing_kinding_ind, kinding_typing_ind.

Tactic Notation "tk_ctor" tactic3(tac) :=
  first [ solve [eapply TFVar; tac] | solve [eapply TUnit; tac] | solve [eapply TLit; tac]
        | solve [eapply TFun; tac] | solve [eapply TAbs; tac] | solve [eapply TLet; tac]
        | solve [eapply TApp; tac] | solve [eapply TPair; tac] | solve [eapply TProj; tac]
        | solve [eapply TInj; tac] | solve [eapply TIf; tac] | solve [eapply TIfNoDep; tac]
        | solve [eapply TCase; tac] | solve [eapply TCaseNoDep; tac] | solve [eapply TFold; tac]
        | solve [eapply TUnfold; tac] | solve [eapply TSec; tac] | solve [eapply TMux; tac]
        | solve [eapply TOInj; tac] | solve [eapply TOIf; tac] | solve [eapply TOCase; tac]
        | solve [eapply TTape; tac] | solve [eapply TBoxedLit; tac] | solve [eapply TBoxedInj; tac]
        | solve [eapply TConv; tac]
        | solve [eapply KADT; tac] | solve [eapply KUnit; tac] | solve [eapply KBool; tac]
        | solve [eapply KPi; tac] | solve [eapply KProd; tac] | solve [eapply KSum; tac]
        | solve [eapply KOSum; tac] | solve [eapply KOADT; tac] | solve [eapply KIf; tac]
        | solve [eapply KCase; tac] | solve [eapply KLet; tac] | solve [eapply KSub; tac] ].

Tactic Notation "cof_apply" tactic3(tac) :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy;
  match goal with H : forall x, x ∉ _ -> _ |- _ =>
    solve [eapply H; [exact Hy | idtac ..]; tac] end.

Lemma tctx_insert_mono (Γ Γ' : tctx) x v : Γ ⊆ Γ' -> <[x:=v]>Γ ⊆ <[x:=v]>Γ'.
Proof. apply insert_mono. Qed.

Lemma tctx_lookup_weaken (Γ Γ' : tctx) x v : Γ !! x = Some v -> Γ ⊆ Γ' -> Γ' !! x = Some v.
Proof. apply lookup_weaken. Qed.

Lemma ovalty_boxedinj_lc b ω v ω' : ovalty <{ [inj@b<ω> v] }> ω' -> lc <{ [inj@b<ω> v] }>.
Proof. intros H. apply ovalty_oval in H. eauto with lc. Qed.

Section basic.

Context (Σ : gctx).

Lemma typing_kinding_lc :
  (forall Γ e l τ, Σ; Γ ⊢ e :{l} τ -> lc e) /\
  (forall Γ τ κ, Σ; Γ ⊢ τ :: κ -> lc τ).
Proof.
  apply typing_kinding_mutind; intros; eauto using ovalty_boxedinj_lc; lc_solve.
Qed.

Lemma typing_lc Γ e l τ : Σ; Γ ⊢ e :{l} τ -> lc e.
Proof. apply typing_kinding_lc. Qed.

Lemma kinding_lc Γ τ κ : Σ; Γ ⊢ τ :: κ -> lc τ.
Proof. apply typing_kinding_lc. Qed.

Ltac fv_binders :=
  repeat match goal with
  | H : forall x, x ∉ ?L -> fv (open (EFVar x) ?e) ⊆ dom (<[x:=_]> ?Γ) |- _ =>
      let y := fresh "y" in
      pick fresh y for (L ∪ fv e);
      let Hy := fresh in
      pose proof (H y ltac:(set_solver)) as Hy; clear H;
      pose proof (fv_open_super' e (EFVar y)) as ?;
      rewrite dom_insert_L in Hy;
      assert (fv e ⊆ dom Γ) by set_solver; clear Hy
  end.

Lemma typing_kinding_fv :
  (forall Γ e l τ, Σ; Γ ⊢ e :{l} τ -> fv e ⊆ dom Γ) /\
  (forall Γ τ κ, Σ; Γ ⊢ τ :: κ -> fv τ ⊆ dom Γ).
Proof.
  apply typing_kinding_mutind; intros; simpl; fv_binders;
    try match goal with H : ?Γ !! ?x = Some _ |- _ =>
          let H' := fresh in pose proof (elem_of_dom_2 _ _ _ H) as H' end;
    set_solver.
Qed.

Lemma typing_fv Γ e l τ : Σ; Γ ⊢ e :{l} τ -> fv e ⊆ dom Γ.
Proof. apply typing_kinding_fv. Qed.

Lemma kinding_fv Γ τ κ : Σ; Γ ⊢ τ :: κ -> fv τ ⊆ dom Γ.
Proof. apply typing_kinding_fv. Qed.

Lemma weakening :
  (forall Γ e l τ, Σ; Γ ⊢ e :{l} τ -> forall Γ', Γ ⊆ Γ' -> Σ; Γ' ⊢ e :{l} τ) /\
  (forall Γ τ κ, Σ; Γ ⊢ τ :: κ -> forall Γ', Γ ⊆ Γ' -> Σ; Γ' ⊢ τ :: κ).
Proof.
  apply typing_kinding_mutind; intros;
    tk_ctor (first [ cof_apply (eauto using tctx_insert_mono)
                   | eauto using tctx_lookup_weaken, tctx_insert_mono ]).
Qed.

Lemma typing_weaken Γ Γ' e l τ : Σ; Γ ⊢ e :{l} τ -> Γ ⊆ Γ' -> Σ; Γ' ⊢ e :{l} τ.
Proof. intros. eapply weakening; eauto. Qed.

Lemma kinding_weaken Γ Γ' τ κ : Σ; Γ ⊢ τ :: κ -> Γ ⊆ Γ' -> Σ; Γ' ⊢ τ :: κ.
Proof. intros. eapply weakening; eauto. Qed.

Lemma typing_weaken_insert Γ x lτ e l τ :
  Σ; Γ ⊢ e :{l} τ -> x ∉ dom Γ -> Σ; (<[x:=lτ]>Γ) ⊢ e :{l} τ.
Proof.
  intros. eapply typing_weaken; eauto. apply insert_subseteq. apply not_elem_of_dom; auto.
Qed.

Lemma kinding_weaken_insert Γ x lτ τ κ :
  Σ; Γ ⊢ τ :: κ -> x ∉ dom Γ -> Σ; (<[x:=lτ]>Γ) ⊢ τ :: κ.
Proof.
  intros. eapply kinding_weaken; eauto. apply insert_subseteq. apply not_elem_of_dom; auto.
Qed.

Lemma typing_weaken_empty Γ e l τ : Σ; ∅ ⊢ e :{l} τ -> Σ; Γ ⊢ e :{l} τ.
Proof. intros. eapply typing_weaken; eauto. apply map_empty_subseteq. Qed.

Lemma kinding_weaken_empty Γ τ κ : Σ; ∅ ⊢ τ :: κ -> Σ; Γ ⊢ τ :: κ.
Proof. intros. eapply kinding_weaken; eauto. apply map_empty_subseteq. Qed.

End basic.

Lemma gctx_typing_wf Σ : gctx_typing Σ -> gctx_wf Σ.
Proof.
  intros H X D HD. specialize (H X D HD). simpl in H.
  inversion H; subst; simpl.
  - split_and!; eauto using kinding_lc.
    apply kinding_fv in H0. set_solver.
  - split_and!; eauto using kinding_lc.
    + apply kinding_fv in H0. set_solver.
    + exists L. intros. eauto using kinding_lc.
    + pick fresh y for (L ∪ fv e).
      match goal with Hk : forall x, x ∉ L -> _ |- _ =>
        pose proof (Hk y ltac:(set_solver)) as Hy end.
      apply kinding_fv in Hy. pose proof (fv_open_super' e (EFVar y)).
      rewrite dom_singleton_L in Hy. set_solver.
  - split_and!; eauto using kinding_lc, typing_lc.
    + apply kinding_fv in H0. set_solver.
    + apply typing_fv in H1. set_solver.
Qed.

(* ---- F ---- *)

Definition tctx_subst x s (Γ : tctx) : tctx :=
  (fun lt : lexpr => (lt.1, subst x s lt.2)) <$> Γ.

Lemma tctx_subst_insert x s Γ y l τ :
  tctx_subst x s (<[y:=(l, τ)]>Γ) = <[y:=(l, subst x s τ)]>(tctx_subst x s Γ).
Proof. unfold tctx_subst. rewrite fmap_insert. auto. Qed.

Lemma tctx_subst_lookup x s Γ y l τ :
  Γ !! y = Some (l, τ) -> tctx_subst x s Γ !! y = Some (l, subst x s τ).
Proof. intros H. unfold tctx_subst. apply lookup_fmap_Some. eexists. split; eauto. auto. Qed.

Lemma tctx_subst_dom x s Γ : dom (tctx_subst x s Γ) = dom Γ.
Proof. unfold tctx_subst. apply dom_fmap_L. Qed.

Lemma tctx_subst_fresh x s Γ : x ∉ tctx_fv Γ -> tctx_subst x s Γ = Γ.
Proof.
  intros H. unfold tctx_subst. rewrite <- (map_fmap_id Γ) at 2.
  apply map_fmap_ext. intros i [l τ] E. simpl.
  rewrite subst_fresh; auto. pose proof (tctx_fv_lookup _ _ _ _ E). set_solver.
Qed.

Lemma wf_adt_closed Σ X τ : gctx_wf Σ -> Σ !! X = Some (DADT τ) -> fv τ ≡ ∅.
Proof. intros H1 H2. apply (wf_adt _ H1) in H2. tauto. Qed.
Lemma wf_oadt_closed Σ X τ e : gctx_wf Σ -> Σ !! X = Some (DOADT τ e) -> fv τ ≡ ∅.
Proof. intros H1 H2. apply (wf_oadt _ H1) in H2. tauto. Qed.
Lemma wf_fun_closed Σ X l τ e : gctx_wf Σ -> Σ !! X = Some (DFun (l, τ) e) -> fv τ ≡ ∅.
Proof. intros H1 H2. apply (wf_fun _ H1) in H2. tauto. Qed.

Section subst.

Context (Σ : gctx) (Hwf : gctx_wf Σ).
Context (x : atom) (s : expr) (lx : bool) (τx : expr).

Lemma decide_ne_simpl y (A : Type) (a b : A) : x <> y -> (if decide (x = y) then a else b) = b.
Proof. intros. case_decide; congruence. Qed.

Ltac ssimpl_in H :=
  repeat first
    [ rewrite subst_open in H by assumption
    | rewrite subst_ite in H
    | progress simpl in H
    | rewrite decide_ne_simpl in H by (auto; set_solver) ].

Definition subst_motive_t Γ0 e l τ :=
  forall Γ, Γ0 = <[x:=(lx, τx)]>Γ -> x ∉ fv τx ->
       Σ; (tctx_subst x s Γ) ⊢ s :{lx} τx ->
       Σ; (tctx_subst x s Γ) ⊢ ,(subst x s e) :{l} ,(subst x s τ).

Definition subst_motive_k Γ0 τ κ :=
  forall Γ, Γ0 = <[x:=(lx, τx)]>Γ -> x ∉ fv τx ->
       Σ; (tctx_subst x s Γ) ⊢ s :{lx} τx ->
       Σ; (tctx_subst x s Γ) ⊢ ,(subst x s τ) :: κ.

Lemma bind_t L Γ y l2 τ2 e l (T : atom -> expr) :
  (forall y, y ∉ L -> subst_motive_t (<[y:=(l2, τ2)]>(<[x:=(lx, τx)]>Γ)) (open y e) l (T y)) ->
  y ∉ L ∪ {[x]} ∪ dom Γ -> x ∉ fv τx -> lc s ->
  Σ; (tctx_subst x s Γ) ⊢ s :{lx} τx ->
  Σ; (<[y:=(l2, subst x s τ2)]>(tctx_subst x s Γ)) ⊢ ,(subst x s (open y e)) :{l} ,(subst x s (T y)).
Proof.
  intros H Hy ? ? ?. rewrite <- tctx_subst_insert. apply H; [set_solver | | auto |].
  - rewrite insert_insert_ne; auto. set_solver.
  - rewrite tctx_subst_insert. apply typing_weaken_insert; auto.
    rewrite tctx_subst_dom. set_solver.
Qed.

Lemma bind_k L Γ y l2 τ2 e κ :
  (forall y, y ∉ L -> subst_motive_k (<[y:=(l2, τ2)]>(<[x:=(lx, τx)]>Γ)) (open y e) κ) ->
  y ∉ L ∪ {[x]} ∪ dom Γ -> x ∉ fv τx -> lc s ->
  Σ; (tctx_subst x s Γ) ⊢ s :{lx} τx ->
  Σ; (<[y:=(l2, subst x s τ2)]>(tctx_subst x s Γ)) ⊢ ,(subst x s (open y e)) :: κ.
Proof.
  intros H Hy ? ? ?. rewrite <- tctx_subst_insert. apply H; [set_solver | | auto |].
  - rewrite insert_insert_ne; auto. set_solver.
  - rewrite tctx_subst_insert. apply typing_weaken_insert; auto.
    rewrite tctx_subst_dom. set_solver.
Qed.

Ltac use_bind :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy;
  match goal with
  | H : forall y, y ∉ ?L -> subst_motive_t (insert y _ (insert x _ ?Γ)) _ _ _ |- _ =>
      match type of Hy with _ ∉ ?E => unify E (L ∪ {[x]} ∪ dom Γ) end;
      let Hb := fresh in
      pose proof (bind_t _ _ y _ _ _ _ _ H Hy ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hb;
      ssimpl_in Hb; exact Hb
  | H : forall y, y ∉ ?L -> subst_motive_k (insert y _ (insert x _ ?Γ)) _ _ |- _ =>
      match type of Hy with _ ∉ ?E => unify E (L ∪ {[x]} ∪ dom Γ) end;
      let Hb := fresh in
      pose proof (bind_k _ _ y _ _ _ _ H Hy ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hb;
      ssimpl_in Hb; exact Hb
  end.

Lemma subst_typing_kinding :
  (forall Γ0 e l τ, Σ; Γ0 ⊢ e :{l} τ -> subst_motive_t Γ0 e l τ) /\
  (forall Γ0 τ κ, Σ; Γ0 ⊢ τ :: κ -> subst_motive_k Γ0 τ κ).
Proof.
  apply typing_kinding_mutind; intros;
    match goal with
    | |- subst_motive_t _ _ _ _ => unfold subst_motive_t
    | |- subst_motive_k _ _ _ => unfold subst_motive_k
    end;
    intros Γ' -> Hfx Hs;
    pose proof (typing_lc _ _ _ _ _ Hs) as Hlcs;
    repeat match goal with
      | H : subst_motive_t (<[x:=(lx, τx)]> Γ') _ _ _ |- _ => specialize (H Γ' eq_refl Hfx Hs)
      | H : subst_motive_k (<[x:=(lx, τx)]> Γ') _ _ |- _ => specialize (H Γ' eq_refl Hfx Hs)
      end;
    repeat first [ rewrite subst_open in * by assumption | rewrite subst_ite in * ];
    simpl in *;
    repeat match goal with
      | H : Σ !! _ = Some (DADT ?τ) |- _ =>
          rewrite (subst_closed x s τ) in * by (eapply wf_adt_closed; eauto)
      | H : Σ !! _ = Some (DOADT ?τ _) |- _ =>
          rewrite (subst_closed x s τ) in * by (eapply wf_oadt_closed; eauto)
      | H : Σ !! _ = Some (DFun (_, ?τ) _) |- _ =>
          rewrite (subst_closed x s τ) in * by (eapply wf_fun_closed; eauto)
      | H : ovalty _ ?ω |- _ =>
          rewrite (closed_subst_otval x s ω) in * by eauto using ovalty_otval
      end.
  all: try (case_decide; subst;
            [ rewrite lookup_insert_eq in *; simplify_eq; rewrite subst_fresh by auto; auto
            | rewrite lookup_insert_ne in * by auto; eapply TFVar; eauto using tctx_subst_lookup ]).
  all: try solve [tk_ctor (first [use_bind | eauto using tctx_subst_lookup, pared_equiv_subst])].
Qed.

End subst.

Lemma typing_subst Σ Γ x lx τx s e l T :
  gctx_wf Σ ->
  Σ; (<[x:=(lx, τx)]>Γ) ⊢ e :{l} T -> x ∉ fv τx ∪ tctx_fv Γ ->
  Σ; Γ ⊢ s :{lx} τx -> Σ; Γ ⊢ ,(subst x s e) :{l} ,(subst x s T).
Proof.
  intros Hwf H ? ?. rewrite <- (tctx_subst_fresh x s Γ) by set_solver.
  eapply (proj1 (subst_typing_kinding Σ Hwf x s lx τx)); eauto; try set_solver.
  rewrite tctx_subst_fresh by set_solver. auto.
Qed.

Lemma kinding_subst Σ Γ x lx τx s τ κ :
  gctx_wf Σ ->
  Σ; (<[x:=(lx, τx)]>Γ) ⊢ τ :: κ -> x ∉ fv τx ∪ tctx_fv Γ ->
  Σ; Γ ⊢ s :{lx} τx -> Σ; Γ ⊢ ,(subst x s τ) :: κ.
Proof.
  intros Hwf H ? ?. rewrite <- (tctx_subst_fresh x s Γ) by set_solver.
  eapply (proj2 (subst_typing_kinding Σ Hwf x s lx τx)); eauto; try set_solver.
  rewrite tctx_subst_fresh by set_solver. auto.
Qed.

Lemma typing_subst_open Σ Γ x lx τx s e l T :
  gctx_wf Σ ->
  Σ; (<[x:=(lx, τx)]>Γ) ⊢ e^x :{l} T^x -> x ∉ fv τx ∪ tctx_fv Γ ∪ fv e ∪ fv T ->
  Σ; Γ ⊢ s :{lx} τx -> Σ; Γ ⊢ e^s :{l} T^s.
Proof.
  intros. rewrite <- (subst_intro x s e), <- (subst_intro x s T) by set_solver.
  eapply typing_subst; eauto. set_solver.
Qed.

Lemma typing_subst_open_nodep Σ Γ x lx τx s e l T :
  gctx_wf Σ ->
  Σ; (<[x:=(lx, τx)]>Γ) ⊢ e^x :{l} T -> x ∉ fv τx ∪ tctx_fv Γ ∪ fv e ∪ fv T ->
  Σ; Γ ⊢ s :{lx} τx -> Σ; Γ ⊢ e^s :{l} T.
Proof.
  intros. rewrite <- (subst_intro x s e), <- (subst_fresh x s T) by set_solver.
  eapply typing_subst; eauto. set_solver.
Qed.

Lemma kinding_subst_open Σ Γ x lx τx s τ κ :
  gctx_wf Σ ->
  Σ; (<[x:=(lx, τx)]>Γ) ⊢ τ^x :: κ -> x ∉ fv τx ∪ tctx_fv Γ ∪ fv τ ->
  Σ; Γ ⊢ s :{lx} τx -> Σ; Γ ⊢ τ^s :: κ.
Proof.
  intros. rewrite <- (subst_intro x s τ) by set_solver.
  eapply kinding_subst; eauto. set_solver.
Qed.

(* ---- G ---- *)

(** * Kinds and labels *)

Lemma kind_le_M (κ : kind) : κ ⊑ KMixed.
Proof. destruct κ; reflexivity. Qed.

Lemma kind_le_refl (κ : kind) : κ ⊑ κ.
Proof. destruct κ; reflexivity. Qed.

Lemma kind_le_trans (κ1 κ2 κ3 : kind) : κ1 ⊑ κ2 -> κ2 ⊑ κ3 -> κ1 ⊑ κ3.
Proof. unfold sqsubseteq, kind_le, join, kind_join. destruct κ1, κ2, κ3; simpl; congruence. Qed.

Lemma label_le_refl (l : bool) : l ⊑ l.
Proof. destruct l; reflexivity. Qed.

Lemma label_le_trans (l1 l2 l3 : bool) : l1 ⊑ l2 -> l2 ⊑ l3 -> l1 ⊑ l3.
Proof. destruct l1, l2, l3; simpl; auto. Qed.

Lemma label_le_join_l (l1 l2 : bool) : l1 ⊑ l1 ⊔ l2.
Proof. destruct l1, l2; reflexivity. Qed.

Lemma label_le_join_r (l1 l2 : bool) : l2 ⊑ l1 ⊔ l2.
Proof. destruct l1, l2; reflexivity. Qed.

Lemma label_le_bot (l : bool) : ⊥ ⊑ l.
Proof. destruct l; reflexivity. Qed.

Lemma label_le_top (l : bool) : l ⊑ ⊤.
Proof. destruct l; reflexivity. Qed.

Lemma label_top_le (l : bool) : ⊤ ⊑ l -> l = ⊤.
Proof. destruct l; simpl; auto; intros []. Qed.

Lemma label_le_bot_inv (l : bool) : l ⊑ ⊥ -> l = ⊥.
Proof. destruct l; simpl; auto; intros []. Qed.

Lemma label_join_le (l1 l2 l : bool) : l1 ⊔ l2 ⊑ l -> l1 ⊑ l /\ l2 ⊑ l.
Proof. destruct l1, l2, l; simpl; auto. Qed.

#[export] Hint Resolve kind_le_M kind_le_refl label_le_refl label_le_join_l label_le_join_r
  label_le_bot label_le_top : core.

Section ctx_conv.

Context (Σ : gctx) (Hwf : gctx_wf Σ).
Context (x : atom) (lx : bool) (τ τ' : expr) (κ' : kind).
Context (Hτ : Σ ⊢ τ' ≡ τ).

Definition cc_motive_t Γ0 e l T :=
  forall Γ, Γ0 = <[x:=(lx, τ)]>Γ -> x ∉ dom Γ -> Σ; Γ ⊢ τ' :: κ' ->
       Σ; (<[x:=(lx, τ')]>Γ) ⊢ e :{l} T.

Definition cc_motive_k Γ0 T κ :=
  forall Γ, Γ0 = <[x:=(lx, τ)]>Γ -> x ∉ dom Γ -> Σ; Γ ⊢ τ' :: κ' ->
       Σ; (<[x:=(lx, τ')]>Γ) ⊢ T :: κ.

Lemma cc_bind_t L Γ y l2 τ2 e l (T : atom -> expr) :
  (forall y, y ∉ L -> cc_motive_t (<[y:=(l2, τ2)]>(<[x:=(lx, τ)]>Γ)) (open y e) l (T y)) ->
  y ∉ L ∪ {[x]} ∪ dom Γ -> x ∉ dom Γ -> Σ; Γ ⊢ τ' :: κ' ->
  Σ; (<[y:=(l2, τ2)]>(<[x:=(lx, τ')]>Γ)) ⊢ e^y :{l} ,(T y).
Proof.
  intros H Hy ? ?. rewrite insert_insert_ne by set_solver.
  apply H; [set_solver | | |].
  - rewrite insert_insert_ne; auto. set_solver.
  - rewrite dom_insert_L. set_solver.
  - apply kinding_weaken_insert; auto. set_solver.
Qed.

Lemma cc_bind_k L Γ y l2 τ2 e κ :
  (forall y, y ∉ L -> cc_motive_k (<[y:=(l2, τ2)]>(<[x:=(lx, τ)]>Γ)) (open y e) κ) ->
  y ∉ L ∪ {[x]} ∪ dom Γ -> x ∉ dom Γ -> Σ; Γ ⊢ τ' :: κ' ->
  Σ; (<[y:=(l2, τ2)]>(<[x:=(lx, τ')]>Γ)) ⊢ e^y :: κ.
Proof.
  intros H Hy ? ?. rewrite insert_insert_ne by set_solver.
  apply H; [set_solver | | |].
  - rewrite insert_insert_ne; auto. set_solver.
  - rewrite dom_insert_L. set_solver.
  - apply kinding_weaken_insert; auto. set_solver.
Qed.

Ltac cc_bind :=
  let y := fresh "y" in let Hy := fresh "Hy" in
  intros y Hy;
  match goal with
  | H : forall y, y ∉ ?L -> cc_motive_t (insert y _ (insert x _ ?Γ)) _ _ _ |- _ =>
      match type of Hy with _ ∉ ?E => unify E (L ∪ {[x]} ∪ dom Γ) end;
      eapply (cc_bind_t _ _ y _ _ _ _ _ H Hy); assumption
  | H : forall y, y ∉ ?L -> cc_motive_k (insert y _ (insert x _ ?Γ)) _ _ |- _ =>
      match type of Hy with _ ∉ ?E => unify E (L ∪ {[x]} ∪ dom Γ) end;
      eapply (cc_bind_k _ _ y _ _ _ _ H Hy); assumption
  end.

Lemma ctx_conv_typing_kinding :
  (forall Γ0 e l T, Σ; Γ0 ⊢ e :{l} T -> cc_motive_t Γ0 e l T) /\
  (forall Γ0 T κ, Σ; Γ0 ⊢ T :: κ -> cc_motive_k Γ0 T κ).
Proof.
  apply typing_kinding_mutind; intros;
    match goal with
    | |- cc_motive_t _ _ _ _ => unfold cc_motive_t
    | |- cc_motive_k _ _ _ => unfold cc_motive_k
    end;
    intros Γ' -> Hd Hk;
    repeat match goal with
      | H : cc_motive_t (<[x:=(lx, τ)]> Γ') _ _ _ |- _ => specialize (H Γ' eq_refl Hd Hk)
      | H : cc_motive_k (<[x:=(lx, τ)]> Γ') _ _ |- _ => specialize (H Γ' eq_refl Hd Hk)
      end.
  all: try solve [tk_ctor (first [cc_bind | eauto])].
  (* TFVar *)
  destruct (decide (x = x0)); subst.
  - rewrite lookup_insert_eq in *. simplify_eq.
    eapply (TConv _ _ l l _ _ τ'); [| exact Hτ | eauto | apply label_le_refl].
    eapply TFVar. rewrite lookup_insert_eq. reflexivity.
    apply kinding_weaken_insert; eauto.
  - rewrite lookup_insert_ne in * by auto. eapply TFVar; eauto.
    rewrite lookup_insert_ne by auto. eauto.
Qed.

End ctx_conv.

Lemma typing_ctx_conv Σ Γ x lx τ τ' κ' e l T :
  gctx_wf Σ ->
  Σ; (<[x:=(lx, τ)]>Γ) ⊢ e :{l} T -> x ∉ dom Γ -> Σ; Γ ⊢ τ' :: κ' -> Σ ⊢ τ' ≡ τ ->
  Σ; (<[x:=(lx, τ')]>Γ) ⊢ e :{l} T.
Proof. intros Hwf; intros. eapply (proj1 (ctx_conv_typing_kinding Σ Hwf x lx τ τ' κ' ltac:(assumption))); eauto. Qed.

Lemma kinding_ctx_conv Σ Γ x lx τ τ' κ' T κ :
  gctx_wf Σ ->
  Σ; (<[x:=(lx, τ)]>Γ) ⊢ T :: κ -> x ∉ dom Γ -> Σ; Γ ⊢ τ' :: κ' -> Σ ⊢ τ' ≡ τ ->
  Σ; (<[x:=(lx, τ')]>Γ) ⊢ T :: κ.
Proof. intros Hwf; intros. eapply (proj2 (ctx_conv_typing_kinding Σ Hwf x lx τ τ' κ' ltac:(assumption))); eauto. Qed.

(* ---- H ---- *)

Lemma kind_le_P_join (κ : kind) : KPublic ⊑ κ ⊔ KPublic.
Proof. destruct κ; reflexivity. Qed.

Lemma kind_le_A (κ : kind) : KAny ⊑ κ.
Proof. destruct κ; reflexivity. Qed.

Lemma kind_le_O_inv (κ : kind) : κ ⊑ KObliv -> κ = KAny \/ κ = KObliv.
Proof. destruct κ; compute; intuition congruence. Qed.

Section inversion.

Context (Σ : gctx) (Hty : gctx_typing Σ).

Lemma Hwf : gctx_wf Σ.
Proof. apply gctx_typing_wf. auto. Qed.

Lemma gctx_fun x l τ e :
  Σ !! x = Some (DFun (l, τ) e) -> (exists κ, Σ; ∅ ⊢ τ :: κ) /\ Σ; ∅ ⊢ e :{l} τ.
Proof. intros H. pose proof (Hty _ _ H) as Hd. inversion Hd; subst. eauto. Qed.

Lemma gctx_adt X τ : Σ !! X = Some (DADT τ) -> Σ; ∅ ⊢ τ :: *@P.
Proof. intros H. pose proof (Hty _ _ H) as Hd. inversion Hd; subst. eauto. Qed.

Lemma gctx_oadt X τ e :
  Σ !! X = Some (DOADT τ e) ->
  Σ; ∅ ⊢ τ :: *@P /\ exists L, forall x, x ∉ L -> Σ; ({[x:=(⊥, τ)]}) ⊢ e^x :: *@O.
Proof. intros H. pose proof (Hty _ _ H) as Hd. inversion Hd; subst. eauto. Qed.

(** Kinding inversion *)

Lemma kinv_pi Γ l τ1 τ2 κ :
  Σ; Γ ⊢ Π:{l}τ1, τ2 :: κ ->
  (exists κ1, Σ; Γ ⊢ τ1 :: κ1) /\
  (exists L κ2, forall x, x ∉ L -> Σ; (<[x:=(l, τ1)]>Γ) ⊢ τ2^x :: κ2) /\ KMixed ⊑ κ.
Proof.
  intros H. remember <{ Π:{l}τ1, τ2 }> as T. revert τ1 τ2 HeqT.
  induction H; intros; simplify_eq; eauto 10.
  edestruct IHkinding as (?&?&?); eauto 10 using kind_le_trans.
Qed.

Lemma kinv_prod Γ τ1 τ2 κ :
  Σ; Γ ⊢ τ1 * τ2 :: κ -> exists κ', Σ; Γ ⊢ τ1 :: κ' /\ Σ; Γ ⊢ τ2 :: κ' /\ κ' ⊑ κ.
Proof.
  intros H. remember <{ τ1 * τ2 }> as T. revert τ1 τ2 HeqT.
  induction H; intros; simplify_eq; eauto 10.
  edestruct IHkinding as (?&?&?&?); eauto 10 using kind_le_trans.
Qed.

Lemma kinv_sum Γ τ1 τ2 κ :
  Σ; Γ ⊢ τ1 + τ2 :: κ -> exists κ', Σ; Γ ⊢ τ1 :: κ' /\ Σ; Γ ⊢ τ2 :: κ' /\ KPublic ⊑ κ.
Proof.
  intros H. remember <{ τ1 + τ2 }> as T. revert τ1 τ2 HeqT.
  induction H; intros; simplify_eq; eauto 10 using kind_le_P_join.
  edestruct IHkinding as (?&?&?&?); eauto 10 using kind_le_trans.
Qed.

Lemma kinv_osum Γ τ1 τ2 κ :
  Σ; Γ ⊢ τ1 ~+ τ2 :: κ -> Σ; Γ ⊢ τ1 :: *@O /\ Σ; Γ ⊢ τ2 :: *@O /\ KObliv ⊑ κ.
Proof.
  intros H. remember <{ τ1 ~+ τ2 }> as T. revert τ1 τ2 HeqT.
  induction H; intros; simplify_eq; eauto 10.
  edestruct IHkinding as (?&?&?); eauto 10 using kind_le_trans.
Qed.

Lemma kinv_bool Γ l κ : Σ; Γ ⊢ 𝔹{l} :: κ -> (if l then KObliv else KPublic) ⊑ κ.
Proof.
  intros H. remember <{ 𝔹{l} }> as T. revert HeqT.
  induction H; intros; simplify_eq; eauto using kind_le_trans.
Qed.

Lemma kinv_gvar Γ X κ : Σ; Γ ⊢ gvar X :: κ -> (exists τ, Σ !! X = Some (DADT τ)) /\ KPublic ⊑ κ.
Proof.
  intros H. remember <{ gvar X }> as T. revert HeqT.
  induction H; intros; simplify_eq; eauto.
  edestruct IHkinding as (?&?); eauto using kind_le_trans.
Qed.

Lemma otval_kinding Γ ω : otval ω -> Σ; Γ ⊢ ω :: *@O.
Proof.
  induction 1; eauto using kinding;
    try solve [eapply KSub; eauto using kinding; reflexivity | eapply (KBool _ _ true)].
Qed.

Lemma kinding_M Γ τ κ : Σ; Γ ⊢ τ :: κ -> Σ; Γ ⊢ τ :: *@M.
Proof. intros. eapply KSub; eauto. Qed.

(** Regularity *)

Lemma regularity Γ e l τ : Σ; Γ ⊢ e :{l} τ -> Σ; Γ ⊢ τ :: *@M.
Proof.
  induction 1; try solve [eauto using kinding_M, kinding].
  all: try solve [eapply kinding_M; first [eapply (KBool _ _ false) | eapply (KBool _ _ true)]].
  all: try solve [apply kinding_M, otval_kinding; eapply ovalty_otval; eauto].
  all: try solve [eauto using kinding_M, kinding_weaken_empty, gctx_adt].
  all: try solve [match goal with H : Σ !! _ = Some (DFun _ _) |- _ =>
                    apply gctx_fun in H as [[κ ?] ?] end;
                  eauto using kinding_M, kinding_weaken_empty].
  all: try solve [eapply KPi; eauto].
  - (* TLet *)
    pick fresh y.
    eapply (kinding_subst_open _ _ y); eauto using Hwf; set_solver.
  - (* TApp *)
    apply kinv_pi in IHtyping1 as (_ & (L & κ2 & Hk) & _).
    pick fresh y.
    eapply kinding_M, (kinding_subst_open _ _ y); eauto using Hwf; try apply Hk; set_solver.
  - (* TProj *)
    apply kinv_prod in IHtyping as (κ' & ? & ? & ?). destruct b; eauto using kinding_M.
  - eapply kinding_M, otval_kinding. eapply ovalty_otval; eauto.
Qed.

End inversion.

(* ---- I ---- *)

Section tinv.

Context (Σ : gctx) (Hty : gctx_typing Σ).

Ltac tinv_tac :=
  let H := fresh "H" in let E := fresh "E" in let HeqE := fresh "HeqE" in
  intros H;
  match type of H with typing _ _ ?e _ _ => remember e as E eqn:HeqE end;
  revert HeqE; induction H; intros HeqE; simplify_eq;
  [ .. | try (match goal with IH : _ = _ -> _ |- _ => specialize (IH eq_refl) end;
              repeat match goal with
                     | H : ex _ |- _ => destruct H
                     | H : _ /\ _ |- _ => destruct H
                     end) ];
  try solve [ eauto 15 using pared_equiv_refl, pared_equiv_trans, label_le_trans, label_le_refl, Hwf ].

Lemma tinv_abs Γ l2 τ2 e l T :
  Σ; Γ ⊢ \:{l2}τ2 => e :{l} T ->
  exists l1 τ1 κ L, Σ ⊢ Π:{l2}τ2, τ1 ≡ T /\ l1 ⊑ l /\ Σ; Γ ⊢ τ2 :: κ /\
    (forall x, x ∉ L -> Σ; (<[x:=(l2, τ2)]>Γ) ⊢ e^x :{l1} τ1^x).
Proof. tinv_tac. Qed.

Lemma tinv_pair Γ e1 e2 l T :
  Σ; Γ ⊢ (e1, e2) :{l} T ->
  exists l1 l2 τ1 τ2, Σ; Γ ⊢ e1 :{l1} τ1 /\ Σ; Γ ⊢ e2 :{l2} τ2 /\
    Σ ⊢ τ1 * τ2 ≡ T /\ l1 ⊔ l2 ⊑ l.
Proof. tinv_tac. Qed.

Lemma tinv_inj Γ b τ e l T :
  Σ; Γ ⊢ inj@b<τ> e :{l} T ->
  exists l' τ1 τ2 κ, τ = <{ τ1 + τ2 }> /\ Σ; Γ ⊢ e :{l'} ite b τ1 τ2 /\
    Σ; Γ ⊢ τ1 + τ2 :: κ /\ Σ ⊢ τ1 + τ2 ≡ T /\ l' ⊑ l.
Proof. tinv_tac. Qed.

Lemma tinv_oinj Γ b τ e l T :
  Σ; Γ ⊢ ~inj@b<τ> e :{l} T ->
  exists τ1 τ2, τ = <{ τ1 ~+ τ2 }> /\ Σ; Γ ⊢ e :{⊥} ite b τ1 τ2 /\
    Σ; Γ ⊢ τ1 ~+ τ2 :: *@O /\ Σ ⊢ τ1 ~+ τ2 ≡ T.
Proof. tinv_tac. Qed.

Lemma tinv_fold Γ X e l T :
  Σ; Γ ⊢ fold<X> e :{l} T ->
  exists l' τ, Σ !! X = Some (DADT τ) /\ Σ; Γ ⊢ e :{l'} τ /\ Σ ⊢ gvar X ≡ T /\ l' ⊑ l.
Proof. tinv_tac. Qed.

Lemma tinv_oif Γ e0 e1 e2 l T :
  Σ; Γ ⊢ ~if e0 then e1 else e2 :{l} T ->
  exists l1 l2 τ κ, Σ; Γ ⊢ e0 :{⊥} ~𝔹 /\ Σ; Γ ⊢ e1 :{l1} τ /\ Σ; Γ ⊢ e2 :{l2} τ /\
    Σ; Γ ⊢ τ :: κ /\ Σ ⊢ τ ≡ T /\ l = ⊤.
Proof.
  tinv_tac.
  subst. match goal with H : ⊤ ⊑ _ |- _ => apply label_top_le in H; subst end.
  eauto 15 using pared_equiv_trans, Hwf.
Qed.

Lemma tinv_unit Γ l T : Σ; Γ ⊢ () :{l} T -> Σ ⊢ 𝟙 ≡ T.
Proof. tinv_tac. Qed.

Lemma tinv_lit Γ b l T : Σ; Γ ⊢ lit b :{l} T -> Σ ⊢ 𝔹 ≡ T.
Proof. tinv_tac. Qed.

Lemma tinv_boxedlit Γ b l T : Σ; Γ ⊢ [b] :{l} T -> Σ ⊢ ~𝔹 ≡ T.
Proof. tinv_tac. Qed.

Lemma tinv_boxedinj Γ b ω v l T :
  Σ; Γ ⊢ [inj@b<ω> v] :{l} T -> ovalty <{ [inj@b<ω> v] }> ω /\ Σ ⊢ ω ≡ T.
Proof. tinv_tac. Qed.

Lemma tinv_gvar Γ x l T :
  Σ; Γ ⊢ gvar x :{l} T ->
  exists l' τ e, Σ !! x = Some (DFun (l', τ) e) /\ Σ ⊢ τ ≡ T /\ l' ⊑ l.
Proof. tinv_tac. Qed.

Lemma tinv_app Γ e1 e2 l T :
  Σ; Γ ⊢ e1 e2 :{l} T ->
  exists l1 l2 τ1 τ2, Σ; Γ ⊢ e1 :{l1} Π:{l2}τ2, τ1 /\ Σ; Γ ⊢ e2 :{l2} τ2 /\
    Σ ⊢ τ1^e2 ≡ T /\ l1 ⊑ l.
Proof. tinv_tac. Qed.

End tinv.

(* ---- J0 ---- *)

(** * Local closure at level k *)

Fixpoint lcat (k : nat) (e : expr) : Prop :=
  match e with
  | EBVar n => n < k
  | EBoxedInj _ ω v => otval ω /\ oval v
  | EPi _ τ1 τ2 | EAbs _ τ1 τ2 | ELet τ1 τ2 => lcat k τ1 /\ lcat (S k) τ2
  | ECase _ e0 e1 e2 => lcat k e0 /\ lcat (S k) e1 /\ lcat (S k) e2
  | EApp a c | EProd a c | EPair a c | ESum _ a c | EInj _ _ a c => lcat k a /\ lcat k c
  | EIte _ a c d | EMux a c d => lcat k a /\ lcat k c /\ lcat k d
  | EProj _ e | EFold _ e | EUnfold _ e | ESec e | ETape e => lcat k e
  | _ => True
  end.

Lemma lcat_open_rev e : forall k u, lcat k (open_ k u e) -> lcat (S k) e.
Proof.
  induction e; intros n u H; simpl in *; try case_decide; simpl in *;
    intuition eauto; lia.
Qed.

Lemma lcat_mono e : forall k k', k <= k' -> lcat k e -> lcat k' e.
Proof.
  induction e; intros n n' Hle H; simpl in *; intuition (eauto with lia);
    match goal with IH : forall k k', _ -> lcat k ?e -> _ |- lcat (S _) ?e =>
      eapply IH; [|eassumption]; lia end.
Qed.

Lemma lcat_open e : forall k u, lcat (S k) e -> lcat k u -> lcat k (open_ k u e).
Proof.
  induction e; intros n u H Hu; simpl in *; try case_decide; simpl in *;
    intuition eauto using lcat_mono with lia.
Qed.

Lemma lc_lcat e : lc e -> lcat 0 e.
Proof.
  induction 1; simpl; intuition eauto;
    match goal with
    | H : forall x, x ∉ ?L -> lcat 0 (open (EFVar x) ?e) |- lcat 1 ?e =>
        let y := fresh in pick fresh y for L;
        eapply (lcat_open_rev _ 0 (EFVar y)); eauto
    end.
Qed.

Lemma lcat_lc_aux n : forall e, esize e < n -> lcat 0 e -> lc e.
Proof.
  induction n; intros e Hs H; [lia|].
  destruct e; simpl in *; try lia; intuition eauto using lc with lia.
  all: try solve [econstructor; eauto with lia].
  - apply LCPi with ∅; eauto with lia.
    intros. apply IHn. rewrite esize_open_var'. lia. apply lcat_open; simpl; auto.
  - apply LCAbs with ∅; eauto with lia.
    intros. apply IHn. rewrite esize_open_var'. lia. apply lcat_open; simpl; auto.
  - apply LCLet with ∅; eauto with lia.
    intros. apply IHn. rewrite esize_open_var'. lia. apply lcat_open; simpl; auto.
  - apply LCCase with ∅ ∅; eauto with lia;
      intros; apply IHn; try (rewrite esize_open_var'; lia); apply lcat_open; simpl; auto.
Qed.

Lemma lcat_lc e : lcat 0 e -> lc e.
Proof. intros. eapply (lcat_lc_aux (S (esize e))); eauto. Qed.

Lemma body_of_lc_open u τ : lc (open u τ) -> body τ.
Proof.
  intros H. exists ∅. intros x _. apply lcat_lc. apply lc_lcat in H.
  apply lcat_open_rev in H. apply lcat_open; simpl; auto.
Qed.

Section support.

Context (Σ : gctx) (Hty : gctx_typing Σ).

Lemma hwf : gctx_wf Σ.
Proof. exact (Hwf Σ Hty). Qed.

#[local] Hint Resolve hwf : core.

Lemma rtc_lc e e' : lc e -> Σ ⊢ e ⇛* e' -> lc e'.
Proof. intros ? H. induction H; eauto using pared_lc_r. Qed.

Lemma rtc_cgr_inj l b A A' v : lc v -> Σ ⊢ A ⇛* A' ->
  rtc (pared Σ) <{ inj{l}@b<A> v }> <{ inj{l}@b<A'> v }>.
Proof.
  induction 2. apply rtc_refl. eapply rtc_l; eauto. apply RCgrInj; auto using RRefl.
Qed.

Lemma rtc_cgr_inj2 l b A v v' : lc A -> Σ ⊢ v ⇛* v' ->
  rtc (pared Σ) <{ inj{l}@b<A> v }> <{ inj{l}@b<A> v' }>.
Proof.
  induction 2. apply rtc_refl. eapply rtc_l; eauto. apply RCgrInj; auto using RRefl.
Qed.

Lemma pared_equiv_inj l b A A' v v' :
  lc A -> lc A' -> lc v -> lc v' ->
  Σ ⊢ A ≡ A' -> Σ ⊢ v ≡ v' -> Σ ⊢ inj{l}@b<A> v ≡ inj{l}@b<A'> v'.
Proof.
  rewrite !pared_equiv_join by auto. intros ? ? ? ? (cA & ? & ?) (cv & ? & ?).
  exists <{ inj{l}@b<cA> cv }>. split.
  - etrans. apply rtc_cgr_inj; eauto. apply rtc_cgr_inj2; eauto using rtc_lc.
  - etrans. apply rtc_cgr_inj; eauto. apply rtc_cgr_inj2; eauto using rtc_lc.
Qed.

Lemma rtc_cgr_prod A A' B : lc B -> Σ ⊢ A ⇛* A' -> rtc (pared Σ) <{ A * B }> <{ A' * B }>.
Proof.
  induction 2. apply rtc_refl. eapply rtc_l; eauto. apply RCgrProd; auto using RRefl.
Qed.

Lemma rtc_cgr_prod2 A B B' : lc A -> Σ ⊢ B ⇛* B' -> rtc (pared Σ) <{ A * B }> <{ A * B' }>.
Proof.
  induction 2. apply rtc_refl. eapply rtc_l; eauto. apply RCgrProd; auto using RRefl.
Qed.

Lemma pared_equiv_prod A A' B B' :
  lc A -> lc A' -> lc B -> lc B' ->
  Σ ⊢ A ≡ A' -> Σ ⊢ B ≡ B' -> Σ ⊢ A * B ≡ A' * B'.
Proof.
  rewrite !pared_equiv_join by auto. intros ? ? ? ? (cA & ? & ?) (cB & ? & ?).
  exists <{ cA * cB }>. split.
  - etrans. apply rtc_cgr_prod; eauto. apply rtc_cgr_prod2; eauto using rtc_lc.
  - etrans. apply rtc_cgr_prod; eauto. apply rtc_cgr_prod2; eauto using rtc_lc.
Qed.

Lemma T_conv Γ e l T T' κ :
  Σ; Γ ⊢ e :{l} T' -> Σ ⊢ T' ≡ T -> Σ; Γ ⊢ T :: κ -> Σ; Γ ⊢ e :{l} T.
Proof. intros. eapply TConv; eauto. Qed.

Lemma T_raise Γ e l l' T :
  Σ; Γ ⊢ e :{l'} T -> l' ⊑ l -> Σ; Γ ⊢ e :{l} T.
Proof.
  intros. eapply TConv; eauto using pared_equiv_refl. eapply regularity; eauto.
Qed.

Lemma T_conv_r Γ e l T T' κ :
  Σ; Γ ⊢ e :{l} T' -> Σ ⊢ T ⇛ T' -> Σ; Γ ⊢ T :: κ -> Σ; Γ ⊢ e :{l} T.
Proof. intros. eapply T_conv; eauto. apply pared_equiv_pared_r; auto. Qed.

Lemma typing_type_lc Γ e l T : Σ; Γ ⊢ e :{l} T -> lc T.
Proof. intros H. apply regularity in H; auto. eapply kinding_lc; eauto. Qed.

Lemma ovalty_typing Γ v ω : ovalty v ω -> Σ; Γ ⊢ v :{⊥} ω.
Proof.
  induction 1; eauto using typing;
    try solve [eapply TPair; eauto; reflexivity | eapply TBoxedInj; econstructor; eauto].
Qed.

Lemma oif_bot_contra Γ e0 e1 e2 T :
  Σ; Γ ⊢ ~if e0 then e1 else e2 :{⊥} T -> False.
Proof. intros H. apply tinv_oif in H as (?&?&?&?&?&?&?&?&?&?); auto. discriminate. Qed.

Lemma otval_rhead ω : otval ω -> exists h, rhead ω = Some h.
Proof. inversion 1; simpl; eauto. Qed.

Lemma oval_typing_ovalty Γ v l ω :
  oval v -> Σ; Γ ⊢ v :{l} ω -> otval ω -> ovalty v ω.
Proof.
  intros Hv. revert l ω. induction Hv; intros l' T0 Ht Hω.
  - apply tinv_unit in Ht; auto.
    apply otval_equiv in Ht; eauto using otval; subst; constructor.
  - apply tinv_boxedlit in Ht; auto.
    apply otval_equiv in Ht; eauto using otval; subst; constructor.
  - apply tinv_pair in Ht as (l1 & l2 & T1 & T2 & ? & ? & Heq & ?); auto.
    destruct Hω;
      try solve [exfalso; eapply rhead_equiv in Heq; eauto; simpl; eauto; discriminate].
    apply prod_equiv_inv in Heq as [? ?]; eauto.
    constructor; [eapply IHHv1 | eapply IHHv2]; eauto;
      eapply T_conv; eauto using otval_kinding.
  - apply tinv_boxedinj in Ht as [? Heq]; auto.
    apply otval_equiv in Heq; eauto using ovalty_otval; subst; auto.
Qed.

Lemma woval_otype Γ v l T :
  woval v -> Σ; Γ ⊢ v :{l} T ->
  exists ω l', otval ω /\ Σ; Γ ⊢ v :{l'} ω /\ Σ ⊢ ω ≡ T.
Proof.
  intros Hv. revert l T. induction Hv; intros l' T Ht.
  - apply tinv_unit in Ht; auto. eauto 10 using otval, typing.
  - apply tinv_boxedlit in Ht; auto. eauto 10 using otval, typing.
  - apply tinv_pair in Ht as (l1 & l2 & T1 & T2 & H1 & H2 & Heq & ?); auto.
    edestruct IHHv1 as (ω1 & la & ? & ? & ?); eauto.
    edestruct IHHv2 as (ω2 & lb & ? & ? & ?); eauto.
    exists <{ ω1 * ω2 }>, (la ⊔ lb). split_and!; eauto using otval.
    + eapply TPair; eauto.
    + eapply pared_equiv_trans; eauto.
      apply pared_equiv_prod; eauto using otval_lc, typing_type_lc.
  - apply tinv_boxedinj in Ht as [? Heq]; auto.
    exists ω, ⊥. split_and!; eauto using ovalty_otval, typing.
  - apply tinv_oif in Ht as (l1 & l2 & τ & κ & ? & H1 & H2 & ? & ? & ?); auto.
    edestruct IHHv1 as (ω1 & la & ? & ? & ?); eauto.
    edestruct IHHv2 as (ω2 & lb & ? & ? & ?); eauto.
    assert (ω1 = ω2). {
      eapply otval_equiv; eauto.
      eapply pared_equiv_trans; eauto using pared_equiv_sym. }
    subst. exists ω2, ⊤. split_and!; eauto using pared_equiv_trans.
    eapply TOIf; eauto using otval_kinding.
Qed.

Lemma typing_subst_gen Γ x lx τx s e l T e' T' :
  Σ; (<[x:=(lx, τx)]>Γ) ⊢ e :{l} T -> x ∉ fv τx ∪ tctx_fv Γ ->
  Σ; Γ ⊢ s :{lx} τx -> e' = subst x s e -> T' = subst x s T -> Σ; Γ ⊢ e' :{l} T'.
Proof. intros. subst. eapply typing_subst; eauto. Qed.

Lemma kinding_subst_gen Γ x lx τx s τ κ τ' :
  Σ; (<[x:=(lx, τx)]>Γ) ⊢ τ :: κ -> x ∉ fv τx ∪ tctx_fv Γ ->
  Σ; Γ ⊢ s :{lx} τx -> τ' = subst x s τ -> Σ; Γ ⊢ τ' :: κ.
Proof. intros. subst. eapply kinding_subst; eauto. Qed.

End support.

(* ---- J ---- *)

Section preservation.

Context (Σ : gctx) (Hty : gctx_typing Σ).

#[local] Hint Resolve hwf : core.
#[local] Hint Extern 3 (kinding _ ?Γ ?τ _) =>
  match goal with H : typing _ Γ _ _ τ |- _ => exact (regularity Σ Hty _ _ _ _ H) end : core.

Ltac oif_contra :=
  exfalso; match goal with H : Σ; _ ⊢ ~if _ then _ else _ :{⊥} _ |- _ =>
                             eapply oif_bot_contra; eauto end.

Ltac regul H := pose proof (regularity Σ Hty _ _ _ _ H).

Lemma body_of_typing Γ e l τ u : Σ; Γ ⊢ e :{l} τ^u -> body τ.
Proof. intros H. eapply body_of_lc_open. eapply typing_type_lc; eauto. Qed.

Lemma body_of_kinding Γ τ κ u : Σ; Γ ⊢ τ^u :: κ -> body τ.
Proof. intros H. eapply body_of_lc_open. eapply kinding_lc; eauto. Qed.

Lemma body_of_pi_typing Γ e l l2 τ1 τ2 : Σ; Γ ⊢ e :{l} Π:{l2}τ2, τ1 -> body τ1.
Proof.
  intros H. apply typing_type_lc in H; auto. inversion H; subst. exists L. auto.
Qed.

Lemma equiv_open_pared τ e e' : body τ -> Σ ⊢ e ⇛ e' -> Σ ⊢ τ^e' ≡ τ^e.
Proof. intros. apply pared_equiv_pared_r. apply pared_open_body; auto. Qed.

Ltac fresh_solve := split_fresh; set_solver.

Lemma Tr Γ e l l' T : Σ; Γ ⊢ e :{l'} T -> l' ⊑ l -> Σ; Γ ⊢ e :{l} T.
Proof. apply T_raise; auto. Qed.

Lemma Tcr Γ e l T T' κ : Σ; Γ ⊢ e :{l} T' -> Σ ⊢ T ⇛ T' -> Σ; Γ ⊢ T :: κ -> Σ; Γ ⊢ e :{l} T.
Proof. apply T_conv_r; auto. Qed.

Lemma ttlc Γ e l T : Σ; Γ ⊢ e :{l} T -> lc T.
Proof. apply typing_type_lc; auto. Qed.

Lemma T_raise_join_r Γ e l1 l2 T : Σ; Γ ⊢ e :{l2} T -> Σ; Γ ⊢ e :{l1 ⊔ l2} T.
Proof. intros. eapply Tr; eauto. Qed.

Lemma T_raise_join_l Γ e l1 l2 T : Σ; Γ ⊢ e :{l1} T -> Σ; Γ ⊢ e :{l1 ⊔ l2} T.
Proof. intros. eapply Tr; eauto. Qed.

Lemma T_raise_top Γ e l T : Σ; Γ ⊢ e :{l} T -> Σ; Γ ⊢ e :{⊤} T.
Proof. intros. eapply Tr; eauto. Qed.

(** ** Cases *)

Lemma pp_app Γ l1 l2 e1 e2 τ1 τ2 :
  Σ; Γ ⊢ e1 :{l1} Π:{l2}τ2, τ1 ->
  (forall e', Σ ⊢ e1 ⇛ e' -> Σ; Γ ⊢ e' :{l1} Π:{l2}τ2, τ1) ->
  Σ; Γ ⊢ e2 :{l2} τ2 ->
  (forall e', Σ ⊢ e2 ⇛ e' -> Σ; Γ ⊢ e' :{l2} τ2) ->
  Σ; Γ ⊢ e1 e2 :{l1} τ1^e2 ->
  forall e', Σ ⊢ e1 e2 ⇛ e' -> Σ; Γ ⊢ e' :{l1} τ1^e2.
Proof.
  intros H1 IH1 H2 IH2 Ho e' Hp. regul Ho. regul H1.
  assert (body τ1) by eauto using body_of_pi_typing.
  inversion Hp; subst.
  - (* RApp *)
    assert (Hab : Σ; Γ ⊢ \:{l}τ => e2' :{l1} Π:{l2}τ2, τ1). {
      apply IH1. eapply RCgrAbs; eauto using RRefl. }
    apply tinv_abs in Hab as (l1' & τ1' & κ & L' & Heq & ? & ? & Hb); auto.
    apply pi_equiv_inv in Heq as (-> & Heq1 & L'' & Heq2); auto.
    assert (Σ; Γ ⊢ e1' :{l2} τ) by (eapply T_conv; eauto using pared_equiv_sym).
    pick fresh y.
    assert (Σ; Γ ⊢ e2'^e1' :{l1'} τ1'^e1').
    { eapply (typing_subst_open _ _ y); [eauto | apply Hb; fresh_solve | fresh_solve | eauto]. }
    eapply Tr; eauto. eapply T_conv; eauto.
    eapply pared_equiv_trans; eauto.
    + eapply pared_equiv_open; eauto. eapply typing_lc; eauto.
    + eapply equiv_open_pared; eauto.
  - (* ROADT *)
    apply tinv_gvar in H1 as (? & ? & ? & ? & ? & ?); auto. congruence.
  - (* ROIfApp *)
    assert (Hif : Σ; Γ ⊢ ~if [b] then e1' else e2' :{l1} Π:{l2}τ2, τ1). {
      apply IH1. eapply RCgrIf; eauto using RRefl, lc. }
    apply tinv_oif in Hif as (la & lb & T & κ & ? & ? & ? & ? & Heq & ->); auto.
    eapply TOIf; eauto.
    + eapply T_conv; [eapply TApp; [eapply T_conv; eauto | eauto] | |]; eauto.
      eapply equiv_open_pared; eauto.
    + eapply T_conv; [eapply TApp; [eapply T_conv; eauto | eauto] | |]; eauto.
      eapply equiv_open_pared; eauto.
  - (* RCgrApp *)
    eapply T_conv; [eapply TApp; eauto | |]; eauto.
    eapply equiv_open_pared; eauto.
  - auto.
Qed.

Lemma pp_fun Γ x l τ e :
  Σ !! x = Some (DFun (l, τ) e) -> Σ; Γ ⊢ gvar x :{l} τ ->
  forall e', Σ ⊢ gvar x ⇛ e' -> Σ; Γ ⊢ e' :{l} τ.
Proof.
  intros H Ho e' Hp. inversion Hp; subst; auto.
  rewrite H in H1. simplify_eq.
  apply gctx_fun in H as [_ ?]; auto. apply typing_weaken_empty. auto.
Qed.

Lemma pp_abs Γ l1 l2 e τ1 τ2 κ L :
  (forall x, x ∉ L -> Σ; (<[x:=(l2, τ2)]>Γ) ⊢ e^x :{l1} τ1^x) ->
  (forall x, x ∉ L -> forall e', Σ ⊢ e^x ⇛ e' -> Σ; (<[x:=(l2, τ2)]>Γ) ⊢ e' :{l1} τ1^x) ->
  Σ; Γ ⊢ τ2 :: κ -> (forall T', Σ ⊢ τ2 ⇛ T' -> Σ; Γ ⊢ T' :: κ) ->
  Σ; Γ ⊢ \:{l2}τ2 => e :{l1} Π:{l2}τ2, τ1 ->
  forall e', Σ ⊢ \:{l2}τ2 => e ⇛ e' -> Σ; Γ ⊢ e' :{l1} Π:{l2}τ2, τ1.
Proof.
  intros H IH Hk IHk Ho e' Hp. regul Ho. inversion Hp; subst; auto.
  match goal with
  | Hτ : Σ ⊢ τ2 ⇛ ?τ', Hb : forall x, x ∉ ?L0 -> pared _ (open (EFVar x) e) (open (EFVar x) ?b) |- _ =>
      eapply Tcr with (T' := <{ Π:{l2}τ', τ1 }>);
      [ eapply TAbs with (L := L ∪ L0 ∪ dom Γ); [| eauto];
        intros x Hx; eapply typing_ctx_conv; eauto using pared_equiv_pared_r;
        [apply IH; [fresh_solve | apply Hb; fresh_solve] | fresh_solve]
      | eapply RCgrPi with (L := L); eauto; intros x Hx; apply RRefl;
        eapply ttlc; eauto
      | eauto ]
  end.
Qed.

Lemma pp_let Γ l1 l2 e1 e2 τ1 τ2 L :
  Σ; Γ ⊢ e1 :{l1} τ1 ->
  (forall e', Σ ⊢ e1 ⇛ e' -> Σ; Γ ⊢ e' :{l1} τ1) ->
  (forall x, x ∉ L -> Σ; (<[x:=(l1, τ1)]>Γ) ⊢ e2^x :{l2} τ2^x) ->
  (forall x, x ∉ L -> forall e', Σ ⊢ e2^x ⇛ e' -> Σ; (<[x:=(l1, τ1)]>Γ) ⊢ e' :{l2} τ2^x) ->
  Σ; Γ ⊢ let e1 in e2 :{l1 ⊔ l2} τ2^e1 ->
  forall e', Σ ⊢ let e1 in e2 ⇛ e' -> Σ; Γ ⊢ e' :{l1 ⊔ l2} τ2^e1.
Proof.
  intros H1 IH1 H2 IH2 Ho e' Hp. regul Ho.
  assert (body τ2). { pick fresh y. eapply (body_of_typing _ _ _ _ (EFVar y)). apply H2. fresh_solve. }
  inversion Hp; subst; auto.
  - pose proof (IH1 _ H5) as Ha. pick fresh y.
    apply T_raise_join_r.
    eapply T_conv; [| eapply equiv_open_pared; eauto | eauto].
    eapply (typing_subst_open _ _ y);
      [eauto | apply IH2; [fresh_solve | apply H7; fresh_solve] | fresh_solve | eauto].
  - eapply T_conv; [| eapply equiv_open_pared; eauto | eauto].
    eapply TLet with (L := L ∪ L0); [apply IH1; eauto | | reflexivity].
    intros x Hx. apply IH2; [fresh_solve |]. match goal with H : forall x, x ∉ L0 -> _ |- _ => apply H end. fresh_solve.
Qed.

Lemma pp_pair Γ l1 l2 e1 e2 τ1 τ2 :
  (forall e', Σ ⊢ e1 ⇛ e' -> Σ; Γ ⊢ e' :{l1} τ1) ->
  (forall e', Σ ⊢ e2 ⇛ e' -> Σ; Γ ⊢ e' :{l2} τ2) ->
  Σ; Γ ⊢ (e1, e2) :{l1 ⊔ l2} τ1 * τ2 ->
  forall e', Σ ⊢ (e1, e2) ⇛ e' -> Σ; Γ ⊢ e' :{l1 ⊔ l2} τ1 * τ2.
Proof.
  intros IH1 IH2 Ho e' Hp. inversion Hp; subst; auto.
  eapply TPair; eauto.
Qed.

Lemma pp_proj Γ l b e τ1 τ2 :
  Σ; Γ ⊢ e :{l} τ1 * τ2 ->
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} τ1 * τ2) ->
  Σ; Γ ⊢ π@b e :{l} ite b τ1 τ2 ->
  forall e', Σ ⊢ π@b e ⇛ e' -> Σ; Γ ⊢ e' :{l} ite b τ1 τ2.
Proof.
  intros H IH Ho e' Hp. regul Ho. regul H.
  apply kinv_prod in H1 as (κ' & ? & ? & ?); auto.
  inversion Hp; subst; auto.
  - (* RProj *)
    assert (Hpr : Σ; Γ ⊢ (e1', e2') :{l} τ1 * τ2) by (apply IH; eauto using pared).
    apply tinv_pair in Hpr as (la & lb & T1 & T2 & ? & ? & Heq & Hl); auto.
    apply prod_equiv_inv in Heq as [? ?]; auto.
    apply label_join_le in Hl as [? ?].
    destruct b; simpl; [eapply (Tr _ _ _ la) | eapply (Tr _ _ _ lb)]; eauto; eapply T_conv; eauto.
  - (* ROIfProj *)
    assert (Hif : Σ; Γ ⊢ ~if [b0] then e1' else e2' :{l} τ1 * τ2).
    { apply IH. eapply RCgrIf; eauto using RRefl, lc. }
    apply tinv_oif in Hif as (la & lb & T & κ & ? & ? & ? & ? & Heq & ->); auto.
    eapply TOIf; eauto; eapply TProj; eapply T_conv; eauto.
  - eapply TProj; eauto.
Qed.

Lemma pp_inj Γ l b e τ1 τ2 κ :
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} ite b τ1 τ2) ->
  Σ; Γ ⊢ τ1 + τ2 :: κ -> (forall T', Σ ⊢ τ1 + τ2 ⇛ T' -> Σ; Γ ⊢ T' :: κ) ->
  Σ; Γ ⊢ inj@b<τ1 + τ2> e :{l} τ1 + τ2 ->
  forall e', Σ ⊢ inj@b<τ1 + τ2> e ⇛ e' -> Σ; Γ ⊢ e' :{l} τ1 + τ2.
Proof.
  intros IH Hk IHk Ho e' Hp. inversion Hp; subst; auto.
  match goal with Hs : Σ ⊢ τ1 + τ2 ⇛ _ |- _ =>
    pose proof Hs as Hs'; apply pinv_sum in Hs' as (τ1' & τ2' & -> & ? & ?) end.
  match goal with Hs : Σ ⊢ τ1 + τ2 ⇛ _ |- _ => pose proof (IHk _ Hs) as Hk' end.
  pose proof Hk' as Hk''. apply kinv_sum in Hk'' as (κ' & ? & ? & ?); auto.
  eapply Tcr; [eapply TInj | |]; eauto.
  destruct b; eapply T_conv; eauto using pared_equiv_pared.
Qed.

Lemma subst_inj_open x v τ τ1 τ2 b :
  lc v -> x ∉ fv τ ∪ fv τ1 ∪ fv τ2 ->
  open <{ inj@b<τ1 + τ2> v }> τ = subst x v (open <{ inj@b<τ1 + τ2> x }> τ).
Proof.
  intros. rewrite subst_open by auto. simpl. rewrite decide_True by auto.
  rewrite !subst_fresh by set_solver. auto.
Qed.

Lemma pp_if Γ l1 l2 e0 e1 e2 τ κ :
  Σ; Γ ⊢ e0 :{⊥} 𝔹 ->
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} 𝔹) ->
  Σ; Γ ⊢ e1 :{l1} τ^(lit true) ->
  (forall e', Σ ⊢ e1 ⇛ e' -> Σ; Γ ⊢ e' :{l1} τ^(lit true)) ->
  Σ; Γ ⊢ e2 :{l2} τ^(lit false) ->
  (forall e', Σ ⊢ e2 ⇛ e' -> Σ; Γ ⊢ e' :{l2} τ^(lit false)) ->
  Σ; Γ ⊢ τ^e0 :: κ -> (forall T', Σ ⊢ τ^e0 ⇛ T' -> Σ; Γ ⊢ T' :: κ) ->
  Σ; Γ ⊢ if e0 then e1 else e2 :{l1 ⊔ l2} τ^e0 ->
  forall e', Σ ⊢ if e0 then e1 else e2 ⇛ e' -> Σ; Γ ⊢ e' :{l1 ⊔ l2} τ^e0.
Proof.
  intros H0 IH0 H1 IH1 H2 IH2 Hk IHk Ho e' Hp.
  assert (body τ) by (eapply body_of_typing; eauto).
  inversion Hp; subst; auto.
  - destruct b; simpl; [apply T_raise_join_l | apply T_raise_join_r]; eauto.
  - oif_contra.
  - eapply T_conv; [eapply TIf; eauto | eapply equiv_open_pared; eauto | eauto].
    apply IHk. apply pared_open_body; auto.
Qed.

Lemma pp_ifnodep Γ l0 l1 l2 e0 e1 e2 τ :
  Σ; Γ ⊢ e0 :{l0} 𝔹 ->
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{l0} 𝔹) ->
  Σ; Γ ⊢ e1 :{l1} τ ->
  (forall e', Σ ⊢ e1 ⇛ e' -> Σ; Γ ⊢ e' :{l1} τ) ->
  Σ; Γ ⊢ e2 :{l2} τ ->
  (forall e', Σ ⊢ e2 ⇛ e' -> Σ; Γ ⊢ e' :{l2} τ) ->
  Σ; Γ ⊢ if e0 then e1 else e2 :{l0 ⊔ l1 ⊔ l2} τ ->
  forall e', Σ ⊢ if e0 then e1 else e2 ⇛ e' -> Σ; Γ ⊢ e' :{l0 ⊔ l1 ⊔ l2} τ.
Proof.
  intros H0 IH0 H1 IH1 H2 IH2 Ho e' Hp. inversion Hp; subst; auto.
  - destruct b; simpl; eapply Tr; eauto; destruct l0, l1, l2; exact I.
  - assert (Hif : Σ; Γ ⊢ ~if [b] then e1' else e2' :{l0} 𝔹).
    { apply IH0. eapply RCgrIf; eauto using RRefl, lc. }
    apply tinv_oif in Hif as (la & lb & T & κ & ? & ? & ? & ? & Heq & ->); auto.
    eapply (Tr _ _ _ ⊤); [| destruct l1, l2; exact I].
    eapply TOIf; eauto; eapply TIfNoDep; eauto; try reflexivity;
      eapply T_conv; eauto; eapply (KBool _ _ false).
  - eapply TIfNoDep; eauto.
Qed.

Lemma pp_case Γ l1 l2 e0 e1 e2 τ1 τ2 τ κ L1 L2 :
  Σ; Γ ⊢ e0 :{⊥} τ1 + τ2 ->
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ1 + τ2) ->
  (forall x, x ∉ L1 -> Σ; (<[x:=(⊥, τ1)]>Γ) ⊢ e1^x :{l1} τ^(inl<τ1 + τ2> x)) ->
  (forall x, x ∉ L1 -> forall e', Σ ⊢ e1^x ⇛ e' ->
     Σ; (<[x:=(⊥, τ1)]>Γ) ⊢ e' :{l1} τ^(inl<τ1 + τ2> x)) ->
  (forall x, x ∉ L2 -> Σ; (<[x:=(⊥, τ2)]>Γ) ⊢ e2^x :{l2} τ^(inr<τ1 + τ2> x)) ->
  (forall x, x ∉ L2 -> forall e', Σ ⊢ e2^x ⇛ e' ->
     Σ; (<[x:=(⊥, τ2)]>Γ) ⊢ e' :{l2} τ^(inr<τ1 + τ2> x)) ->
  Σ; Γ ⊢ τ^e0 :: κ -> (forall T', Σ ⊢ τ^e0 ⇛ T' -> Σ; Γ ⊢ T' :: κ) ->
  Σ; Γ ⊢ case e0 of e1 | e2 :{l1 ⊔ l2} τ^e0 ->
  forall e', Σ ⊢ case e0 of e1 | e2 ⇛ e' -> Σ; Γ ⊢ e' :{l1 ⊔ l2} τ^e0.
Proof.
  intros H0 IH0 H1 IH1 H2 IH2 Hk IHk Ho e' Hp.
  assert (body τ). { pick fresh y. eapply (body_of_typing _ _ _ _ (EInj false true (ESum false τ1 τ2) (EFVar y))).
                     apply H1. fresh_solve. }
  pose proof (regularity _ Hty _ _ _ _ H0) as Hs.
  apply kinv_sum in Hs as (κs & ? & ? & _); auto.
  inversion Hp; subst; auto.
  - (* RCase *)
    rename τ0 into T.
    assert (Hi : Σ; Γ ⊢ inj@b<T> e0' :{⊥} τ1 + τ2) by (apply IH0; eauto using pared, RRefl).
    apply tinv_inj in Hi as (l' & T1 & T2 & κ' & -> & Hv & ? & Heq & Hl); auto.
    apply label_le_bot_inv in Hl. subst.
    pose proof Heq as Heq'. apply sum_equiv_inv in Heq' as (_ & ? & ?); auto.
    assert (lc e0') by eauto using typing_lc.
    pick fresh y.
    destruct b; simpl in *.
    + apply T_raise_join_l. eapply T_conv.
      * eapply (typing_subst_gen _ Hty) with (x := y).
        apply IH1. fresh_solve. eauto. fresh_solve.
        eapply T_conv; eauto. rewrite subst_intro by fresh_solve. auto.
        apply subst_inj_open; auto. fresh_solve.
      * apply pared_equiv_open_body; auto.
        apply pared_equiv_inj; eauto using ttlc, typing_lc, pared_lc_l, pared_equiv_sym.
        apply pared_equiv_pared_r. auto.
      * auto.
    + apply T_raise_join_r. eapply T_conv.
      * eapply (typing_subst_gen _ Hty) with (x := y).
        apply IH2. fresh_solve. eauto. fresh_solve.
        eapply T_conv; eauto. rewrite subst_intro by fresh_solve. auto.
        apply subst_inj_open; auto. fresh_solve.
      * apply pared_equiv_open_body; auto.
        apply pared_equiv_inj; eauto using ttlc, typing_lc, pared_lc_l, pared_equiv_sym.
        apply pared_equiv_pared_r. auto.
      * auto.
  - oif_contra.
  - eapply T_conv; [| eapply equiv_open_pared; eauto | eauto].
    match goal with
    | Ha : forall x, x ∉ ?La -> pared _ (open (EFVar x) e1) _,
      Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) e2) _ |- _ =>
        eapply TCase with (L1 := L1 ∪ La) (L2 := L2 ∪ Lb);
        [ eauto
        | intros x Hx; apply IH1; [fresh_solve | apply Ha; fresh_solve]
        | intros x Hx; apply IH2; [fresh_solve | apply Hb; fresh_solve]
        | apply IHk, pared_open_body; eauto
        | reflexivity ]
    end.
Qed.

Lemma pp_casenodep Γ l0 l1 l2 e0 e1 e2 τ1 τ2 τ κ L1 L2 :
  Σ; Γ ⊢ e0 :{l0} τ1 + τ2 ->
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{l0} τ1 + τ2) ->
  (forall x, x ∉ L1 -> Σ; (<[x:=(l0, τ1)]>Γ) ⊢ e1^x :{l1} τ) ->
  (forall x, x ∉ L1 -> forall e', Σ ⊢ e1^x ⇛ e' -> Σ; (<[x:=(l0, τ1)]>Γ) ⊢ e' :{l1} τ) ->
  (forall x, x ∉ L2 -> Σ; (<[x:=(l0, τ2)]>Γ) ⊢ e2^x :{l2} τ) ->
  (forall x, x ∉ L2 -> forall e', Σ ⊢ e2^x ⇛ e' -> Σ; (<[x:=(l0, τ2)]>Γ) ⊢ e' :{l2} τ) ->
  Σ; Γ ⊢ τ :: κ ->
  Σ; Γ ⊢ case e0 of e1 | e2 :{l0 ⊔ l1 ⊔ l2} τ ->
  forall e', Σ ⊢ case e0 of e1 | e2 ⇛ e' -> Σ; Γ ⊢ e' :{l0 ⊔ l1 ⊔ l2} τ.
Proof.
  intros H0 IH0 H1 IH1 H2 IH2 Hk Ho e' Hp.
  pose proof (regularity _ Hty _ _ _ _ H0) as Hs.
  apply kinv_sum in Hs as (κs & ? & ? & _); auto.
  inversion Hp; subst; auto.
  - (* RCase *)
    rename τ0 into T.
    assert (Hi : Σ; Γ ⊢ inj@b<T> e0' :{l0} τ1 + τ2) by (apply IH0; eauto using pared, RRefl).
    apply tinv_inj in Hi as (l' & T1 & T2 & κ' & -> & Hv & ? & Heq & Hl); auto.
    pose proof Heq as Heq'. apply sum_equiv_inv in Heq' as (_ & ? & ?); auto.
    pick fresh y.
    destruct b; simpl in *.
    + eapply (Tr _ _ _ l1); [| destruct l0, l1, l2; exact I].
      eapply (typing_subst_open_nodep _ _ y l0 τ1).
      1: apply hwf; auto. 1: apply IH1; [fresh_solve | apply H8; fresh_solve]. 1: fresh_solve.
      eapply Tr; [eapply T_conv; eauto | auto].
    + eapply (Tr _ _ _ l2); [| destruct l0, l1, l2; exact I].
      eapply (typing_subst_open_nodep _ _ y l0 τ2).
      1: apply hwf; auto. 1: apply IH2; [fresh_solve | apply H10; fresh_solve]. 1: fresh_solve.
      eapply Tr; [eapply T_conv; eauto | auto].
  - (* ROIfCase *)
    assert (Hif : Σ; Γ ⊢ ~if [b] then e1' else e2' :{l0} τ1 + τ2).
    { apply IH0. eapply RCgrIf; eauto using RRefl, lc. }
    apply tinv_oif in Hif as (la & lb & T & κ' & ? & ? & ? & ? & Heq & ->); auto.
    eapply (Tr _ _ _ ⊤); [| destruct l1, l2; exact I].
    eapply TOIf; eauto.
    + eapply TCaseNoDep with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3).
      * eapply Tr; [eapply T_conv; eauto | auto].
      * intros x Hx. apply IH1; [fresh_solve | apply H10; fresh_solve].
      * intros x Hx. apply IH2; [fresh_solve | apply H11; fresh_solve].
      * eauto.
      * reflexivity.
    + eapply TCaseNoDep with (L1 := L1 ∪ L0) (L2 := L2 ∪ L3).
      * eapply Tr; [eapply T_conv; eauto | auto].
      * intros x Hx. apply IH1; [fresh_solve | apply H10; fresh_solve].
      * intros x Hx. apply IH2; [fresh_solve | apply H11; fresh_solve].
      * eauto.
      * reflexivity.
  - match goal with
    | Ha : forall x, x ∉ ?La -> pared _ (open (EFVar x) e1) _,
      Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) e2) _ |- _ =>
        eapply TCaseNoDep with (L1 := L1 ∪ La) (L2 := L2 ∪ Lb);
        [ eauto
        | intros x Hx; apply IH1; [fresh_solve | apply Ha; fresh_solve]
        | intros x Hx; apply IH2; [fresh_solve | apply Hb; fresh_solve]
        | eauto
        | reflexivity ]
    end.
Qed.

Lemma pp_fold Γ l X e τ :
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} τ) ->
  Σ !! X = Some (DADT τ) ->
  Σ; Γ ⊢ fold<X> e :{l} gvar X ->
  forall e', Σ ⊢ fold<X> e ⇛ e' -> Σ; Γ ⊢ e' :{l} gvar X.
Proof. intros IH ? Ho e' Hp. inversion Hp; subst; eauto using typing. Qed.

Lemma pp_unfold Γ l X e τ :
  Σ !! X = Some (DADT τ) ->
  Σ; Γ ⊢ e :{l} gvar X ->
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} gvar X) ->
  Σ; Γ ⊢ unfold<X> e :{l} τ ->
  forall e', Σ ⊢ unfold<X> e ⇛ e' -> Σ; Γ ⊢ e' :{l} τ.
Proof.
  intros HX H IH Ho e' Hp.
  assert (Σ; Γ ⊢ τ :: *@P) by (apply kinding_weaken_empty; eapply gctx_adt; eauto).
  inversion Hp; subst; auto.
  - assert (Hf : Σ; Γ ⊢ fold<X'> e' :{l} gvar X) by (apply IH; eauto using pared).
    apply tinv_fold in Hf as (l' & τ' & HX' & ? & Heq & ?); auto.
    assert (X' = X) by (eapply adt_equiv; eauto). subst.
    rewrite HX in HX'. simplify_eq. eapply Tr; eauto.
  - assert (Hif : Σ; Γ ⊢ ~if [b] then e1' else e2' :{l} gvar X).
    { apply IH. eapply RCgrIf; eauto using RRefl, lc. }
    apply tinv_oif in Hif as (la & lb & T & κ & ? & ? & ? & ? & Heq & ->); auto.
    eapply TOIf; eauto; eapply TUnfold; eauto; eapply T_conv; eauto using kinding.
  - eapply TUnfold; eauto.
Qed.

Lemma pp_sec Γ l e :
  Σ; Γ ⊢ e :{l} 𝔹 ->
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} 𝔹) ->
  Σ; Γ ⊢ s𝔹 e :{l} ~𝔹 ->
  forall e', Σ ⊢ s𝔹 e ⇛ e' -> Σ; Γ ⊢ e' :{l} ~𝔹.
Proof.
  intros H IH Ho e' Hp. inversion Hp; subst; auto.
  - eapply Tr; eauto using typing.
  - assert (Hif : Σ; Γ ⊢ ~if [b] then e1' else e2' :{l} 𝔹).
    { apply IH. eapply RCgrIf; eauto using RRefl, lc. }
    apply tinv_oif in Hif as (la & lb & T & κ & ? & ? & ? & ? & Heq & ->); auto.
    eapply TOIf; eauto.
    + eapply TSec. eapply T_conv; eauto; eapply (KBool _ _ false).
    + eapply TSec. eapply T_conv; eauto; eapply (KBool _ _ false).
  - eapply TSec; eauto.
Qed.

Lemma pp_mux Γ e0 e1 e2 τ :
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} ~𝔹) ->
  (forall e', Σ ⊢ e1 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ) ->
  (forall e', Σ ⊢ e2 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ) ->
  Σ; Γ ⊢ τ :: *@O ->
  Σ; Γ ⊢ mux e0 e1 e2 :{⊥} τ ->
  forall e', Σ ⊢ mux e0 e1 e2 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ.
Proof.
  intros IH0 IH1 IH2 Hk Ho e' Hp. inversion Hp; subst; auto.
  - destruct b; eauto.
  - eapply TMux; eauto.
Qed.

Lemma pp_oinj Γ b e τ1 τ2 :
  Σ; Γ ⊢ e :{⊥} ite b τ1 τ2 ->
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{⊥} ite b τ1 τ2) ->
  Σ; Γ ⊢ τ1 ~+ τ2 :: *@O -> (forall T', Σ ⊢ τ1 ~+ τ2 ⇛ T' -> Σ; Γ ⊢ T' :: *@O) ->
  Σ; Γ ⊢ ~inj@b<τ1 ~+ τ2> e :{⊥} τ1 ~+ τ2 ->
  forall e', Σ ⊢ ~inj@b<τ1 ~+ τ2> e ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ1 ~+ τ2.
Proof.
  intros H IH Hk IHk Ho e' Hp. inversion Hp; subst; auto.
  - (* ROInj *)
    match goal with Hω : otval <{ τ1 ~+ τ2 }> |- _ => inversion Hω; subst end.
    eapply TBoxedInj. econstructor.
    + eapply oval_typing_ovalty; eauto. destruct b; auto.
    + destruct b; auto.
  - (* RCgrInj *)
    match goal with Hs : Σ ⊢ τ1 ~+ τ2 ⇛ _ |- _ =>
      pose proof Hs as Hs'; apply pinv_sum in Hs' as (τ1' & τ2' & -> & ? & ?);
      pose proof (IHk _ Hs) as Hk' end.
    pose proof Hk' as Hk''. apply kinv_osum in Hk'' as (? & ? & _); auto.
    eapply Tcr; [eapply TOInj | |]; eauto.
    destruct b; eapply T_conv; eauto using pared_equiv_pared.
Qed.

Lemma pp_oif Γ l1 l2 e0 e1 e2 τ κ :
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} ~𝔹) ->
  Σ; Γ ⊢ e1 :{l1} τ -> (forall e', Σ ⊢ e1 ⇛ e' -> Σ; Γ ⊢ e' :{l1} τ) ->
  Σ; Γ ⊢ e2 :{l2} τ -> (forall e', Σ ⊢ e2 ⇛ e' -> Σ; Γ ⊢ e' :{l2} τ) ->
  Σ; Γ ⊢ τ :: κ ->
  Σ; Γ ⊢ ~if e0 then e1 else e2 :{⊤} τ ->
  forall e', Σ ⊢ ~if e0 then e1 else e2 ⇛ e' -> Σ; Γ ⊢ e' :{⊤} τ.
Proof.
  intros IH0 H1 IH1 H2 IH2 Hk Ho e' Hp. inversion Hp; subst; auto.
  - destruct b; eapply Tr; eauto.
  - eapply TOIf; eauto.
Qed.

Lemma pp_ocase Γ l1 l2 e0 e1 e2 τ1 τ2 τ κ L1 L2 :
  Σ; Γ ⊢ e0 :{⊥} τ1 ~+ τ2 ->
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ1 ~+ τ2) ->
  (forall x, x ∉ L1 -> Σ; (<[x:=(⊥, τ1)]>Γ) ⊢ e1^x :{l1} τ) ->
  (forall x, x ∉ L1 -> forall e', Σ ⊢ e1^x ⇛ e' -> Σ; (<[x:=(⊥, τ1)]>Γ) ⊢ e' :{l1} τ) ->
  (forall x, x ∉ L2 -> Σ; (<[x:=(⊥, τ2)]>Γ) ⊢ e2^x :{l2} τ) ->
  (forall x, x ∉ L2 -> forall e', Σ ⊢ e2^x ⇛ e' -> Σ; (<[x:=(⊥, τ2)]>Γ) ⊢ e' :{l2} τ) ->
  Σ; Γ ⊢ τ :: κ ->
  Σ; Γ ⊢ ~case e0 of e1 | e2 :{⊤} τ ->
  forall e', Σ ⊢ ~case e0 of e1 | e2 ⇛ e' -> Σ; Γ ⊢ e' :{⊤} τ.
Proof.
  intros H0 IH0 H1 IH1 H2 IH2 Hk Ho e' Hp.
  pose proof (regularity _ Hty _ _ _ _ H0) as Hs.
  apply kinv_osum in Hs as (? & ? & _); auto.
  inversion Hp; subst; auto.
  - (* ROCase *)
    apply tinv_boxedinj in H0 as [Hov Heq]; auto.
    apply sum_equiv_inv in Heq as (_ & ? & ?); auto.
    inversion Hov; subst.
    match goal with
    | Ha : forall x, x ∉ ?La -> pared _ (open (EFVar x) e1) _,
      Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) e2) _ |- _ =>
        pick fresh y;
        eapply TOIf; [eapply TBoxedLit | | | eauto]; destruct b; simpl in *;
        first [ eapply (typing_subst_open_nodep _ _ y ⊥ τ1);
                [ apply hwf; auto | apply IH1; [fresh_solve | apply Ha; fresh_solve] | fresh_solve
                | eapply T_conv; [apply ovalty_typing; eauto | eauto | eauto] ]
              | eapply (typing_subst_open_nodep _ _ y ⊥ τ2);
                [ apply hwf; auto | apply IH2; [fresh_solve | apply Hb; fresh_solve] | fresh_solve
                | eapply T_conv; [apply ovalty_typing; eauto | eauto | eauto] ] ]
    end.
  - match goal with
    | Ha : forall x, x ∉ ?La -> pared _ (open (EFVar x) e1) _,
      Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) e2) _ |- _ =>
        eapply TOCase with (L1 := L1 ∪ La) (L2 := L2 ∪ Lb);
        [ eauto
        | intros x Hx; apply IH1; [fresh_solve | apply Ha; fresh_solve]
        | intros x Hx; apply IH2; [fresh_solve | apply Hb; fresh_solve]
        | eauto ]
    end.
Qed.

Lemma pp_tape Γ l e τ :
  Σ; Γ ⊢ e :{l} τ ->
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} τ) ->
  Σ; Γ ⊢ τ :: *@O ->
  Σ; Γ ⊢ tape e :{⊥} τ ->
  forall e', Σ ⊢ tape e ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ.
Proof.
  intros H IH Hk Ho e' Hp. inversion Hp; subst; auto.
  - (* RTapeOIf *)
    assert (Hif : Σ; Γ ⊢ ~if [b] then e1' else e2' :{l} τ).
    { apply IH. eapply RCgrIf; eauto using RRefl, lc. }
    apply tinv_oif in Hif as (la & lb & T & κ & ? & ? & ? & ? & Heq & ->); auto.
    eapply TMux; eauto; eapply TTape; eauto; eapply T_conv; eauto.
  - (* RTapePair *)
    assert (Hpr : Σ; Γ ⊢ (e1', e2') :{l} τ) by (apply IH; eauto using pared).
    apply tinv_pair in Hpr as (la & lb & T1 & T2 & Ht1 & Ht2 & Heq & _); auto.
    assert (lc T1) by (eapply ttlc; eauto). assert (lc T2) by (eapply ttlc; eauto).
    apply woval_otype in Ht1 as (ω1 & la' & ? & ? & ?); eauto using woval_pared.
    apply woval_otype in Ht2 as (ω2 & lb' & ? & ? & ?); eauto using woval_pared.
    eapply T_conv with (T' := <{ ω1 * ω2 }>).
    + eapply (TPair _ _ ⊥ ⊥).
      * eapply TTape; eauto using otval_kinding.
      * eapply TTape; eauto using otval_kinding.
      * reflexivity.
    + eapply pared_equiv_trans; eauto.
      apply pared_equiv_prod; eauto using otval_lc, ttlc.
    + auto.
  - apply tinv_unit in H; auto. eapply T_conv; eauto using typing.
  - apply tinv_boxedlit in H; auto. eapply T_conv; eauto using typing.
  - apply tinv_boxedinj in H as [? ?]; auto. eapply T_conv; eauto using typing.
  - eapply TTape; eauto.
Qed.

(** Kinding cases *)

Lemma pk_adt Γ X τ :
  Σ !! X = Some (DADT τ) -> forall T', Σ ⊢ gvar X ⇛ T' -> Σ; Γ ⊢ T' :: *@P.
Proof.
  intros H T' Hp. apply pinv_gvar in Hp; [subst; eauto using kinding | intros; congruence].
Qed.

Lemma pk_pi Γ l τ1 τ2 κ1 κ2 L :
  (forall x, x ∉ L -> Σ; (<[x:=(l, τ1)]>Γ) ⊢ τ2^x :: κ2) ->
  (forall x, x ∉ L -> forall T', Σ ⊢ τ2^x ⇛ T' -> Σ; (<[x:=(l, τ1)]>Γ) ⊢ T' :: κ2) ->
  Σ; Γ ⊢ τ1 :: κ1 -> (forall T', Σ ⊢ τ1 ⇛ T' -> Σ; Γ ⊢ T' :: κ1) ->
  forall T', Σ ⊢ Π:{l}τ1, τ2 ⇛ T' -> Σ; Γ ⊢ T' :: *@M.
Proof.
  intros H IH Hk IHk T' Hp. apply pinv_pi in Hp as (τ1' & τ2' & L' & -> & ? & ?).
  eapply KPi with (L := L ∪ L' ∪ dom Γ); eauto.
  intros x Hx. eapply kinding_ctx_conv; eauto using pared_equiv_pared_r.
  apply IH; [fresh_solve | auto with set_solver]. fresh_solve.
Qed.

Lemma pk_oadt Γ e' e τ X :
  Σ !! X = Some (DOADT τ e') ->
  Σ; Γ ⊢ e :{⊥} τ ->
  (forall e'', Σ ⊢ e ⇛ e'' -> Σ; Γ ⊢ e'' :{⊥} τ) ->
  forall T', Σ ⊢ (gvar X) e ⇛ T' -> Σ; Γ ⊢ T' :: *@O.
Proof.
  intros HX H IH T' Hp. inversion Hp; subst.
  - rewrite HX in H2. simplify_eq.
    apply gctx_oadt in HX as [_ (L & HL)]; auto.
    pick fresh y.
    eapply (kinding_subst_open _ _ y ⊥ τ'); [apply hwf; auto | | fresh_solve | eauto].
    eapply kinding_weaken. apply HL. fresh_solve.
    rewrite <- insert_empty. apply insert_mono. apply map_empty_subseteq.
  - match goal with Hg : Σ ⊢ gvar X ⇛ _ |- _ =>
      apply pinv_gvar in Hg; [subst | intros; congruence] end.
    eapply KOADT; eauto.
  - eapply KOADT; eauto.
Qed.

Lemma pk_if Γ e0 τ1 τ2 :
  Σ; Γ ⊢ e0 :{⊥} 𝔹 ->
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} 𝔹) ->
  Σ; Γ ⊢ τ1 :: *@O -> (forall T', Σ ⊢ τ1 ⇛ T' -> Σ; Γ ⊢ T' :: *@O) ->
  Σ; Γ ⊢ τ2 :: *@O -> (forall T', Σ ⊢ τ2 ⇛ T' -> Σ; Γ ⊢ T' :: *@O) ->
  forall T', Σ ⊢ if e0 then τ1 else τ2 ⇛ T' -> Σ; Γ ⊢ T' :: *@O.
Proof.
  intros H0 IH0 H1 IH1 H2 IH2 T' Hp. inversion Hp; subst.
  - destruct b; eauto.
  - oif_contra.
  - eapply KIf; eauto.
  - eapply KIf; eauto.
Qed.

Lemma pk_case Γ e0 τ1 τ2 τ1' τ2' L1 L2 :
  Σ; Γ ⊢ e0 :{⊥} τ1' + τ2' ->
  (forall e', Σ ⊢ e0 ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ1' + τ2') ->
  (forall x, x ∉ L1 -> Σ; (<[x:=(⊥, τ1')]>Γ) ⊢ τ1^x :: *@O) ->
  (forall x, x ∉ L1 -> forall T', Σ ⊢ τ1^x ⇛ T' -> Σ; (<[x:=(⊥, τ1')]>Γ) ⊢ T' :: *@O) ->
  (forall x, x ∉ L2 -> Σ; (<[x:=(⊥, τ2')]>Γ) ⊢ τ2^x :: *@O) ->
  (forall x, x ∉ L2 -> forall T', Σ ⊢ τ2^x ⇛ T' -> Σ; (<[x:=(⊥, τ2')]>Γ) ⊢ T' :: *@O) ->
  forall T', Σ ⊢ case e0 of τ1 | τ2 ⇛ T' -> Σ; Γ ⊢ T' :: *@O.
Proof.
  intros H0 IH0 H1 IH1 H2 IH2 T' Hp.
  pose proof (regularity _ Hty _ _ _ _ H0) as Hs.
  apply kinv_sum in Hs as (κs & ? & ? & _); auto.
  inversion Hp; subst.
  - (* RCase *)
    rename τ into T.
    assert (Hi : Σ; Γ ⊢ inj@b<T> e0' :{⊥} τ1' + τ2') by (apply IH0; eauto using pared, RRefl).
    apply tinv_inj in Hi as (l' & T1 & T2 & κ' & -> & Hv & ? & Heq & Hl); auto.
    apply label_le_bot_inv in Hl. subst.
    apply sum_equiv_inv in Heq as (_ & ? & ?); auto.
    pick fresh y.
    match goal with
    | Ha : forall x, x ∉ ?La -> pared _ (open (EFVar x) τ1) _,
      Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) τ2) _ |- _ =>
        destruct b; simpl in *;
        [ eapply (kinding_subst_open _ _ y ⊥ τ1');
          [ apply hwf; auto | apply IH1; [fresh_solve | apply Ha; fresh_solve] | fresh_solve
          | eapply T_conv; eauto ]
        | eapply (kinding_subst_open _ _ y ⊥ τ2');
          [ apply hwf; auto | apply IH2; [fresh_solve | apply Hb; fresh_solve] | fresh_solve
          | eapply T_conv; eauto ] ]
    end.
  - oif_contra.
  - match goal with
    | Ha : forall x, x ∉ ?La -> pared _ (open (EFVar x) τ1) _,
      Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) τ2) _ |- _ =>
        eapply KCase with (L1 := L1 ∪ La) (L2 := L2 ∪ Lb);
        [ eauto
        | intros x Hx; apply IH1; [fresh_solve | apply Ha; fresh_solve]
        | intros x Hx; apply IH2; [fresh_solve | apply Hb; fresh_solve] ]
    end.
  - eapply KCase; eauto.
Qed.

Lemma pk_let Γ e τ τ' L :
  Σ; Γ ⊢ e :{⊥} τ' ->
  (forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{⊥} τ') ->
  (forall x, x ∉ L -> Σ; (<[x:=(⊥, τ')]>Γ) ⊢ τ^x :: *@O) ->
  (forall x, x ∉ L -> forall T', Σ ⊢ τ^x ⇛ T' -> Σ; (<[x:=(⊥, τ')]>Γ) ⊢ T' :: *@O) ->
  forall T', Σ ⊢ let e in τ ⇛ T' -> Σ; Γ ⊢ T' :: *@O.
Proof.
  intros H IH H1 IH1 T' Hp. inversion Hp; subst.
  - match goal with
    | Ha : Σ ⊢ e ⇛ ?a, Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) τ) _ |- _ =>
        pick fresh y;
        eapply (kinding_subst_open _ _ y ⊥ τ');
        [ apply hwf; auto | apply IH1; [fresh_solve | apply Hb; fresh_solve] | fresh_solve
        | apply IH; exact Ha ]
    end.
  - match goal with
    | Hb : forall x, x ∉ ?Lb -> pared _ (open (EFVar x) τ) _ |- _ =>
        eapply KLet with (L := L ∪ Lb);
        [ eauto | intros x Hx; apply IH1; [fresh_solve | apply Hb; fresh_solve] ]
    end.
  - eapply KLet; eauto.
Qed.

End preservation.

(* ---- K ---- *)

Section main_preservation.

Context (Σ : gctx) (Hty : gctx_typing Σ).

#[local] Hint Resolve hwf : core.

Ltac atom_tac :=
  match goal with Hp : Σ ⊢ _ ⇛ _ |- _ =>
    inversion Hp; subst; eauto using typing, kinding end.

Lemma pared_preservation_ :
  (forall Γ e l T, Σ; Γ ⊢ e :{l} T -> forall e', Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} T) /\
  (forall Γ T κ, Σ; Γ ⊢ T :: κ -> forall T', Σ ⊢ T ⇛ T' -> Σ; Γ ⊢ T' :: κ).
Proof.
  apply typing_kinding_mutind; intros; subst;
  [ atom_tac | atom_tac | atom_tac
  | eapply pp_fun; eauto; econstructor; eauto
  | eapply pp_abs; eauto; econstructor; eauto
  | eapply pp_let; eauto; econstructor; eauto
  | eapply pp_app; eauto; econstructor; eauto
  | eapply pp_pair; eauto; econstructor; eauto
  | eapply pp_proj; eauto; econstructor; eauto
  | eapply pp_inj; eauto; econstructor; eauto
  | eapply pp_if; eauto; econstructor; eauto
  | eapply pp_ifnodep; eauto; econstructor; eauto
  | eapply pp_case; eauto; econstructor; eauto
  | eapply pp_casenodep; eauto; econstructor; eauto
  | eapply pp_fold; eauto; econstructor; eauto
  | eapply pp_unfold; eauto; econstructor; eauto
  | eapply pp_sec; eauto; econstructor; eauto
  | match goal with Hp : Σ ⊢ _ ⇛ _ |- _ => eapply pp_mux; [ .. | exact Hp] end; eauto; econstructor; eauto
  | eapply pp_oinj; eauto; econstructor; eauto
  | match goal with Hp : Σ ⊢ _ ⇛ _ |- _ => eapply pp_oif; [ .. | exact Hp] end; eauto; econstructor; eauto
  | eapply pp_ocase; eauto; econstructor; eauto
  | eapply pp_tape; eauto; econstructor; eauto
  | atom_tac | atom_tac
  | eapply TConv; eauto
  | eapply pk_adt; eauto
  | atom_tac | atom_tac
  | eapply pk_pi; eauto
  | match goal with Hp : Σ ⊢ _ * _ ⇛ _ |- _ =>
      apply pinv_prod in Hp as (?&?&->&?&?); eauto using kinding end
  | match goal with Hp : Σ ⊢ _ +{_} _ ⇛ _ |- _ =>
      apply pinv_sum in Hp as (?&?&->&?&?); eauto using kinding end
  | match goal with Hp : Σ ⊢ _ +{_} _ ⇛ _ |- _ =>
      apply pinv_sum in Hp as (?&?&->&?&?); eauto using kinding end
  | eapply pk_oadt; eauto
  | match goal with Hp : Σ ⊢ _ ⇛ _ |- _ => eapply pk_if; [ .. | exact Hp] end; eauto
  | eapply pk_case; eauto
  | eapply pk_let; eauto
  | eapply KSub; eauto ].
Qed.

Lemma pared_preservation Γ e l T e' :
  Σ; Γ ⊢ e :{l} T -> Σ ⊢ e ⇛ e' -> Σ; Γ ⊢ e' :{l} T.
Proof. intros. eapply pared_preservation_; eauto. Qed.

Lemma pared_kinding_preservation Γ T κ T' :
  Σ; Γ ⊢ T :: κ -> Σ ⊢ T ⇛ T' -> Σ; Γ ⊢ T' :: κ.
Proof. intros. eapply pared_preservation_; eauto. Qed.

Lemma rtc_kinding_preservation Γ T κ T' :
  Σ; Γ ⊢ T :: κ -> Σ ⊢ T ⇛* T' -> Σ; Γ ⊢ T' :: κ.
Proof. intros H1 H2. induction H2; eauto using pared_kinding_preservation. Qed.

Ltac lc_inv :=
  repeat match goal with
         | H : lc (_ _) |- _ => inversion H; subst; clear H
         | H : lc (_ _ _) |- _ => inversion H; subst; clear H
         | H : lc (_ _ _ _) |- _ => inversion H; subst; clear H
         | H : lc (_ _ _ _ _) |- _ => inversion H; subst; clear H
         end.

Lemma step_pared e e' : Σ ⊨ e -->! e' -> lc e -> Σ ⊢ e ⇛ e'.
Proof.
  induction 1; intros Hlc.
  all: try (match goal with H : lectx _ |- _ => destruct H end).
  all: try (match goal with H : ectx _ |- _ => destruct H end).
  all: lc_inv; eauto 6 with pj.
  Unshelve. all: exact ∅.
Qed.

Lemma preservation e e' l τ :
  Σ; ∅ ⊢ e :{l} τ -> Σ ⊨ e -->! e' -> Σ; ∅ ⊢ e' :{l} τ.
Proof.
  intros. eapply pared_preservation; eauto. apply step_pared; auto.
  eapply typing_lc; eauto.
Qed.

End main_preservation.

(* ---- L ---- *)

Section progress.

Context (Σ : gctx) (Hty : gctx_typing Σ).

#[local] Hint Resolve hwf : core.

Lemma equiv_rhead_neq e1 e2 h1 h2 :
  rhead e1 = Some h1 -> rhead e2 = Some h2 -> h1 <> h2 -> Σ ⊢ e1 ≡ e2 -> False.
Proof. intros. eapply H1. eapply rhead_equiv; eauto. Qed.

Ltac otval_destr :=
  repeat match goal with
  | H : ovalty _ ?ω |- _ =>
      lazymatch goal with _ : otval ω |- _ => fail | _ => idtac end;
      let Ho := fresh "Hot" in pose proof (ovalty_otval _ _ H) as Ho
  end;
  try match goal with
  | H : otval ?ω |- _ => is_var ω; inversion H; subst; clear H
  end.

Ltac head_contra :=
  exfalso;
  first
    [ match goal with
      | H : pared_equiv _ ?A ?B |- _ =>
          eapply (equiv_rhead_neq A B); [reflexivity | reflexivity | discriminate | exact H]
      end
    | match goal with
      | H : pared_equiv _ (EGVar ?X) ?B, HX : Σ !! ?X = Some (DADT _) |- _ =>
          eapply (adt_rhead_equiv Σ X _ B); [exact HX | reflexivity | exact H]
      end
    | match goal with
      | H : pared_equiv _ ?A (EGVar ?X), HX : Σ !! ?X = Some (DADT _) |- _ =>
          eapply (adt_rhead_equiv Σ X _ A); [exact HX | reflexivity | apply pared_equiv_sym; auto; exact H]
      end
    | match goal with
      | H : typing _ _ (EIte _ _ _ _) _ _ |- _ => eapply oif_bot_contra; eauto
      end ].

Ltac tinv_any Ht :=
  lazymatch type of Ht with
  | typing _ _ EUnitV _ _ => apply tinv_unit in Ht; [|auto]
  | typing _ _ (ELit _) _ _ => apply tinv_lit in Ht; [|auto]
  | typing _ _ (EBoxedLit _) _ _ => apply tinv_boxedlit in Ht; [|auto]
  | typing _ _ (EPair _ _) _ _ =>
      apply tinv_pair in Ht as (?&?&?&?&?&?&?&?); [|auto]
  | typing _ _ (EAbs _ _ _) _ _ =>
      apply tinv_abs in Ht as (?&?&?&?&?&?&?&?); [|auto]
  | typing _ _ (EInj _ _ _ _) _ _ =>
      apply tinv_inj in Ht as (?&?&?&?&?&?&?&?&?); [subst|auto]
  | typing _ _ (EFold _ _) _ _ =>
      apply tinv_fold in Ht as (?&?&?&?&?&?); [|auto]
  | typing _ _ (EBoxedInj _ _ _) _ _ =>
      apply tinv_boxedinj in Ht as [? ?]; [|auto]
  | typing _ _ (EIte _ _ _ _) _ _ => idtac
  end.

Ltac canon :=
  let Hv := fresh "Hv" in let Ht := fresh "Ht" in
  intros Hv Ht; inversion Hv; subst; tinv_any Ht; otval_destr;
  try solve [head_contra];
  try solve [match goal with H : ovalty (EBoxedInj _ _ _) _ |- _ => inversion H end];
  try solve [left; repeat eexists; eauto];
  try solve [right; repeat eexists; eauto];
  try solve [repeat eexists; eauto].

Lemma canonical_pi Γ v l l2 τ1 τ2 :
  wval v -> Σ; Γ ⊢ v :{l} Π:{l2}τ2, τ1 ->
  (exists l' τ e, v = <{ \:{l'}τ => e }>) \/
  (exists b v1 v2, v = <{ ~if [b] then v1 else v2 }> /\ wval v1 /\ wval v2).
Proof. canon. Qed.

Lemma canonical_bool Γ v l :
  wval v -> Σ; Γ ⊢ v :{l} 𝔹 ->
  (exists b, v = <{ lit b }>) \/
  (exists b v1 v2, v = <{ ~if [b] then v1 else v2 }> /\ wval v1 /\ wval v2).
Proof. canon. Qed.

Lemma canonical_obool Γ v :
  wval v -> Σ; Γ ⊢ v :{⊥} ~𝔹 -> exists b, v = <{ [b] }>.
Proof. canon. Qed.

Lemma canonical_prod Γ v l τ1 τ2 :
  wval v -> Σ; Γ ⊢ v :{l} τ1 * τ2 ->
  (exists v1 v2, v = <{ (v1, v2) }> /\ wval v1 /\ wval v2) \/
  (exists b v1 v2, v = <{ ~if [b] then v1 else v2 }> /\ wval v1 /\ wval v2).
Proof. canon. Qed.

Lemma canonical_sum Γ v l τ1 τ2 :
  wval v -> Σ; Γ ⊢ v :{l} τ1 + τ2 ->
  (exists b τ v', v = <{ inj@b<τ> v' }> /\ wval v') \/
  (exists b v1 v2, v = <{ ~if [b] then v1 else v2 }> /\ wval v1 /\ wval v2).
Proof.
  canon.
  all: match goal with H : Σ ⊢ _ +{_} _ ≡ _ +{_} _ |- _ =>
         apply sum_equiv_inv in H as [? _]; auto; discriminate end.
Qed.

Lemma canonical_osum Γ v τ1 τ2 :
  wval v -> Σ; Γ ⊢ v :{⊥} τ1 ~+ τ2 ->
  exists b ω v', v = <{ [inj@b<ω> v'] }> /\ ovalty v ω.
Proof.
  canon.
  all: try match goal with H : Σ ⊢ _ +{_} _ ≡ _ +{_} _ |- _ =>
         apply sum_equiv_inv in H as [? _]; auto; discriminate end.
Qed.

Lemma canonical_adt Γ v l X τ :
  Σ !! X = Some (DADT τ) ->
  wval v -> Σ; Γ ⊢ v :{l} gvar X ->
  (exists X' v', v = <{ fold<X'> v' }> /\ wval v') \/
  (exists b v1 v2, v = <{ ~if [b] then v1 else v2 }> /\ wval v1 /\ wval v2).
Proof. intros HX. canon. Qed.

End progress.

(* ---- M ---- *)

Section values.

Context (Σ : gctx) (Hty : gctx_typing Σ).

#[local] Hint Resolve hwf : core.

Lemma wval_val Γ e τ : wval e -> Σ; Γ ⊢ e :{⊥} τ -> val e.
Proof.
  intros Hv. revert τ. induction Hv; intros T Ht; eauto using val.
  - apply tinv_pair in Ht as (l1 & l2 & T1 & T2 & ? & ? & _ & Hl); auto.
    apply label_join_le in Hl as [Hl1 Hl2].
    apply label_le_bot_inv in Hl1. apply label_le_bot_inv in Hl2. subst.
    eauto using val.
  - apply tinv_inj in Ht as (l' & ? & ? & ? & -> & ? & _ & _ & Hl); auto.
    apply label_le_bot_inv in Hl. subst. eauto using val.
  - apply tinv_fold in Ht as (l' & ? & _ & ? & _ & Hl); auto.
    apply label_le_bot_inv in Hl. subst. eauto using val.
  - exfalso. eapply oif_bot_contra; eauto.
Qed.

Ltac hc :=
  exfalso;
  first
    [ match goal with
      | H : pared_equiv _ ?A ?B |- _ =>
          eapply (equiv_rhead_neq Σ A B); [reflexivity | reflexivity | discriminate | exact H]
      end
    | match goal with
      | H : pared_equiv _ (EGVar ?X) ?B, HX : Σ !! ?X = Some (DADT _) |- _ =>
          eapply (adt_rhead_equiv Σ X _ B); [exact HX | reflexivity | exact H]
      end ].

Lemma wval_oval Γ e ω : wval e -> Σ; Γ ⊢ e :{⊥} ω -> otval ω -> oval e.
Proof.
  intros Hv. revert ω. induction Hv; intros T Ht Hω; eauto using oval.
  - apply tinv_lit in Ht; auto. inversion Hω; subst; hc.
  - apply tinv_pair in Ht as (l1 & l2 & T1 & T2 & ? & ? & Heq & Hl); auto.
    apply label_join_le in Hl as [Hl1 Hl2].
    apply label_le_bot_inv in Hl1. apply label_le_bot_inv in Hl2. subst.
    inversion Hω; subst; try hc.
    apply prod_equiv_inv in Heq as [? ?]; auto.
    apply OVPair; [eapply (IHHv1 ω1) | eapply (IHHv2 ω2)]; auto;
      eapply T_conv; eauto using otval_kinding.
  - apply tinv_abs in Ht as (?&?&?&?&?&?&?&?); auto. inversion Hω; subst; hc.
  - apply tinv_inj in Ht as (?&?&?&?&->&?&?&Heq&?); auto. inversion Hω; subst; try hc.
  - apply tinv_fold in Ht as (?&?&?&?&?&?); auto. inversion Hω; subst; hc.
  - exfalso. eapply oif_bot_contra; eauto.
Qed.

Lemma kinding_O_rhead Γ c h :
  Σ; Γ ⊢ c :: *@O -> rhead c = Some h ->
  h = EUnitT \/ h = EBool true \/ h = EProd EUnitT EUnitT \/ h = ESum true EUnitT EUnitT.
Proof.
  intros Hk Hh. destruct c; simpl in Hh; simplify_eq; auto.
  all: first [ apply kinv_bool in Hk; auto; destruct l; auto; compute in Hk; discriminate
             | apply kinv_pi in Hk as (_ & _ & Hk); auto; compute in Hk; discriminate
             | destruct l; auto; apply kinv_sum in Hk as (_ & _ & _ & Hk); auto;
               compute in Hk; discriminate ].
Qed.

Lemma equiv_kinding_O Γ A τ :
  Σ; Γ ⊢ τ :: *@O -> Σ ⊢ A ≡ τ -> exists c, Σ ⊢ A ⇛* c /\ Σ; Γ ⊢ c :: *@O.
Proof.
  intros Hk Heq. apply pared_equiv_join in Heq as (c & ? & ?); auto.
  exists c. split; auto. eapply rtc_kinding_preservation; eauto.
Qed.

Ltac oc :=
  match goal with
  | Hk : kinding _ ?Γ ?τ _, Heq : pared_equiv _ ?A ?τ |- _ =>
      let c := fresh "c" in let Hc := fresh "Hc" in let Hck := fresh "Hck" in
      destruct (equiv_kinding_O _ _ _ Hk Heq) as (c & Hc & Hck);
      let Hr := fresh "Hr" in
      assert (Hr : rhead c = rhead A) by (eapply rhead_rtc; eauto; reflexivity);
      simpl in Hr;
      let Ho := fresh "Ho" in
      pose proof (kinding_O_rhead _ _ _ Hck Hr) as Ho;
      exfalso; destruct_or! Ho; discriminate
  end.

Lemma wval_woval Γ e l τ :
  wval e -> Σ; Γ ⊢ e :{l} τ -> Σ; Γ ⊢ τ :: *@O -> woval e.
Proof.
  intros Hv. revert l τ. induction Hv; intros l' T Ht Hk; eauto using woval.
  - apply tinv_lit in Ht; auto. oc.
  - apply tinv_pair in Ht as (l1 & l2 & T1 & T2 & ? & ? & Heq & _); auto.
    destruct (equiv_kinding_O _ _ _ Hk Heq) as (c & Hc & Hck).
    apply rtc_prod in Hc as (c1 & c2 & -> & ? & ?).
    apply kinv_prod in Hck as (κ' & ? & ? & ?); auto.
    assert (Σ; Γ ⊢ c1 :: *@O) by (eapply KSub; eauto).
    assert (Σ; Γ ⊢ c2 :: *@O) by (eapply KSub; eauto).
    constructor; [eapply (IHHv1 l1 c1) | eapply (IHHv2 l2 c2)]; auto;
      eapply T_conv; eauto using pared_equiv_rtc.
  - apply tinv_abs in Ht as (?&?&?&?&?&?&?&?); auto. oc.
  - apply tinv_inj in Ht as (?&?&?&?&->&?&?&?&?); auto. oc.
  - apply tinv_fold in Ht as (?&?&HX&?&Heq&?); auto.
    destruct (equiv_kinding_O _ _ _ Hk Heq) as (c & Hc & Hck).
    apply gvar_rtc in Hc; [| intros; congruence]. subst.
    apply kinv_gvar in Hck as (_ & Hck); auto. compute in Hck. discriminate.
  - apply tinv_oif in Ht as (l1 & l2 & τ' & κ & ? & ? & ? & ? & ? & ?); auto.
    constructor; [eapply (IHHv1 l1 T) | eapply (IHHv2 l2 T)]; auto; eapply T_conv; eauto.
Qed.

End values.

(* ---- N ---- *)

Section progress2.

Context (Σ : gctx) (Hty : gctx_typing Σ).

#[local] Hint Resolve hwf : core.

Ltac ctx C := right; eexists; eapply (SCtx _ C); [econstructor; eauto | eauto].

Ltac oifstep C := right; eexists; eapply (SOIf _ _ _ _ C); [constructor; eauto | eauto | eauto].

Lemma progress_ :
  (forall Γ e l τ, Σ; Γ ⊢ e :{l} τ -> Γ = ∅ -> wval e \/ exists e', Σ ⊨ e -->! e') /\
  (forall Γ τ κ, Σ; Γ ⊢ τ :: κ -> Γ = ∅ -> κ ⊑ KObliv -> otval τ \/ exists τ', Σ ⊨ τ -->! τ').
Proof.
  apply typing_kinding_mutind; intros; subst;
    repeat match goal with
           | H : ∅ = ∅ -> _ |- _ => specialize (H eq_refl)
           end.
  - (* TFVar *) rewrite lookup_empty in *. discriminate.
  - left. constructor.
  - left. constructor.
  - right. eexists. eapply SFun; eauto.
  - left. constructor.
  - (* TLet *)
    destruct H0 as [? | [? ?]].
    + right. eexists. eapply SLet; eauto.
    + ctx (fun x : expr => <{ let x in e2 }>).
  - (* TApp *)
    destruct H2 as [Hw2 | [? ?]]; [| ctx (fun x : expr => <{ e1 x }>)].
    destruct H0 as [Hw1 | [? ?]]; [| ctx (fun x : expr => <{ x e2 }>)].
    edestruct canonical_pi with (v := e1) as [(? & ? & ? & ->) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SApp; eauto.
    + oifstep (fun x : expr => <{ x e2 }>).
  - (* TPair *)
    destruct H0 as [Hw1 | [? ?]]; [| ctx (fun x : expr => <{ (x, e2) }>)].
    destruct H2 as [Hw2 | [? ?]]; [| ctx (fun x : expr => <{ (e1, x) }>)].
    left. constructor; auto.
  - (* TProj *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ π@b x }>)].
    edestruct canonical_prod with (v := e) as [(? & ? & -> & ? & ?) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SProj; eauto.
    + oifstep (fun x : expr => <{ π@b x }>).
  - (* TInj *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ inj@b<τ1 + τ2> x }>)].
    left. constructor; auto.
  - (* TIf *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ if x then e1 else e2 }>)].
    edestruct canonical_bool with (v := e0) as [(? & ->) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SIf.
    + oifstep (fun x : expr => <{ if x then e1 else e2 }>).
  - (* TIfNoDep *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ if x then e1 else e2 }>)].
    edestruct canonical_bool with (v := e0) as [(? & ->) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SIf.
    + oifstep (fun x : expr => <{ if x then e1 else e2 }>).
  - (* TCase *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ case x of e1 | e2 }>)].
    edestruct canonical_sum with (v := e0) as [(? & ? & ? & -> & ?) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SCase; eauto.
    + oifstep (fun x : expr => <{ case x of e1 | e2 }>).
  - (* TCaseNoDep *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ case x of e1 | e2 }>)].
    edestruct canonical_sum with (v := e0) as [(? & ? & ? & -> & ?) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SCase; eauto.
    + oifstep (fun x : expr => <{ case x of e1 | e2 }>).
  - (* TFold *)
    destruct H1 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ fold<X> x }>)].
    left. constructor; auto.
  - (* TUnfold *)
    destruct H1 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ unfold<X> x }>)].
    edestruct canonical_adt with (v := e) as [(? & ? & -> & ?) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SUnfold; eauto.
    + oifstep (fun x : expr => <{ unfold<X> x }>).
  - (* TSec *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ s𝔹 x }>)].
    edestruct canonical_bool with (v := e) as [(? & ->) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SSec.
    + oifstep (fun x : expr => <{ s𝔹 x }>).
  - (* TMux *)
    destruct H0 as [Hw0 | [? ?]]; [| ctx (fun x : expr => <{ mux x e1 e2 }>)].
    edestruct canonical_obool with (v := e0) as [bb ->]; eauto.
    destruct H2 as [Hw1 | [? ?]]; [| ctx (fun x : expr => <{ mux [bb] x e2 }>)].
    destruct H4 as [Hw2 | [? ?]]; [| ctx (fun x : expr => <{ mux [bb] e1 x }>)].
    right. eexists. eapply SMux; eauto.
  - (* TOInj *)
    destruct (H2 eq_refl) as [Hot | [? ?]];
      [| ctx (fun x : expr => <{ ~inj@b<x> e }>)].
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ ~inj@b<τ1 ~+ τ2> x }>)].
    inversion Hot; subst.
    right. eexists. eapply SOInj; eauto.
    eapply wval_oval; eauto. destruct b; auto.
  - (* TOIf *)
    destruct H0 as [Hw0 | [? ?]]; [| ctx (fun x : expr => <{ ~if x then e1 else e2 }>)].
    edestruct canonical_obool with (v := e0) as [bb ->]; eauto.
    destruct H2 as [Hw1 | [? ?]]; [| ctx (fun x : expr => <{ ~if [bb] then x else e2 }>)].
    destruct H4 as [Hw2 | [? ?]]; [| ctx (fun x : expr => <{ ~if [bb] then e1 else x }>)].
    left. constructor; auto.
  - (* TOCase *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ ~case x of e1 | e2 }>)].
    edestruct canonical_osum with (v := e0) as (b & ω & v & -> & Hov); eauto.
    inversion Hov; subst.
    assert (otval ω1 /\ otval ω2) as [? ?].
    { match goal with H : ovalty _ _ |- _ => apply ovalty_otval in H end.
      destruct b; simpl in *; auto. }
    destruct (ovalty_exists ω1) as [v1 ?]; auto.
    destruct (ovalty_exists ω2) as [v2 ?]; auto.
    right. eexists. eapply SOCase; eauto using ovalty_oval.
  - (* TTape *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ tape x }>)].
    assert (Hwo : woval e) by (eapply wval_woval; eauto).
    inversion Hwo; subst; right; eexists; econstructor; eauto.
  - left. constructor.
  - left. match goal with H : ovalty _ _ |- _ => pose proof (ovalty_oval _ _ H) as Ho end.
    inversion Ho; subst. constructor; auto.
  - (* TConv *) auto.
  - (* KADT *) compute in *. discriminate.
  - left. constructor.
  - destruct l; [left; constructor | compute in *; discriminate].
  - (* KPi *) compute in *. discriminate.
  - (* KProd *)
    destruct (H0 ltac:(assumption)) as [Ho1 | [? ?]]; [| ctx (fun x : expr => <{ x * τ2 }>)].
    destruct (H2 ltac:(assumption)) as [Ho2 | [? ?]]; [| ctx (fun x : expr => <{ τ1 * x }>)].
    left. constructor; auto.
  - (* KSum *) destruct κ; compute in *; discriminate.
  - (* KOSum *)
    destruct (H0 eq_refl) as [Ho1 | [? ?]]; [| ctx (fun x : expr => <{ x ~+ τ2 }>)].
    destruct (H2 eq_refl) as [Ho2 | [? ?]]; [| ctx (fun x : expr => <{ τ1 ~+ x }>)].
    left. constructor; auto.
  - (* KOADT *)
    destruct H1 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ (gvar X) x }>)].
    right. eexists. eapply SOADT; eauto.
  - (* KIf *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ if x then τ1 else τ2 }>)].
    edestruct canonical_bool with (v := e0) as [(? & ->) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SIf.
    + oifstep (fun x : expr => <{ if x then τ1 else τ2 }>).
  - (* KCase *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ case x of τ1 | τ2 }>)].
    edestruct canonical_sum with (v := e0) as [(? & ? & ? & -> & ?) | (? & ? & ? & -> & ? & ?)]; eauto.
    + right. eexists. eapply SCase; eauto.
    + oifstep (fun x : expr => <{ case x of τ1 | τ2 }>).
  - (* KLet *)
    destruct H0 as [Hw | [? ?]]; [| ctx (fun x : expr => <{ let x in τ }>)].
    right. eexists. eapply SLet; eauto.
  - (* KSub *) eauto using kind_le_trans.
Qed.

Lemma progress e l τ :
  Σ; ∅ ⊢ e :{l} τ -> wval e \/ exists e', Σ ⊨ e -->! e'.
Proof. intros. eapply progress_; eauto. Qed.

End progress2.


Definition stuck (Σ : gctx) (e : expr) : Prop :=
  nf (@step Σ) e /\ ¬val e.

Theorem soundness e Σ τ e' :
  Σ; e ▷ τ ->
  Σ ⊨ e -->* e' ->
  ¬(stuck Σ e').
Proof.
  intros [Hg Ht] Hs [Hnf Hnv].
  assert (Ht' : Σ; ∅ ⊢ e' :{⊥} τ). {
    clear Hnf Hnv. induction Hs; auto. apply IHHs. eapply preservation; eauto. }
  destruct (progress Σ Hg e' ⊥ τ Ht') as [Hw | Hst].
  - apply Hnv. eapply wval_val; eauto.
  - apply Hnf. exact Hst.
Qed.
