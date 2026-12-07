Set Implicit Arguments.

Require Import LibExtra.

Require Import Coq.Program.Equality.

Require Import AbstractSyntax TypingMode GeneralTyping OperationalSemantics HeapUpdate ConfigTyping Deref.

Require Import Equivalence Indep.

(* ===================== A_Rename ===================== *)

(* ---------- renaming of free variables ---------- *)

Definition rn_avar (f: var -> var) (a: avar) : avar :=
  match a with avar_b n => avar_b n | avar_f x => avar_f (f x) end.

Fixpoint rn_typ (f: var -> var) (T: typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (rn_dec f D)
  | typ_and T1 T2 => typ_and (rn_typ f T1) (rn_typ f T2)
  | typ_or T1 T2 => typ_or (rn_typ f T1) (rn_typ f T2)
  | typ_sel x L y => typ_sel (rn_avar f x) L (rn_avar f y)
  | typ_bnd T => typ_bnd (rn_typ f T)
  | typ_fun T1 T2 => typ_fun (rn_typ f T1) (rn_typ f T2)
  | typ_nocap => typ_nocap
  end
with rn_dec (f: var -> var) (D: dec) : dec :=
  match D with
  | dec_typ L T U => dec_typ L (rn_typ f T) (rn_typ f U)
  | dec_fld m T U => dec_fld m (rn_typ f T) (rn_typ f U)
  | dec_met m TC TZ TR => dec_met m (rn_typ f TC) (rn_typ f TZ) (rn_typ f TR)
  end.

Fixpoint rn_trm (f: var -> var) (t: trm) : trm :=
  match t with
  | trm_var a => trm_var (rn_avar f a)
  | trm_read v m => trm_read (rn_avar f v) m
  | trm_apply a b => trm_apply (rn_avar f a) (rn_avar f b)
  | trm_let t1 t2 => trm_let (rn_trm f t1) (rn_trm f t2)
  | trm_lit l t2 => trm_lit (rn_lit f l) (rn_trm f t2)
  | trm_write a m b => trm_write (rn_avar f a) m (rn_avar f b)
  | trm_call a m b => trm_call (rn_avar f a) m (rn_avar f b)
  end
with rn_lit (f: var -> var) (l: lit) : lit :=
  match l with
  | lit_fun T t => lit_fun (rn_typ f T) (rn_trm f t)
  | lit_obj T ds => lit_obj (rn_typ f T) (rn_defs f ds)
  end
with rn_def (f: var -> var) (d: def) : def :=
  match d with
  | def_typ L T => def_typ L (rn_typ f T)
  | def_fld m a => def_fld m (rn_avar f a)
  | def_met m t => def_met m (rn_trm f t)
  end
with rn_defs (f: var -> var) (ds: defs) : defs :=
  match ds with
  | defs_nil => defs_nil
  | defs_cons ds d => defs_cons (rn_defs f ds) (rn_def f d)
  end.

Definition rn_objctx (f: var -> var) (Go: objctx) : objctx :=
  match Go with
  | objctx_empty => objctx_empty
  | objctx_lit x T => objctx_lit (f x) (rn_typ f T)
  | objctx_heap y T => objctx_heap (f y) (rn_typ f T)
  end.

Scheme typ_mut := Induction for typ Sort Prop
with dec_mut := Induction for dec Sort Prop.
Combined Scheme typ_dec_mut from typ_mut, dec_mut.

Scheme trm_mut := Induction for trm Sort Prop
with lit_mut := Induction for lit Sort Prop
with def_mut := Induction for def Sort Prop
with defs_mut := Induction for defs Sort Prop.
Combined Scheme trm_all_mut from trm_mut, lit_mut, def_mut, defs_mut.

Lemma rn_open_avar: forall f k x a,
  rn_avar f (open_rec k x a) = open_rec k (f x) (rn_avar f a).
Proof.
  intros. destruct a; simpl; auto. case_if; auto.
Qed.

Lemma rn_open_td: forall f,
  (forall T k x, rn_typ f (open_rec k x T) = open_rec k (f x) (rn_typ f T)) /\
  (forall D k x, rn_dec f (open_rec_dec k x D) = open_rec_dec k (f x) (rn_dec f D)).
Proof.
  intros f. apply typ_dec_mut; intros; simpl in *; f_equal; auto;
   try apply rn_open_avar.
Qed.

Lemma rn_open_typ: forall f T k x,
  rn_typ f (open_rec k x T) = open_rec k (f x) (rn_typ f T).
Proof. intros. apply (proj1 (rn_open_td f)). Qed.

Lemma rn_open_all: forall f,
  (forall t k x, rn_trm f (open_rec k x t) = open_rec k (f x) (rn_trm f t)) /\
  (forall l k x, rn_lit f (open_rec_lit k x l) = open_rec_lit k (f x) (rn_lit f l)) /\
  (forall d k x, rn_def f (open_rec_def k x d) = open_rec_def k (f x) (rn_def f d)) /\
  (forall ds k x, rn_defs f (open_rec_defs k x ds) = open_rec_defs k (f x) (rn_defs f ds)).
Proof.
  intros f. apply trm_all_mut; intros; simpl in *; f_equal; auto;
   try apply rn_open_avar; try apply rn_open_typ.
Qed.

Lemma rn_open_trm: forall f t k x,
  rn_trm f (open_rec k x t) = open_rec k (f x) (rn_trm f t).
Proof. intros. apply (proj1 (rn_open_all f)). Qed.

Lemma rn_open_defs: forall f ds k x,
  rn_defs f (open_rec k x ds) = open_rec k (f x) (rn_defs f ds).
Proof. intros. apply (proj2 (proj2 (proj2 (rn_open_all f)))). Qed.

(* ---------- extensionality of renaming ---------- *)

Ltac in_solve := repeat (rewrite in_union); auto.

Lemma rn_ext_avar: forall f g a,
  (forall x, x \in fv a -> f x = g x) -> rn_avar f a = rn_avar g a.
Proof.
  intros. destruct a; simpl; auto. f_equal. apply H. simpl. rewrite in_singleton. auto.
Qed.

Lemma rn_ext_td: forall f g,
  (forall T, (forall x, x \in fv T -> f x = g x) -> rn_typ f T = rn_typ g T) /\
  (forall D, (forall x, x \in fv_dec D -> f x = g x) -> rn_dec f D = rn_dec g D).
Proof.
  intros f g. apply typ_dec_mut; intros; simpl in *; f_equal;
   try match goal with H: _ |- _ => apply H end;
   try (apply rn_ext_avar; intros; match goal with H: _ |- _ => apply H end);
   intros; try match goal with H: _ |- _ => apply H end; simpl; in_solve.
Qed.

Lemma rn_ext_typ: forall f g T,
  (forall x, x \in fv T -> f x = g x) -> rn_typ f T = rn_typ g T.
Proof. intros. apply (proj1 (rn_ext_td f g)). auto. Qed.

Lemma rn_ext_all: forall f g,
  (forall t, (forall x, x \in fv t -> f x = g x) -> rn_trm f t = rn_trm g t) /\
  (forall l, (forall x, x \in fv_lit l -> f x = g x) -> rn_lit f l = rn_lit g l) /\
  (forall d, (forall x, x \in fv_def d -> f x = g x) -> rn_def f d = rn_def g d) /\
  (forall ds, (forall x, x \in fv ds -> f x = g x) -> rn_defs f ds = rn_defs g ds).
Proof.
  intros f g. apply trm_all_mut; intros; simpl in *; f_equal;
   try match goal with H: _ |- _ => apply H end;
   try (apply rn_ext_avar; intros; match goal with H: _ |- _ => apply H end);
   try (apply rn_ext_typ; intros; match goal with H: _ |- _ => apply H end);
   intros; try match goal with H: _ |- _ => apply H end; simpl; in_solve.
Qed.

Lemma rn_ext_trm: forall f g t,
  (forall x, x \in fv t -> f x = g x) -> rn_trm f t = rn_trm g t.
Proof. intros. apply (proj1 (rn_ext_all f g)). auto. Qed.

Lemma rn_ext_defs: forall f g t,
  (forall x, x \in fv t -> f x = g x) -> rn_defs f t = rn_defs g t.
Proof. intros. apply (proj2 (proj2 (proj2 (rn_ext_all f g)))). auto. Qed.

Lemma rn_id_avar: forall a, rn_avar (fun x => x) a = a.
Proof. destruct a; auto. Qed.

Lemma rn_id_td:
  (forall T, rn_typ (fun x => x) T = T) /\ (forall D, rn_dec (fun x => x) D = D).
Proof. apply typ_dec_mut; intros; simpl; f_equal; auto; apply rn_id_avar. Qed.

Lemma rn_id_typ: forall T, rn_typ (fun x => x) T = T.
Proof. apply rn_id_td. Qed.

Lemma rn_id_all:
  (forall t, rn_trm (fun x => x) t = t) /\ (forall l, rn_lit (fun x => x) l = l) /\
  (forall d, rn_def (fun x => x) d = d) /\ (forall ds, rn_defs (fun x => x) ds = ds).
Proof. apply trm_all_mut; intros; simpl; f_equal; auto; try apply rn_id_avar; apply rn_id_typ. Qed.

Lemma rn_id_trm: forall t, rn_trm (fun x => x) t = t.
Proof. apply rn_id_all. Qed.

(* ===================== B_Weaken ===================== *)

Scheme ty_var_mut := Induction for ty_var Sort Prop
with subtyp_mut := Induction for subtyp Sort Prop
with ty_incap_mut := Induction for ty_incap Sort Prop.
Combined Scheme ty_var_subtyp_mut from ty_var_mut, subtyp_mut, ty_incap_mut.

Definition ctx_incl (G G': ctx) := forall v T, ctx_binds v T G -> ctx_binds v T G'.

Lemma ctx_incl_push: forall G G' x vk T,
  ctx_incl G G' -> ctx_incl (ctx_push G x vk T) (ctx_push G' x vk T).
Proof.
  unfold ctx_incl. introv H Hb. inversion Hb; subst.
  - constructor.
  - apply ctx_binds_n; auto.
Qed.

Lemma ctx_incl_hide: forall G G', ctx_incl G G' -> ctx_incl (ctx_hide G) (ctx_hide G').
Proof.
  unfold ctx_incl. introv H Hb. inversion Hb; subst. constructor. auto.
Qed.

Ltac ctor1 tac := first
  [ eapply ty_var_var; tac | eapply ty_rec_intro; tac | eapply ty_rec_elim; tac
  | eapply ty_var_and; tac | eapply ty_var_sub; tac | eapply ty_var_mut_top; tac
  | eapply subtyp_top; tac | eapply subtyp_bot; tac | eapply subtyp_refl; tac
  | eapply subtyp_trans; tac | eapply subtyp_and11; tac | eapply subtyp_and12; tac
  | eapply subtyp_and2; tac | eapply subtyp_or11; tac | eapply subtyp_or12; tac
  | eapply subtyp_or2; tac | eapply subtyp_fld; tac | eapply subtyp_typ; tac
  | eapply subtyp_sel2; tac | eapply subtyp_sel1; tac | eapply subtyp_fun; tac
  | eapply subtyp_met; tac | eapply subtyp_tyq; tac | eapply subtyp_typ_and; tac
  | eapply subtyp_dist; tac | eapply subtyp_nocap_bnd; tac | eapply subtyp_nocap_typ; tac
  | eapply subtyp_nocap_fld; tac | eapply subtyp_nocap_met; tac | eapply subtyp_nocap_fun; tac
  | eapply subtyp_nocap_mut_top_boundless; tac | eapply subtyp_nocap_mut_top_complement; tac
  | eapply subtyp_nocap_mut_bot; tac | eapply subtyp_mut_top; tac
  | eapply ty_incap_top; tac | eapply ty_incap_bot; tac | eapply ty_incap_typ; tac
  | eapply ty_incap_cap; tac | eapply ty_incap_met; tac | eapply ty_incap_fld; tac
  | eapply ty_incap_sel; tac | eapply ty_incap_rec; tac | eapply ty_incap_and; tac
  | eapply ty_incap_or; tac | eapply ty_incap_fun; tac | eapply ty_incap_nocap; tac ].

Section W1.
Context (typing_mode: Mode).

Lemma weaken1:
  (forall G Go e x T, @obj_typing _ (ty_var typing_mode) G Go e x T ->
     forall G', ctx_incl G G' -> @obj_typing _ (ty_var typing_mode) G' Go e x T) /\
  (forall G Go e T U, @subtyping (subtyp typing_mode) G Go e T U ->
     forall G', ctx_incl G G' -> @subtyping (subtyp typing_mode) G' Go e T U) /\
  (forall G Go e T U, @obj_ref_incap (ty_incap typing_mode) G Go e T U ->
     forall G', ctx_incl G G' -> @obj_ref_incap (ty_incap typing_mode) G' Go e T U).
Proof.
  apply ty_var_subtyp_mut; intros;
    ctor1 ltac:(solve [eauto 6 using ctx_incl_push]).
Qed.

End W1.

(* ===================== C0_Ctx ===================== *)

Fixpoint ctx_dom (G: ctx) : vars :=
  match G with
  | ctx_empty => \{}
  | ctx_push G v _ _ => ctx_dom G \u \{v}
  | ctx_stop G => ctx_dom G
  | ctx_hide G => ctx_dom G
  end.

Fixpoint ctx_fv (G: ctx) : vars :=
  match G with
  | ctx_empty => \{}
  | ctx_push G _ _ T => ctx_fv G \u fv T
  | ctx_stop G => ctx_fv G
  | ctx_hide G => ctx_fv G
  end.

Definition upd (f: var -> var) (x y: var) : var -> var :=
  fun v => If v = x then y else f v.

Lemma upd_eq: forall f x y, upd f x y x = y.
Proof. intros. unfold upd. case_if; auto. Qed.

Lemma upd_neq: forall f x y v, v <> x -> upd f x y v = f v.
Proof. intros. unfold upd. case_if; auto. Qed.

Lemma ctx_binds_dom: forall v T G, ctx_binds v T G -> v \in ctx_dom G.
Proof.
  introv H. induction H; simpl; try rewrite in_union; auto. right. rewrite in_singleton. auto.
Qed.

Lemma ctx_binds_fv: forall v T G, ctx_binds v T G -> forall y, y \in fv T -> y \in ctx_fv G.
Proof.
  introv H. induction H; simpl; intros; try rewrite in_union; auto.
Qed.

Lemma ctx_incl_push_fresh: forall G x vk T,
  x \notin ctx_dom G -> ctx_incl G (ctx_push G x vk T).
Proof.
  unfold ctx_incl. introv Hx Hb. apply ctx_binds_n; auto.
  intro; subst. apply Hx. eapply ctx_binds_dom; eauto.
Qed.

Lemma fv_open_avar: forall (a: avar) k x y, y \in fv (open_rec k x a) -> y \in fv a \/ y = x.
Proof.
  intros. destruct a as [n|v]; simpl in *; auto. destruct (classic (k = n)); [rewrite If_l in H | rewrite If_r in H]; auto; simpl in H; try rewrite in_singleton in H; try rewrite in_empty in H; tauto.
Qed.

Lemma fv_open_td:
  (forall (T: typ) k x y, y \in fv_typ (open_rec_typ k x T) -> y \in fv_typ T \/ y = x) /\
  (forall D k x y, y \in fv_dec (open_rec_dec k x D) -> y \in fv_dec D \/ y = x).
Proof.
  apply typ_dec_mut; intros; simpl in *; repeat rewrite in_union in *; auto;
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H
  | H: ?y \in fv_typ (open_rec_typ _ _ ?T), IH: forall k x y, y \in fv_typ (open_rec_typ k x ?T) -> _ |- _ =>
      destruct (IH _ _ _ H); clear H
  | H: ?y \in fv_dec (open_rec_dec _ _ ?T), IH: forall k x y, y \in fv_dec (open_rec_dec k x ?T) -> _ |- _ =>
      destruct (IH _ _ _ H); clear H
  | H: ?y \in fv (open_rec _ _ ?a) |- _ => destruct (fv_open_avar _ _ _ H); clear H
  end; tauto.
Qed.

Lemma fv_open_typ: forall (T: typ) k x y, y \in fv (open_rec k x T) -> y \in fv T \/ y = x.
Proof. apply fv_open_td. Qed.

Lemma notin_fv_open_typ: forall (T: typ) k x y, y \notin fv T -> y <> x -> y \notin fv (open_rec k x T).
Proof. introv H1 H2 H3. destruct (fv_open_typ _ _ _ H3); auto. Qed.

(* ===================== C1_Subst1 ===================== *)

Lemma rn_upd_notin: forall f x x' (T: typ), x \notin fv T -> rn_typ (upd f x x') T = rn_typ f T.
Proof.
  intros. apply rn_ext_typ. intros y Hy. apply upd_neq. intro; subst. auto.
Qed.

Lemma rn_upd_open: forall f x x' k (T: typ), x \notin fv T ->
  rn_typ (upd f x x') (open_rec k x T) = open_rec k x' (rn_typ f T).
Proof.
  intros. rewrite rn_open_typ. rewrite upd_eq. rewrite rn_upd_notin; auto.
Qed.

Lemma rn_upd2_open: forall f x x' y y' (T: typ), x \notin fv T -> y \notin fv T -> x <> y ->
  rn_typ (upd (upd f x x') y y') (open x (open_rec 1 y T)) = open x' (open_rec 1 y' (rn_typ f T)).
Proof.
  intros. rewrite rn_open_typ. rewrite rn_open_typ. rewrite upd_eq. rewrite upd_neq; auto.
  rewrite upd_eq. rewrite rn_upd_notin; auto. rewrite rn_upd_notin; auto.
Qed.

Ltac gather_all :=
  let A := gather_vars_with (fun x : vars => x) in
  let B := gather_vars_with (fun x : var => \{x}) in
  let C := gather_vars_with (fun x : ctx => ctx_dom x \u ctx_fv x) in
  let D := gather_vars_with (fun x : typ => fv x) in
  let E := gather_vars_with (fun x : trm => fv x) in
  let F := gather_vars_with (fun x : defs => fv x) in
  constr:(A \u B \u C \u D \u E \u F).

Ltac pick_fresh_all x := let L := gather_all in pick_fresh_gen L x.

(* ---------- equivalence ---------- *)

Lemma tyq_var_empty_gen: forall e (v1 v2: var), typing_equiv (A:=var) e v1 v2 -> e = empty -> v1 = v2.
Proof.
  introv H. induction H; intros; subst; auto.
  - false. eapply binds_empty_inv; eauto.
  - symmetry. auto.
  - transitivity v2; auto.
Qed.

Lemma tyq_var_empty: forall (v1 v2: var), typing_equiv (A:=var) empty v1 v2 -> v1 = v2.
Proof. intros. eapply tyq_var_empty_gen; eauto. Qed.

Lemma tyq_typ_rn: forall T1 T2, typing_equiv (A:=typ) empty T1 T2 ->
  forall f, typing_equiv (A:=typ) empty (rn_typ f T1) (rn_typ f T2).
Proof.
  introv H. remember (@empty var) as e. induction H; intros; subst; simpl.
  - destruct H; apply tyq_typ_nulary; constructor.
  - destruct H; apply tyq_typ_andor; auto; constructor.
  - apply tyq_typ_fun; auto. intro x'. pick_fresh_all x0.
    rewrite <- !(@rn_upd_open f x0 x'); auto.
  - apply tyq_typ_fld; auto.
  - apply tyq_typ_typ; intro x'; pick_fresh_all x0; rewrite <- !(@rn_upd_open f x0 x'); auto.
  - apply tyq_var_empty in H. subst. apply tyq_typ_sel.
  - apply tyq_typ_sel.
  - apply tyq_typ_bnd. intro x'. pick_fresh_all x0. rewrite <- !(@rn_upd_open f x0 x'); auto.
  - apply tyq_typ_met; auto.
    + intro x'. pick_fresh_all x0. rewrite <- !(@rn_upd_open f x0 x'); auto.
    + intros x' y'. pick_fresh_all x0. pick_fresh_all y0.
      rewrite <- !(@rn_upd2_open f x0 x' y0 y'); auto.
Qed.

Lemma tyq_typ_sym: forall T1 T2, typing_equiv (A:=typ) empty T1 T2 ->
  typing_equiv (A:=typ) empty T2 T1.
Proof.
  introv H. remember (@empty var) as e. induction H; subst.
  - apply tyq_typ_nulary; auto.
  - apply tyq_typ_andor; auto.
  - apply tyq_typ_fun; auto.
  - apply tyq_typ_fld; auto.
  - apply tyq_typ_typ; auto.
  - apply tyq_var_empty in H. subst. apply tyq_typ_sel.
  - apply tyq_typ_sel.
  - apply tyq_typ_bnd; auto.
  - apply tyq_typ_met; auto.
Qed.

(* ---------- independence under renaming ---------- *)

Ltac inv_indep :=
  match goal with H: typ_indep _ _ |- _ =>
    inversion H; subst; clear H;
    try match goal with Hn: typ_nulary _ |- _ => solve [inversion Hn] end
  end.

Lemma indep_rn_td: forall f,
  (forall T n, typ_indep (avar_b n) T -> typ_indep (avar_b n) (rn_typ f T)) /\
  (forall D n, typ_indep (avar_b n) (typ_rcd D) -> typ_indep (avar_b n) (rn_typ f (typ_rcd D))).
Proof.
  intros f. apply typ_dec_mut; intros; simpl in *;
    try solve [constructor; constructor]; try solve [eauto]; inv_indep;
    try solve [constructor; eauto].
  - apply typ_indep_sel; destruct a; destruct a0; simpl in *; auto; intro HH; inversion HH; subst; auto.
  - apply typ_indep_sel_normal; destruct a0; simpl in *; auto; intro HH; inversion HH; subst; auto.
Qed.

Lemma indep_rn: forall f T n, typ_indep (avar_b n) T -> typ_indep (avar_b n) (rn_typ f T).
Proof. intros. eapply (proj1 (indep_rn_td f)); eauto. Qed.

Lemma indep_rn_inv_td: forall f,
  (forall T n, typ_indep (avar_b n) (rn_typ f T) -> typ_indep (avar_b n) T) /\
  (forall D n, typ_indep (avar_b n) (rn_typ f (typ_rcd D)) -> typ_indep (avar_b n) (typ_rcd D)).
Proof.
  intros f. apply typ_dec_mut; intros; simpl in *;
    try solve [constructor; constructor]; try solve [eauto]; inv_indep;
    try solve [constructor; eauto].
  - apply typ_indep_sel; destruct a; destruct a0; simpl in *; auto; intro HH; inversion HH; subst; auto.
  - apply typ_indep_sel_normal; destruct a0; simpl in *; auto; intro HH; inversion HH; subst; auto.
Qed.

Lemma indep_rn_inv: forall f T n, typ_indep (avar_b n) (rn_typ f T) -> typ_indep (avar_b n) T.
Proof. intros. eapply (proj1 (indep_rn_inv_td f)); eauto. Qed.

(* ---------- renaming hypothesis on contexts ---------- *)

Section Subst1.
Context (typing_mode: Mode).

Definition SubH (G G': ctx) (f: var -> var) :=
  forall v T, ctx_binds v T G ->
    @obj_typing _ (ty_var typing_mode) G' objctx_empty empty (f v) (rn_typ f T).

Lemma weaken_var: forall G G' x T,
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty x T -> ctx_incl G G' ->
  @obj_typing _ (ty_var typing_mode) G' objctx_empty empty x T.
Proof. intros. eapply (proj1 (weaken1 typing_mode)); eauto. Qed.

Lemma SubH_push: forall G G' f x x' vk S S',
  SubH G G' f -> x \notin ctx_dom G \u ctx_fv G \u fv S -> x' \notin ctx_dom G' ->
  S' = rn_typ f S ->
  SubH (ctx_push G x vk S) (ctx_push G' x' vk S') (upd f x x').
Proof.
  introv H Hx Hx' HS. subst. intros v T Hb. inversion Hb; subst.
  - rewrite upd_eq. rewrite rn_upd_notin; auto. apply ty_var_var. constructor.
  - rewrite upd_neq; auto. rewrite rn_upd_notin.
    + eapply weaken_var; eauto. apply ctx_incl_push_fresh; auto.
    + intro Hin. apply Hx. rewrite !in_union. right; left. eapply ctx_binds_fv; eauto.
Qed.

Lemma SubH_upd: forall G G' f x x',
  SubH G G' f -> x \notin ctx_dom G \u ctx_fv G -> SubH G G' (upd f x x').
Proof.
  introv H Hx. intros v T Hb. rewrite upd_neq.
  - rewrite rn_upd_notin; auto. intro Hin. apply Hx. rewrite in_union. right.
    eapply ctx_binds_fv; eauto.
  - intro; subst. apply Hx. rewrite in_union. left. eapply ctx_binds_dom; eauto.
Qed.

Lemma SubH_push': forall G G' f x x' vk S S',
  SubH G G' f -> x \notin ctx_dom G \u ctx_fv G -> x' \notin ctx_dom G' ->
  S' = rn_typ (upd f x x') S ->
  SubH (ctx_push G x vk S) (ctx_push G' x' vk S') (upd f x x').
Proof.
  introv H Hx Hx' HS. subst. intros v T Hb. inversion Hb; subst.
  - rewrite upd_eq. apply ty_var_var. constructor.
  - rewrite upd_neq; auto. rewrite (@rn_upd_notin f x x' T).
    + eapply weaken_var; eauto. apply ctx_incl_push_fresh; auto.
    + intro Hin. apply Hx. rewrite !in_union. right. eapply ctx_binds_fv; eauto.
Qed.

End Subst1.

Section Subst1b.
Context (typing_mode: Mode).

Ltac spec_ihs G' f HS :=
  repeat match goal with
  | IH: _ = _ -> _ |- _ => specialize (IH eq_refl)
  | IH: forall G0 f0, SubH _ _ G0 f0 -> _ |- _ => specialize (IH G' f HS)
  end.

Lemma subst1:
  (forall G Go e x T, @obj_typing _ (ty_var typing_mode) G Go e x T -> e = empty ->
     forall G' f, SubH typing_mode G G' f ->
     @obj_typing _ (ty_var typing_mode) G' Go e (f x) (rn_typ f T)) /\
  (forall G Go e T U, @subtyping (subtyp typing_mode) G Go e T U -> e = empty ->
     forall G' f, SubH typing_mode G G' f ->
     @subtyping (subtyp typing_mode) G' Go e (rn_typ f T) (rn_typ f U)) /\
  (forall G Go e T U, @obj_ref_incap (ty_incap typing_mode) G Go e T U -> e = empty ->
     forall G' f, SubH typing_mode G G' f ->
     @obj_ref_incap (ty_incap typing_mode) G' Go e (rn_typ f T) (rn_typ f U)).
Proof.
  apply ty_var_subtyp_mut; intros; subst;
    try match goal with HS: SubH _ _ ?G' ?f |- _ => spec_ihs G' f HS end;
    simpl in *; rewrite ?rn_open_typ in *;
    try solve [ctor1 ltac:(solve [eauto using tyq_typ_rn, indep_rn])].
  all: match goal with H: SubH _ _ _ _ |- _ => rename H into HS end.
  - apply HS; auto.
  - match goal with Hi: forall _: mode_has_incap' _ = true, _ = _ -> _ |- _ => rename Hi into Hinc end.
    apply ty_rec_intro; eauto using indep_rn.
    intro h. specialize (Hinc h eq_refl G' f HS). rewrite rn_open_typ in Hinc. auto.
  - apply subtyp_typ; intro x';
    match goal with IH: forall x, _ = _ -> forall G0 f0, SubH _ _ G0 f0 -> _ |- _ =>
      pick_fresh_all x0; specialize (IH x0 eq_refl G' (upd f x0 x') (@SubH_upd typing_mode _ _ _ x0 x' HS ltac:(notin_solve)));
      rewrite !rn_upd_open in IH by notin_solve; solve [auto] end.
  - apply subtyp_fun with (L := L \u ctx_dom G'); auto.
    intros x' Hx'. pick_fresh_all x0.
    match goal with IH: forall x, x \notin L -> _ = _ -> _ |- _ =>
      specialize (IH x0 ltac:(notin_solve) eq_refl (ctx_push G' x' v_par (rn_typ f S2)) (upd f x0 x'));
      rewrite !rn_upd_open in IH by notin_solve; auto; apply IH; apply SubH_push; auto end.
  - apply subtyp_met with (L := L \u ctx_dom G'); auto.
    + intros x' Hx'. pick_fresh_all x0.
      match goal with IH: forall x, x \notin L -> _ = _ -> forall G0 f0, SubH _ (ctx_push _ x _ _) G0 f0 -> _ |- _ =>
        specialize (IH x0 ltac:(notin_solve) eq_refl (ctx_push G' x' v_par (rn_typ f TZ2)) (upd f x0 x'));
        rewrite !rn_upd_open in IH by notin_solve; auto; apply IH; apply SubH_push; auto end.
    + intros Hm Hi. apply indep_rn. match goal with Hs: mode_sef' _ = _ -> _ |- _ => apply Hs end; auto.
      eapply indep_rn_inv; eauto.
    + intros x' Hx' y' Hxy Hy'. pick_fresh_all x0. pick_fresh_all y0.
      match goal with IH: forall x, x \notin L -> forall y, y <> x -> y \notin L -> _ = _ -> _ |- _ =>
        specialize (IH x0 ltac:(notin_solve) y0 ltac:(notin_solve) ltac:(notin_solve) eq_refl
          (ctx_push (ctx_push G' x' v_par (rn_typ f TZ2)) y' v_recv (open x' (rn_typ f TC2)))
          (upd (upd f x0 x') y0 y'));
        rewrite !rn_upd2_open in IH by notin_solve; auto; apply IH end.
      apply SubH_push.
      * apply SubH_push; auto.
      * simpl. assert (y0 \notin fv (open x0 TC2)) by (apply notin_fv_open_typ; auto). auto.
      * simpl. auto.
      * rewrite rn_upd_open; auto.
Qed.

End Subst1b.

(* ===================== C2_Subst2 ===================== *)

Section Subst2.
Context (typing_mode: Mode).

Lemma subst_var: forall G G' f x T,
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty x T -> SubH typing_mode G G' f ->
  @obj_typing _ (ty_var typing_mode) G' objctx_empty empty (f x) (rn_typ f T).
Proof. intros. eapply (proj1 (subst1 typing_mode)); eauto. Qed.

Lemma subst_sub: forall G G' f T U,
  @subtyping (subtyp typing_mode) G objctx_empty empty T U -> SubH typing_mode G G' f ->
  @subtyping (subtyp typing_mode) G' objctx_empty empty (rn_typ f T) (rn_typ f U).
Proof. intros. eapply (proj1 (proj2 (subst1 typing_mode))); eauto. Qed.

Lemma subst_incap: forall G G' f T U,
  @obj_ref_incap (ty_incap typing_mode) G objctx_empty empty T U -> SubH typing_mode G G' f ->
  @obj_ref_incap (ty_incap typing_mode) G' objctx_empty empty (rn_typ f T) (rn_typ f U).
Proof. intros. eapply (proj2 (proj2 (subst1 typing_mode))); eauto. Qed.

Lemma subst_capbnd: forall C G Go e T U,
  @obj_cap_bnd C (ty_capbnd typing_mode C) G Go e T U -> Go = objctx_empty -> e = empty ->
  forall G' f, SubH typing_mode G G' f ->
  @obj_cap_bnd C (ty_capbnd typing_mode C) G' objctx_empty empty (rn_typ f T) (rn_typ f U).
Proof.
  introv H. induction H; intros; subst; simpl;
    try solve [constructor; eauto].
  - eapply ty_capbnd_sel.
    + match goal with HS: SubH _ _ _ _ |- _ => apply (subst_var H HS) end.
    + rewrite <- rn_open_typ. eauto.
Qed.

Lemma subst_vpa: forall x G T U G' f,
  viewpoint_adapt typing_mode x G objctx_empty empty T U -> SubH typing_mode G G' f ->
  viewpoint_adapt typing_mode (f x) G' objctx_empty empty (rn_typ f T) (rn_typ f U).
Proof.
  introv H HS. unfold viewpoint_adapt in *.
  destruct (mode_viewpoint_adaptation' typing_mode).
  - subst; auto.
  - inversion H; subst. simpl. constructor.
    + eapply subst_incap; eauto.
    + eapply subst_capbnd; eauto.
Qed.

End Subst2.

(* ===================== C3_Subst4 ===================== *)

Scheme ty_trm_mut := Induction for ty_trm Sort Prop
with ty_lit_mut := Induction for ty_lit Sort Prop
with ty_def_mut := Induction for ty_def Sort Prop
with ty_defs_mut := Induction for ty_defs Sort Prop.
Combined Scheme ty_trm_all_mut from ty_trm_mut, ty_lit_mut, ty_def_mut, ty_defs_mut.

Definition ofv (Go: objctx) : vars :=
  match Go with
  | objctx_empty => \{}
  | objctx_lit x T => \{x} \u fv T
  | objctx_heap y T => \{y} \u fv T
  end.

Ltac gather_all2 :=
  let A := gather_all in
  let B := gather_vars_with (fun x : objctx => ofv x) in
  constr:(A \u B).

Ltac pick_fresh_all2 x := let L := gather_all2 in pick_fresh_gen L x.

Lemma get_def_rn: forall f l ds,
  get_def l (rn_defs f ds) = match get_def l ds with Some d => Some (rn_def f d) | None => None end.
Proof.
  intros. induction ds; simpl; auto.
  assert (Hl: label_of (rn_def f d) = label_of d) by (destruct d; reflexivity).
  rewrite Hl. case_if; auto.
Qed.

Lemma defs_hasnt_rn: forall f ds l, defs_hasnt ds l -> defs_hasnt (rn_defs f ds) l.
Proof. unfold defs_hasnt. intros. rewrite get_def_rn. rewrite H. auto. Qed.

Lemma label_of_rn: forall f d, label_of (rn_def f d) = label_of d.
Proof. destruct d; reflexivity. Qed.

Section Subst4.
Context (typing_mode: Mode).

Definition VisH (G G': ctx) (f: var -> var) :=
  mode_visibility' typing_mode = mode_visibility_hide_method ->
  forall v, ctx_vis G v -> ctx_vis G' (f v).

Definition vhide (G: ctx) :=
  match mode_visibility' typing_mode with
  | mode_visibility_all => G
  | mode_visibility_hide_method => ctx_hide G
  end.

Definition recv_typ (Go: objctx) (xz xc: var) (TC: typ) :=
  match Go with
  | objctx_empty => open xz TC
  | objctx_lit x T => typ_and (open xz TC) (typ_and (open x T) (open xc T))
  | objctx_heap y T => typ_and (open xz TC) (typ_and (open y T) (open xc T))
  end.

Lemma ctx_obj_met_eq: forall G Go xz TZ xc TC,
  ctx_obj_met typing_mode G Go xz TZ xc TC =
  ctx_push (ctx_push (vhide (ctx_obj G Go)) xz v_par TZ) xc v_recv (recv_typ Go xz xc TC).
Proof. intros. destruct Go; reflexivity. Qed.

Lemma VisH_push: forall G G' f x x' vk S S',
  VisH G G' f -> VisH (ctx_push G x vk S) (ctx_push G' x' vk S') (upd f x x').
Proof.
  unfold VisH. introv H Hm Hv. inversion Hv; subst.
  - rewrite upd_eq. constructor.
  - rewrite upd_neq; auto. destruct (classic (f v = x')).
    + rewrite H0. constructor.
    + apply ctx_vis_n; auto.
Qed.

Lemma VisH_vhide: forall G G' f, VisH G G' f -> VisH (vhide G) (vhide G') f.
Proof.
  unfold VisH, vhide. introv H Hm. rewrite Hm. introv Hv. inversion Hv.
Qed.

Lemma SubH_vhide: forall G G' f, SubH typing_mode G G' f ->
  SubH typing_mode (vhide G) (vhide G') f.
Proof.
  unfold SubH, vhide. introv H Hb. destruct (mode_visibility' typing_mode); auto.
  inversion Hb; subst. eapply weaken_var; eauto.
  intros v0 T0 Hb0. constructor. auto.
Qed.

Lemma ctx_dom_vhide: forall G, ctx_dom (vhide G) = ctx_dom G.
Proof. unfold vhide. intros. destruct (mode_visibility' typing_mode); auto. Qed.

Lemma ctx_fv_vhide: forall G, ctx_fv (vhide G) = ctx_fv G.
Proof. unfold vhide. intros. destruct (mode_visibility' typing_mode); auto. Qed.

Definition ObjH (G: ctx) (Go: objctx) (G': ctx) (Go': objctx) (f: var -> var) :=
  SubH typing_mode (ctx_obj G Go) (ctx_obj G' Go') f /\
  VisH (ctx_obj G Go) (ctx_obj G' Go') f /\ Go' = rn_objctx f Go.

Lemma rn_upd2_notin: forall f x x' y y' (T: typ), x \notin fv T -> y \notin fv T ->
  rn_typ (upd (upd f x x') y y') T = rn_typ f T.
Proof.
  intros. apply rn_ext_typ. intros z Hz. rewrite !upd_neq; auto; intro; subst; auto.
Qed.

Lemma rn_recv: forall f Go xz xz' xc xc' TC,
  xz \notin ofv Go \u fv TC -> xc \notin ofv Go \u fv TC -> xz <> xc ->
  rn_typ (upd (upd f xz xz') xc xc') (recv_typ Go xz xc TC) =
  recv_typ (rn_objctx f Go) xz' xc' (rn_typ f TC).
Proof.
  intros. assert (E1: upd (upd f xz xz') xc xc' xz = xz') by (rewrite upd_neq; auto; apply upd_eq).
  assert (E2: upd (upd f xz xz') xc xc' xc = xc') by apply upd_eq.
  destruct Go as [|v T|v T]; simpl in *; rewrite ?rn_open_typ, ?E1, ?E2;
    rewrite ?(@rn_upd2_notin f xz xz' xc xc') by notin_solve; auto;
    rewrite (@upd_neq (upd f xz xz') xc xc' v) by notin_solve;
    rewrite (@upd_neq f xz xz' v) by notin_solve; auto.
Qed.

End Subst4.

Ltac ctor4 tac := first
  [ eapply ty_trm_var; tac | eapply ty_trm_apply; tac | eapply ty_trm_read; tac
  | eapply ty_trm_write; tac | eapply ty_trm_call; tac | eapply ty_trm_let; tac
  | eapply ty_trm_lit; tac | eapply ty_trm_sub; tac
  | eapply ty_lit_fun; tac | eapply ty_lit_obj; tac
  | eapply ty_def_typ; tac | eapply ty_def_fld; tac | eapply ty_def_met; tac
  | eapply ty_defs_one; tac | eapply ty_defs_cons; tac ].

Lemma rn_upd_notin_trm: forall f x x' (t: trm), x \notin fv t -> rn_trm (upd f x x') t = rn_trm f t.
Proof.
  intros. apply rn_ext_trm. intros y Hy. apply upd_neq. intro; subst. auto.
Qed.

Lemma rn_upd_open_trm: forall f x x' k (t: trm), x \notin fv t ->
  rn_trm (upd f x x') (open_rec k x t) = open_rec k x' (rn_trm f t).
Proof.
  intros. rewrite rn_open_trm. rewrite upd_eq. rewrite rn_upd_notin_trm; auto.
Qed.

Lemma rn_upd_open_defs: forall f x x' k (t: defs), x \notin fv t ->
  rn_defs (upd f x x') (open_rec k x t) = open_rec k x' (rn_defs f t).
Proof.
  intros. rewrite rn_open_defs. rewrite upd_eq. f_equal. apply rn_ext_defs.
  intros y Hy. apply upd_neq. intro; subst. auto.
Qed.

Lemma rn_upd2_open_trm: forall f x x' y y' (t: trm), x \notin fv t -> y \notin fv t -> x <> y ->
  rn_trm (upd (upd f x x') y y') (open x (open_rec 1 y t)) = open x' (open_rec 1 y' (rn_trm f t)).
Proof.
  intros. rewrite !rn_open_trm. rewrite upd_neq; auto. rewrite !upd_eq.
  f_equal. f_equal. apply rn_ext_trm. intros z Hz. rewrite !upd_neq; auto; intro; subst; auto.
Qed.

Lemma ctx_obj_fresh: forall x G Go, x \notin ctx_dom G \u ctx_fv G \u ofv Go ->
  x \notin ctx_dom (ctx_obj G Go) \u ctx_fv (ctx_obj G Go).
Proof.
  intros. destruct Go as [|v T|v T]; simpl in *; auto.
  all: assert (x \notin fv (open v T)) by (intro Hin; destruct (fv_open_typ _ _ _ Hin) as [Hi|Hi]; apply H; rewrite !in_union; rewrite ?in_singleton; auto 6).
  all: notin_solve.
Qed.

Lemma defs_hasnt_rn': forall f ds d, defs_hasnt ds (label_of d) ->
  defs_hasnt (rn_defs f ds) (label_of (rn_def f d)).
Proof. intros. rewrite label_of_rn. apply defs_hasnt_rn. auto. Qed.

Section Subst4b.
Context (typing_mode: Mode).

Ltac spec_ihs4 :=
  repeat match goal with
  | IH: _ = _ -> _ |- _ => specialize (IH eq_refl)
  | HS: SubH _ ?G ?G' ?f, HV: VisH _ ?G ?G' ?f, IH: forall G0 f0, SubH _ ?G G0 f0 -> _ |- _ =>
      specialize (IH G' f HS HV)
  | HO: ObjH _ ?G ?Go ?G' ?Go' ?f, IH: forall G0 Go0 f0, ObjH _ ?G ?Go G0 Go0 f0 -> _ |- _ =>
      specialize (IH G' Go' f HO)
  end.

Lemma VisH_app: forall G G' f x, VisH typing_mode G G' f ->
  (mode_visibility' typing_mode = mode_visibility_hide_method -> ctx_vis G x) ->
  (mode_visibility' typing_mode = mode_visibility_hide_method -> ctx_vis G' (f x)).
Proof. unfold VisH. auto. Qed.

Ltac pre4 :=
  repeat match goal with
  | H: @obj_typing var _ ?G objctx_empty empty ?x ?T, HS: SubH _ ?G ?G' ?f |- _ =>
      let H' := fresh "Hs" in pose proof (subst_var H HS) as H'; simpl in H';
      rewrite ?rn_open_typ in H'; clear H
  | H: @subtyping _ ?G objctx_empty empty ?T ?U, HS: SubH _ ?G ?G' ?f |- _ =>
      let H' := fresh "Hs" in pose proof (subst_sub H HS) as H'; simpl in H';
      rewrite ?rn_open_typ in H'; clear H
  | H: viewpoint_adapt _ ?x ?G objctx_empty empty ?T ?U, HS: SubH _ ?G ?G' ?f |- _ =>
      let H' := fresh "Hs" in pose proof (subst_vpa H HS) as H'; clear H
  | H: mode_visibility' _ = _ -> ctx_vis ?G ?x, HV: VisH _ ?G ?G' ?f |- _ =>
      let H' := fresh "Hv" in pose proof (VisH_app HV H) as H'; clear H
  | H: mode_has_mutability' _ = true -> @obj_typing var _ ?G objctx_empty empty ?x ?T,
    HS: SubH _ ?G ?G' ?f |- _ =>
      let H' := fresh "Hs" in assert (H': mode_has_mutability' typing_mode = true ->
        @obj_typing var _ G' objctx_empty empty (f x) T) by
        (let hm := fresh "hm" in intro hm; let HH := fresh "HH" in pose proof (subst_var (H hm) HS) as HH; simpl in HH; exact HH); clear H
  end.

Lemma rn_objlit: forall f T, rn_typ f (typ_objlit typing_mode T) = typ_objlit typing_mode (rn_typ f T).
Proof. intros. destruct (mode_objlit_refcaps' typing_mode); reflexivity. Qed.

Ltac push1 vk Ty :=
  let x' := fresh "x'" in let Hx' := fresh "Hx'" in let x0 := fresh "x0" in
  intros x' Hx'; pick_fresh_all2 x0;
  match goal with IH: forall x, x \notin _ -> _ = _ -> forall G0 f0, SubH _ (ctx_push _ x vk _) G0 f0 -> _,
    HS: SubH _ _ ?G' ?f |- _ =>
    specialize (IH x0 ltac:(notin_solve) eq_refl (ctx_push G' x' vk Ty) (upd f x0 x'));
    rewrite ?rn_upd_open_trm, ?rn_upd_open, ?rn_upd_notin in IH by notin_solve;
    apply IH; [apply SubH_push; [exact HS | notin_solve | notin_solve | auto] | apply VisH_push; auto] end.

Lemma subst4:
  (forall G Go e t T, @obj_typing _ (ty_trm typing_mode) G Go e t T -> e = empty ->
     forall G' f, SubH typing_mode G G' f -> VisH typing_mode G G' f ->
     @obj_typing _ (ty_trm typing_mode) G' Go e (rn_trm f t) (rn_typ f T)) /\
  (forall G Go e l T, @obj_typing _ (ty_lit typing_mode) G Go e l T -> e = empty ->
     forall G' f, SubH typing_mode G G' f -> VisH typing_mode G G' f ->
     @obj_typing _ (ty_lit typing_mode) G' Go e (rn_lit f l) (rn_typ f T)) /\
  (forall G Go e d D, @obj_dec_typing _ (ty_def typing_mode) G Go e d D -> e = empty ->
     forall G' Go' f, ObjH typing_mode G Go G' Go' f ->
     @obj_dec_typing _ (ty_def typing_mode) G' Go' e (rn_def f d) (rn_dec f D)) /\
  (forall G Go e ds T, @obj_typing _ (ty_defs typing_mode) G Go e ds T -> e = empty ->
     forall G' Go' f, ObjH typing_mode G Go G' Go' f ->
     @obj_typing _ (ty_defs typing_mode) G' Go' e (rn_defs f ds) (rn_typ f T)).
Proof.
  apply ty_trm_all_mut; intros; subst; spec_ihs4;
    repeat match goal with HO: ObjH _ _ _ _ _ _ |- _ =>
      let a := fresh "HS" in let b := fresh "HV" in let c := fresh "HE" in destruct HO as [a [b c]]; subst end;
    pre4; simpl in *; rewrite ?rn_open_typ in *; rewrite ?label_of_rn;
    try solve [ctor4 ltac:(solve [eauto using subst_var, subst_sub, subst_vpa, indep_rn,
      defs_hasnt_rn'])].
  all: try match goal with H: SubH _ _ _ _ |- _ => rename H into HS end.
  all: try match goal with H: VisH _ _ _ _ |- _ => rename H into HV end.
  - apply ty_trm_let with (L := L \u ctx_dom G') (T := rn_typ f T); [solve [eauto]|].
    push1 v_let (rn_typ f T).
  - apply ty_trm_lit with (L := L \u ctx_dom G') (T := rn_typ f T); [solve [eauto]|].
    push1 v_let (rn_typ f T).
  - apply ty_lit_fun with (L := L \u ctx_dom G'); auto.
    push1 v_par (rn_typ f T).
  - rewrite rn_objlit.
    (apply ty_lit_obj with (L := L \u ctx_dom G')); [| apply indep_rn; auto];
    intros x' Hx'; pick_fresh_all2 x0;
    match goal with IH: forall x, x \notin L -> _ = _ -> forall G0 Go0 f0, ObjH _ _ _ G0 Go0 f0 -> _ |- _ =>
      specialize (IH x0 ltac:(notin_solve) eq_refl G' (objctx_lit x' (rn_typ f T)) (upd f x0 x'));
      rewrite rn_upd_open_defs, rn_upd_open in IH by notin_solve; apply IH end.
    split; [|split]; simpl.
    + apply SubH_push'; [auto | notin_solve | notin_solve | rewrite rn_upd_open by notin_solve; auto].
    + apply VisH_push; auto.
    + rewrite upd_eq, rn_upd_notin by notin_solve; auto.
  - apply ty_def_typ with (L := L). intros x' Hx'. pick_fresh_all2 x0.
    match goal with IH: forall x, x \notin L -> typing_equiv _ _ _ |- _ =>
      pose proof (tyq_typ_rn (IH x0 ltac:(notin_solve)) (upd f x0 x')) as Hq end.
    rewrite !rn_upd_open in Hq by notin_solve. exact Hq.
  - apply ty_def_met with (L := L \u ctx_dom (ctx_obj G' (rn_objctx f Go))).
    intros xz' Hxz' xc' Hne Hxc'. pick_fresh_all2 xz0. pick_fresh_all2 xc0.
    assert (Fz := @ctx_obj_fresh xz0 G Go ltac:(notin_solve)).
    assert (Fc := @ctx_obj_fresh xc0 G Go ltac:(notin_solve)).
    match goal with IH: forall xz, xz \notin L -> forall xc, xc <> xz -> xc \notin L -> _ = _ -> _ |- _ =>
      specialize (IH xz0 ltac:(notin_solve) xc0 ltac:(notin_solve) ltac:(notin_solve) eq_refl
        (ctx_obj_met typing_mode G' (rn_objctx f Go) xz' (rn_typ f TZ) xc' (rn_typ f TC))
        (upd (upd f xz0 xz') xc0 xc'));
      rewrite rn_upd2_open_trm, rn_upd2_open in IH by notin_solve; apply IH end.
    all: rewrite !ctx_obj_met_eq.
    + apply SubH_push'.
      * apply SubH_push'.
        -- apply SubH_vhide; auto.
        -- rewrite ctx_dom_vhide, ctx_fv_vhide; notin_solve.
        -- rewrite ctx_dom_vhide; notin_solve.
        -- symmetry. apply rn_upd_notin. notin_solve.
      * simpl. rewrite ctx_dom_vhide, ctx_fv_vhide; notin_solve.
      * simpl. rewrite ctx_dom_vhide. notin_solve.
      * symmetry. apply rn_recv; notin_solve.
    + apply VisH_push. apply VisH_push. apply VisH_vhide. auto.
Qed.

End Subst4b.

(* ===================== D1_Prec ===================== *)

(* ---------- runtime typing contexts ---------- *)

Fixpoint ctx_of (H: list (var * typ)) : ctx :=
  match H with
  | nil => ctx_empty
  | cons (y, T) H' => ctx_push (ctx_of H') y v_let T
  end.

Lemma ctx_of_push: forall (H: env typ) y T, ctx_of (H & y ~ T) = ctx_push (ctx_of H) y v_let T.
Proof. intros. rewrite <- cons_to_push. reflexivity. Qed.

Lemma ctx_of_empty: ctx_of empty = ctx_empty.
Proof. rewrite empty_def. reflexivity. Qed.

Lemma ctx_of_binds: forall (H: env typ) v T, ctx_binds v T (ctx_of H) <-> binds v T H.
Proof.
  intros H. induction H as [|H x0 T0 IH] using env_ind; intros; rewrite ?ctx_of_push, ?ctx_of_empty; split; intros Hb.
  - inversion Hb.
  - false. eapply binds_empty_inv; eauto.
  - inversion Hb; subst. apply binds_push_eq. apply binds_push_neq; auto. apply IH. auto.
  - apply binds_push_inv in Hb. destruct Hb as [[? ?]|[? ?]]; subst.
    + constructor.
    + apply ctx_binds_n; auto. apply IH; auto.
Qed.

Lemma ctx_of_vis: forall (H: env typ) v, v \in dom H -> ctx_vis (ctx_of H) v.
Proof.
  intros H. induction H as [|H x0 T0 IH] using env_ind; intros v Hv;
    rewrite ?ctx_of_push, ?ctx_of_empty in *.
  - rewrite dom_empty in Hv. rewrite in_empty in Hv. false.
  - rewrite dom_push in Hv. rewrite in_union in Hv. destruct (classic (v = x0)).
    + subst. constructor.
    + apply ctx_vis_n; auto. apply IH. destruct Hv as [Hv|Hv]; auto.
      rewrite in_singleton in Hv. false.
Qed.

Lemma ctx_of_dom: forall (H: env typ) v, v \notin dom H -> v \notin ctx_dom (ctx_of H).
Proof.
  intros H. induction H as [|H x0 T0 IH] using env_ind; intros v Hv;
    rewrite ?ctx_of_push, ?ctx_of_empty in *; simpl.
  - intro Hin. rewrite in_empty in Hin. auto.
  - rewrite dom_push in Hv. assert (v \notin dom H) by notin_solve.
    assert (v <> x0) by notin_solve. specialize (IH _ H0). notin_solve.
Qed.

(* ---------- precise typing ---------- *)

Definition marker := typ_rcd (dec_typ (typ_label_refcap typ_refcap_mutability) typ_bot typ_bot).

Inductive pf (y: var) (P: typ) : typ -> Prop :=
| pf_refl: pf y P P
| pf_and1: forall T U, pf y P (typ_and T U) -> pf y P T
| pf_and2: forall T U, pf y P (typ_and T U) -> pf y P U
| pf_bnd: forall T, pf y P (typ_bnd T) -> pf y P (open y T).

Definition Prec (H: env typ) y T := exists P, binds y P H /\ pf y P T.

Inductive recd : typ -> Prop :=
| recd_one: forall D, recd (typ_rcd D)
| recd_cons: forall T D, recd T -> recd (typ_and T (typ_rcd D)).

Inductive subrec (R: typ) : typ -> Prop :=
| subrec_refl: subrec R R
| subrec_and1: forall T U, subrec R (typ_and T U) -> subrec R T
| subrec_and2: forall T U, subrec R (typ_and T U) -> subrec R U.

Definition dlabel (D: dec) : label :=
  match D with
  | dec_typ L _ _ => label_typ L
  | dec_fld a _ _ => label_fld a
  | dec_met m _ _ _ => label_met m
  end.

Definition RecOK (R: typ) := recd R /\
  (forall D1 D2, subrec R (typ_rcd D1) -> subrec R (typ_rcd D2) -> dlabel D1 = dlabel D2 -> D1 = D2) /\
  (forall L S U, subrec R (typ_rcd (dec_typ L S U)) -> S = U /\ exists A, L = typ_label_normal A).

Lemma recd_subrec: forall R X, subrec R X -> recd R -> recd X.
Proof.
  introv H. induction H; intros; auto.
  - specialize (IHsubrec H0). inversion IHsubrec; auto.
  - specialize (IHsubrec H0). inversion IHsubrec; subst. constructor.
Qed.

Lemma pf_fun: forall y S U T, pf y (typ_fun S U) T -> T = typ_fun S U.
Proof.
  introv H. induction H; auto; discriminate.
Qed.

Lemma pf_obj: forall y T0 M T, pf y (typ_and (typ_bnd T0) M) T -> recd (open y T0) ->
  (M = typ_top \/ M = marker) ->
  T = typ_and (typ_bnd T0) M \/ T = typ_bnd T0 \/ T = M \/ subrec (open y T0) T.
Proof.
  introv H Hr HM. induction H.
  - auto.
  - destruct IHpf as [E|[E|[E|E]]]; try discriminate.
    + inversion E; subst. auto.
    + destruct HM; subst; discriminate.
    + right; right; right. eapply subrec_and1; eauto.
  - destruct IHpf as [E|[E|[E|E]]]; try discriminate.
    + inversion E; subst. auto.
    + destruct HM; subst; discriminate.
    + right; right; right. eapply subrec_and2; eauto.
  - destruct IHpf as [E|[E|[E|E]]]; try discriminate.
    + inversion E; subst. right; right; right. constructor.
    + destruct HM; subst; discriminate.
    + apply recd_subrec in E; [inversion E | exact Hr].
Qed.

Section Shapes.
Context (typing_mode: Mode).

Definition objM :=
  match mode_objlit_refcaps' typing_mode with
  | mode_objlit_refcaps_none => typ_top
  | mode_objlit_refcaps_mutable => marker
  end.

Lemma typ_objlit_eq: forall T, typ_objlit typing_mode T = typ_and (typ_bnd T) objM.
Proof. intros. unfold objM. destruct (mode_objlit_refcaps' typing_mode); reflexivity. Qed.

Lemma objM_cases: objM = typ_top \/ objM = marker.
Proof. unfold objM. destruct (mode_objlit_refcaps' typing_mode); auto. Qed.

Definition ObjShape y P := exists T0, P = typ_and (typ_bnd T0) objM /\ RecOK (open y T0) /\ typ_indep_b 0 T0.
Definition FunShape P := exists S U, P = typ_fun S U /\ mode_has_fun' typing_mode = true.
Definition HShape (H: env typ) := forall y P, binds y P H -> ObjShape y P \/ FunShape P.

Context (H: env typ).
Context (HS: HShape H).

Lemma Prec_cases: forall y T, Prec H y T ->
  (exists T0, RecOK (open y T0) /\ typ_indep_b 0 T0 /\ binds y (typ_and (typ_bnd T0) objM) H /\
     (T = typ_and (typ_bnd T0) objM \/ T = typ_bnd T0 \/ T = objM \/ subrec (open y T0) T)) \/
  (exists S U, binds y (typ_fun S U) H /\ mode_has_fun' typing_mode = true /\ T = typ_fun S U).
Proof.
  introv [P [Hb Hp]]. destruct (HS Hb) as [[T0 [E [Hr Hi]]]|[S [U [E Hf]]]]; subst.
  - left. exists T0. splits; auto. apply pf_obj; auto. apply Hr. apply objM_cases.
  - right. exists S U. splits; auto. apply pf_fun in Hp. auto.
Qed.

Lemma Prec_shape: forall y T, Prec H y T ->
  (exists A B, T = typ_and A B) \/ (exists A, T = typ_bnd A) \/ T = typ_top \/
  (exists D, T = typ_rcd D) \/ (exists A B, T = typ_fun A B).
Proof.
  introv Hp. destruct (Prec_cases Hp) as [[T0 [Hr [Hi [Hb [E|[E|[E|E]]]]]]]|[S [U [Hb [Hf E]]]]];
    subst.
  - left; eauto.
  - right; left; eauto.
  - destruct objM_cases as [E|E]; rewrite E; unfold marker; [right; right; left | right; right; right; left]; eauto.
  - assert (Hrc: recd T) by (eapply recd_subrec; eauto; apply Hr).
    inversion Hrc; subst; [right; right; right; left | left]; eauto.
  - right; right; right; right; eauto.
Qed.

Ltac shape_contra := let Hp := fresh "Hp" in intro Hp; apply Prec_shape in Hp;
  repeat match goal with Hh: _ \/ _ |- _ => destruct Hh | Hh: exists _, _ |- _ => destruct Hh end; discriminate.

Lemma Prec_not_bot: forall y, ~ Prec H y typ_bot.
Proof. intros. shape_contra. Qed.
Lemma Prec_not_nocap: forall y, ~ Prec H y typ_nocap.
Proof. intros. shape_contra. Qed.
Lemma Prec_not_or: forall y A B, ~ Prec H y (typ_or A B).
Proof. intros. shape_contra. Qed.
Lemma Prec_not_sel: forall y a L b, ~ Prec H y (typ_sel a L b).
Proof. intros. shape_contra. Qed.

Lemma Prec_typ: forall y L S U, Prec H y (typ_rcd (dec_typ L S U)) ->
  S = U /\ ((L = typ_label_refcap typ_refcap_mutability /\ S = typ_bot /\ objM = marker) \/
            (exists A, L = typ_label_normal A)).
Proof.
  introv Hp. destruct (Prec_cases Hp) as [[T0 [Hr [Hi [Hb [E|[E|[E|E]]]]]]]|[S0 [U0 [Hb [Hf E]]]]];
    try discriminate.
  - destruct objM_cases as [E'|E']; rewrite E' in E; try discriminate. unfold marker in E.
    inversion E; subst. split; auto.
  - destruct Hr as [_ [_ Hr]].
    destruct (Hr _ _ _ E) as [? ?]. auto.
Qed.

Lemma Prec_obj_unique: forall y D1 D2,
  Prec H y (typ_rcd D1) -> Prec H y (typ_rcd D2) -> dlabel D1 = dlabel D2 -> D1 = D2.
Proof.
  introv Hp1 Hp2 Hl.
  destruct (Prec_cases Hp1) as [[T0 [Hr [Hi [Hb [E|[E|[E|E]]]]]]]|[S0 [U0 [Hb [Hf E]]]]];
    try discriminate;
  destruct (Prec_cases Hp2) as [[T0' [Hr' [Hi' [Hb' [E'|[E'|[E'|E']]]]]]]|[S0' [U0' [Hb' [Hf' E']]]]];
    try discriminate;
  try (pose proof (binds_functional Hb Hb') as EE; inversion EE; subst; clear EE).
  - rewrite <- E in E'. inversion E'. auto.
  - destruct Hr as [_ [_ Hr]].
    destruct objM_cases as [E0|E0]; rewrite E0 in E; try discriminate. unfold marker in E.
    inversion E; subst. destruct D2; simpl in Hl; inversion Hl; subst.
    destruct (Hr _ _ _ E') as [_ [A EA]]. discriminate.
  - destruct Hr as [_ [_ Hr]].
    destruct objM_cases as [E0|E0]; rewrite E0 in E'; try discriminate. unfold marker in E'.
    inversion E'; subst. destruct D1; simpl in Hl; inversion Hl; subst.
    destruct (Hr _ _ _ E) as [_ [A EA]]. discriminate.
  - destruct Hr as [_ [Hr _]]. auto.
Qed.

End Shapes.

(* ===================== D2_Tight ===================== *)

Notation mutL := (typ_label_refcap typ_refcap_mutability).

Section Tight.
Context (typing_mode: Mode).
Context (H: env typ).

Notation Gr := (ctx_of H).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).

Definition funstep S1 T1 S2 T2 :=
  gsub Gr S2 S1 /\ exists L, forall x, x \notin L ->
    gsub (ctx_push Gr x v_par S2) (open x T1) (open x T2).

Definition metstep TC1 TZ1 TR1 TC2 TZ2 TR2 :=
  gsub Gr TZ2 TZ1 /\ exists L,
    (forall x, x \notin L -> gsub (ctx_push Gr x v_par TZ2) (open x TC2) (open x TC1)) /\
    (forall x, x \notin L -> forall y, y <> x -> y \notin L ->
       gsub (ctx_met Gr x TZ2 y TC2) (open_met x y TR1) (open_met x y TR2)).

Definition bl := mode_top_nm' typing_mode = mode_top_nm_subtype.

Inductive sub_t : typ -> typ -> Prop :=
| st_top: forall T, sub_t T typ_top
| st_bot: forall T, sub_t typ_bot T
| st_refl: forall T, sub_t T T
| st_trans: forall S T U, sub_t S T -> sub_t T U -> sub_t S U
| st_and11: forall T U, sub_t (typ_and T U) T
| st_and12: forall T U, sub_t (typ_and T U) U
| st_and2: forall S T U, sub_t S T -> sub_t S U -> sub_t S (typ_and T U)
| st_or11: forall T U, sub_t T (typ_or T U)
| st_or12: forall T U, sub_t U (typ_or T U)
| st_or2: forall S T U, sub_t S T -> sub_t U T -> sub_t (typ_or S U) T
| st_fld: forall a T1 T2 U1 U2, sub_t T1 T2 -> sub_t U1 U2 ->
    sub_t (typ_rcd (dec_fld a T2 U1)) (typ_rcd (dec_fld a T1 U2))
| st_typ: forall A S1 T1 S2 T2,
    (forall x, sub_t (open x S2) (open x S1)) -> (forall x, sub_t (open x T1) (open x T2)) ->
    sub_t (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))
| st_sel2: forall x A y S T, Prec H x (typ_rcd (dec_typ A S T)) ->
    sub_t (open y S) (typ_sel (avar_f x) A (avar_f y))
| st_sel1: forall x A y S T, Prec H x (typ_rcd (dec_typ A S T)) ->
    sub_t (typ_sel (avar_f x) A (avar_f y)) (open y T)
| st_fun: forall S1 T1 S2 T2, mode_has_fun' typing_mode = true -> funstep S1 T1 S2 T2 -> sub_t (typ_fun S1 T1) (typ_fun S2 T2)
| st_met: forall m TC1 TZ1 TR1 TC2 TZ2 TR2, metstep TC1 TZ1 TR1 TC2 TZ2 TR2 ->
    (mode_sef' typing_mode = mode_sef_guarantee -> typ_indep_b 0 TC2 -> typ_indep_b 0 TC1) ->
    sub_t (typ_rcd (dec_met m TC1 TZ1 TR1)) (typ_rcd (dec_met m TC2 TZ2 TR2))
| st_tyq: forall T1 T2, typing_equiv (A:=typ) empty T1 T2 -> sub_t T1 T2
| st_typ_and: forall A S1 T1 S2 T2,
    sub_t (typ_and (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2)))
          (typ_rcd (dec_typ A (typ_or S1 S2) (typ_and T1 T2)))
| st_dist: forall T1 T2 T3,
    sub_t (typ_and T1 (typ_or T2 T3)) (typ_or (typ_and T1 T2) (typ_and T1 T3))
| st_nocap_bnd: forall T, sub_t typ_nocap (typ_bnd T)
| st_nocap_typ: forall A T1 T2, sub_t typ_nocap (typ_rcd (dec_typ (typ_label_normal A) T1 T2))
| st_nocap_fld: forall a T1 T2, sub_t typ_nocap (typ_rcd (dec_fld a T1 T2))
| st_nocap_met: forall a TC TZ TR, sub_t typ_nocap (typ_rcd (dec_met a TC TZ TR))
| st_nocap_fun: forall TZ TR, mode_has_fun' typing_mode = true -> sub_t typ_nocap (typ_fun TZ TR)
| st_bl: forall T1 T2, bl ->
    sub_t typ_top (typ_or typ_nocap (typ_rcd (dec_typ mutL T1 T2)))
| st_compl: mode_top_nm' typing_mode = mode_top_nm_complement ->
    sub_t typ_top (typ_or typ_nocap marker)
| st_compl_bot: mode_top_nm' typing_mode = mode_top_nm_complement ->
    sub_t (typ_and typ_nocap marker) typ_bot
| st_mut_top: mode_mut_top' typing_mode = mode_mut_top_subtype ->
    sub_t typ_top (typ_rcd (dec_typ mutL typ_bot typ_top)).

Inductive view := VR | VN | VM.

Definition nocap_super (T: typ) :=
  (exists U, T = typ_bnd U) \/ (exists A T1 T2, T = typ_rcd (dec_typ (typ_label_normal A) T1 T2)) \/
  (exists a T1 T2, T = typ_rcd (dec_fld a T1 T2)) \/
  (exists a TC TZ TR, T = typ_rcd (dec_met a TC TZ TR)) \/ (exists T1 T2, T = typ_fun T1 T2).

Inductive Inv : view -> var -> typ -> Prop :=
| i_prec: forall k y T, Prec H y T -> Inv k y T
| i_top: forall k y, Inv k y typ_top
| i_and: forall k y T U, Inv k y T -> Inv k y U -> Inv k y (typ_and T U)
| i_or1: forall k y T U, Inv k y T -> Inv k y (typ_or T U)
| i_or2: forall k y T U, Inv k y U -> Inv k y (typ_or T U)
| i_bl1: forall y T U, Inv VN y T -> Inv VM y U -> Inv VR y (typ_or T U)
| i_bl2: forall y T U, Inv VM y T -> Inv VN y U -> Inv VR y (typ_or T U)
| i_fld: forall k y a S1 T1 S2 T2, Inv k y (typ_rcd (dec_fld a S1 T1)) ->
    sub_t S2 S1 -> sub_t T1 T2 -> Inv k y (typ_rcd (dec_fld a S2 T2))
| i_typ: forall k y A S1 T1 S2 T2, Inv k y (typ_rcd (dec_typ A S1 T1)) ->
    (forall x, sub_t (open x S2) (open x S1)) -> (forall x, sub_t (open x T1) (open x T2)) ->
    Inv k y (typ_rcd (dec_typ A S2 T2))
| i_typ_and: forall k y A S1 T1 S2 T2,
    Inv k y (typ_rcd (dec_typ A S1 T1)) -> Inv k y (typ_rcd (dec_typ A S2 T2)) ->
    Inv k y (typ_rcd (dec_typ A (typ_or S1 S2) (typ_and T1 T2)))
| i_met: forall k y m TC1 TZ1 TR1 TC2 TZ2 TR2, Inv k y (typ_rcd (dec_met m TC1 TZ1 TR1)) ->
    metstep TC1 TZ1 TR1 TC2 TZ2 TR2 -> Inv k y (typ_rcd (dec_met m TC2 TZ2 TR2))
| i_fun: forall k y S1 T1 S2 T2, Inv k y (typ_fun S1 T1) -> funstep S1 T1 S2 T2 ->
    Inv k y (typ_fun S2 T2)
| i_sel: forall k y z A w U, Prec H z (typ_rcd (dec_typ A U U)) -> Inv k y (open w U) ->
    Inv k y (typ_sel (avar_f z) A (avar_f w))
| i_bnd: forall k y T, Inv VR y (open y T) -> Inv k y (typ_bnd T)
| i_nocap: forall y, bl -> Inv VN y typ_nocap
| i_nocap_up: forall k y T, Inv k y typ_nocap -> nocap_super T -> Inv k y T
| i_mutph: forall y S T, bl -> Inv VM y (typ_rcd (dec_typ mutL S T))
| i_real: forall k y T, Inv VR y T -> Inv k y T.

End Tight.

(* ===================== D3_Inv ===================== *)

Section InvLemmas.
Context (typing_mode: Mode).
Context (H: env typ).
Context (HSh: HShape typing_mode H).

Notation Inv := (Inv typing_mode H).
Notation sub_t := (sub_t typing_mode H).

Ltac ns := match goal with Hn: nocap_super _ |- _ =>
  unfold nocap_super in Hn; repeat match type of Hn with
  | _ \/ _ => destruct Hn as [Hn|Hn]
  | exists _, _ => destruct Hn as [? Hn] end; discriminate end.

Lemma Inv_bot: forall k y, Inv k y typ_bot -> False.
Proof.
  introv Hi. remember typ_bot as T. induction Hi; subst; try discriminate; auto.
  - eapply Prec_not_bot; eauto.
  - ns.
Qed.

Lemma Inv_nocap: forall k y, Inv k y typ_nocap -> k = VN /\ bl typing_mode.
Proof.
  introv Hi. remember typ_nocap as T. induction Hi; subst; try discriminate; auto.
  - false. eapply Prec_not_nocap; eauto.
  - destruct IHHi; auto. discriminate.
Qed.

Lemma Inv_and: forall k y T U, Inv k y (typ_and T U) -> Inv k y T /\ Inv k y U.
Proof.
  introv Hi. remember (typ_and T U) as X. induction Hi; subst; try discriminate.
  - destruct H0 as [P [Hb Hp]]. split; apply i_prec; exists P; split; auto.
    + eapply pf_and1; eauto.
    + eapply pf_and2; eauto.
  - inversion HeqX; subst; auto.
  - ns.
  - destruct IHHi; auto. split; apply i_real; auto.
Qed.

Lemma Inv_or: forall k y T U, Inv k y (typ_or T U) ->
  Inv k y T \/ Inv k y U \/
  (k = VR /\ ((Inv VN y T /\ Inv VM y U) \/ (Inv VM y T /\ Inv VN y U))).
Proof.
  introv Hi. remember (typ_or T U) as X. induction Hi; subst; try discriminate.
  - false. eapply Prec_not_or; eauto.
  - inversion HeqX; subst; auto.
  - inversion HeqX; subst; auto.
  - inversion HeqX; subst; auto 6.
  - inversion HeqX; subst; auto 6.
  - ns.
  - destruct IHHi as [?|[?|[_ [[? ?]|[? ?]]]]]; auto.
    + left; apply i_real; auto.
    + right; left; apply i_real; auto.
    + destruct k; [right; right; split; auto | left; auto | right; left; auto].
    + destruct k; [right; right; split; auto | right; left; auto | left; auto].
Qed.

Lemma Inv_sel: forall k y a A b, Inv k y (typ_sel a A b) ->
  exists z w U, a = avar_f z /\ b = avar_f w /\ Prec H z (typ_rcd (dec_typ A U U)) /\
    Inv k y (open w U).
Proof.
  introv Hi. remember (typ_sel a A b) as X. induction Hi; subst; try discriminate.
  - false. eapply Prec_not_sel; eauto.
  - inversion HeqX; subst. eauto 8.
  - ns.
  - destruct IHHi as [z [w [U [? [? [? ?]]]]]]; auto. exists z w U. splits; auto.
    apply i_real; auto.
Qed.

Lemma Inv_bnd: forall k y T, Inv k y (typ_bnd T) -> Inv VR y (open y T) \/ Inv k y typ_nocap.
Proof.
  introv Hi. remember (typ_bnd T) as X. induction Hi; subst; try discriminate.
  - left. destruct H0 as [P [Hb Hp]]. apply i_prec. exists P. split; auto. apply pf_bnd; auto.
  - inversion HeqX; subst; auto.
  - auto.
  - destruct IHHi; auto. right. apply i_real; auto.
Qed.

Definition nonmut (T: typ) := nocap_super T \/ T = typ_nocap.

Lemma Inv_VM_nonmut: forall y T, Inv VM y T -> nonmut T -> Inv VR y T.
Proof.
  introv Hi. remember VM as k. induction Hi; intros Hn; subst; try discriminate;
    unfold nonmut, nocap_super in Hn;
    try solve [repeat match type of Hn with
      | _ \/ _ => destruct Hn as [Hn|Hn]
      | exists _, _ => destruct Hn as [? Hn] end; discriminate].
  - apply i_prec; auto.
  - eapply i_fld; eauto. apply IHHi; auto. left. right. right. left. eauto.
  - eapply i_typ; eauto. apply IHHi; auto.
    repeat match type of Hn with
      | _ \/ _ => destruct Hn as [Hn|Hn]
      | exists _, _ => destruct Hn as [? Hn] end; try discriminate.
    inversion Hn; subst. left. right. left. eauto.
  - repeat match type of Hn with
      | _ \/ _ => destruct Hn as [Hn|Hn]
      | exists _, _ => destruct Hn as [? Hn] end; try discriminate.
    inversion Hn; subst. apply i_typ_and.
    + apply IHHi1; auto. left. right. left. eauto.
    + apply IHHi2; auto. left. right. left. eauto.
  - eapply i_met; eauto. apply IHHi; auto. left. right. right. right. left. eauto.
  - eapply i_fun; eauto. apply IHHi; auto. left. right. right. right. right. eauto.
  - apply i_bnd; auto.
  - destruct (Inv_nocap Hi). discriminate.
  - auto.
Qed.

Lemma Inv_VN_mut: forall y S T, Inv VN y (typ_rcd (dec_typ mutL S T)) ->
  Inv VR y (typ_rcd (dec_typ mutL S T)).
Proof.
  introv Hi. remember VN as k. remember (typ_rcd (dec_typ mutL S T)) as X.
  gen S T. induction Hi; intros S0 T0 EX; subst; try discriminate.
  - apply i_prec; auto.
  - inversion EX; subst. eapply i_typ; eauto.
  - inversion EX; subst. apply i_typ_and; eauto.
  - ns.
  - auto.
Qed.

Lemma Prec_typ_unique: forall z A U U', Prec H z (typ_rcd (dec_typ A U U)) ->
  Prec H z (typ_rcd (dec_typ A U' U')) -> U = U'.
Proof.
  introv H1 H2. pose proof (Prec_obj_unique HSh H1 H2 eq_refl) as E. inversion E; auto.
Qed.

Lemma Inv_VN_VM: forall y T, Inv VN y T -> Inv VM y T -> Inv VR y T.
Proof.
  introv Hi. remember VN as k. induction Hi; intros Hm; subst; try discriminate.
  - apply i_prec; auto.
  - apply i_top.
  - apply Inv_and in Hm. destruct Hm. apply i_and; auto.
  - apply Inv_or in Hm. destruct Hm as [?|[?|[E _]]]; try discriminate.
    + apply i_or1; auto.
    + apply i_bl1; auto.
  - apply Inv_or in Hm. destruct Hm as [?|[?|[E _]]]; try discriminate.
    + apply i_bl2; auto.
    + apply i_or2; auto.
  - apply Inv_VM_nonmut; auto. left. right. right. left. eauto.
  - destruct A as [A|C].
    + apply Inv_VM_nonmut; auto. left. right. left. eauto.
    + destruct C. apply Inv_VN_mut. eapply i_typ; eauto.
  - destruct A as [A|C].
    + apply Inv_VM_nonmut; auto. left. right. left. eauto.
    + destruct C. apply Inv_VN_mut. apply i_typ_and; auto.
  - apply Inv_VM_nonmut; auto. left. right. right. right. left. eauto.
  - apply Inv_VM_nonmut; auto. left. right. right. right. right. eauto.
  - apply Inv_sel in Hm. destruct Hm as [z' [w' [U' [E1 [E2 [Hp Hm]]]]]].
    inversion E1; inversion E2; subst.
    match goal with Hp0: Prec H z' (typ_rcd (dec_typ _ ?U0 ?U0)), IH: VN = VN -> _ |- _ =>
      rewrite <- (Prec_typ_unique Hp0 Hp) in Hm; eapply i_sel; [exact Hp0 | apply IH; auto] end.
  - apply i_bnd; auto.
  - destruct (Inv_nocap Hm). discriminate.
  - apply Inv_VM_nonmut; auto. match goal with Hn: nocap_super _ |- _ => unfold nonmut; left; exact Hn end.
  - auto.
Qed.

Lemma mode_fun_objM: mode_has_fun' typing_mode = true -> objM typing_mode = typ_top.
Proof. unfold objM. destruct typing_mode; simpl; intros; try discriminate; auto. Qed.

Lemma Prec_marker: forall y, y \in dom H -> objM typing_mode = marker -> Prec H y marker.
Proof.
  introv Hy Hm. destruct (get_some Hy) as [P Hg].
  destruct (HSh Hg) as [[T0 [E _]]|[S [U [E Hf]]]]; subst.
  - exists (typ_and (typ_bnd T0) (objM typing_mode)). split; auto. rewrite Hm. apply pf_and2 with (T := typ_bnd T0). rewrite <- Hm. constructor.
  - rewrite mode_fun_objM in Hm; auto. discriminate.
Qed.

Lemma Inv_marker: forall k y, y \in dom H -> objM typing_mode = marker -> Inv k y marker.
Proof. intros. apply i_prec. apply Prec_marker; auto. Qed.

Lemma Inv_tyq: forall T1 T2, typing_equiv (A:=typ) empty T1 T2 ->
  forall k y, Inv k y T1 -> Inv k y T2.
Proof.
  introv Hq. remember (@empty var) as e. induction Hq; intros k y Hi; subst.
  - auto.
  - match goal with Ha: typ_andor _ |- _ => destruct Ha end.
    + apply Inv_and in Hi. destruct Hi. apply i_and; auto.
    + apply Inv_or in Hi. destruct Hi as [?|[?|[E [[? ?]|[? ?]]]]]; subst.
      * apply i_or1; auto.
      * apply i_or2; auto.
      * apply i_bl1; auto.
      * apply i_bl2; auto.
  - eapply i_fun; eauto. split.
    + apply subtyp_tyq. apply tyq_typ_sym; auto.
    + exists (\{}: vars). intros. apply subtyp_tyq; auto.
  - eapply i_fld; eauto.
    + apply st_tyq. apply tyq_typ_sym; auto.
    + apply st_tyq. auto.
  - eapply i_typ; eauto.
    + intros. apply st_tyq. apply tyq_typ_sym; auto.
    + intros. apply st_tyq. auto.
  - match goal with Hv: typing_equiv _ v1 v2 |- _ => apply tyq_var_empty in Hv end. subst. auto.
  - auto.
  - apply Inv_bnd in Hi. destruct Hi.
    + apply i_bnd. eauto.
    + apply i_nocap_up; auto. left. eauto.
  - eapply i_met; eauto. split.
    + apply subtyp_tyq. apply tyq_typ_sym; auto.
    + exists (\{}: vars). split; intros.
      * apply subtyp_tyq. apply tyq_typ_sym; auto.
      * apply subtyp_tyq. auto.
Qed.

Lemma mode_compl_objM: mode_top_nm' typing_mode = mode_top_nm_complement -> objM typing_mode = marker.
Proof. unfold objM. destruct typing_mode; simpl; intros; try discriminate; auto. Qed.

Lemma mode_muttop_objM: mode_mut_top' typing_mode = mode_mut_top_subtype -> objM typing_mode = marker.
Proof. unfold objM. destruct typing_mode; simpl; intros; try discriminate; auto. Qed.

Lemma Inv_sub: forall S T, sub_t S T -> forall k y, y \in dom H -> Inv k y S -> Inv k y T.
Proof.
  introv Hs. induction Hs; intros k0 y0 Hy Hi.
  - apply i_top.
  - false. eapply Inv_bot; eauto.
  - auto.
  - auto.
  - apply Inv_and in Hi. tauto.
  - apply Inv_and in Hi. tauto.
  - apply i_and; auto.
  - apply i_or1; auto.
  - apply i_or2; auto.
  - apply Inv_or in Hi. destruct Hi as [?|[?|[E [[? ?]|[? ?]]]]]; subst; auto;
      apply Inv_VN_VM; auto.
  - eapply i_fld; eauto.
  - eapply i_typ; eauto.
  - destruct (Prec_typ HSh H0) as [E _]. subst. eapply i_sel; eauto.
  - apply Inv_sel in Hi. destruct Hi as [z [w [U [E1 [E2 [Hp Hi]]]]]].
    inversion E1; inversion E2; subst.
    destruct (Prec_typ HSh H0) as [E _]. subst.
    rewrite (Prec_typ_unique Hp H0) in Hi. auto.
  - eapply i_fun; eauto.
  - eapply i_met; eauto.
  - eapply Inv_tyq; eauto.
  - apply Inv_and in Hi. destruct Hi. apply i_typ_and; auto.
  - apply Inv_and in Hi. destruct Hi as [H1 H2]. apply Inv_or in H2.
    destruct H2 as [?|[?|[E [[? ?]|[? ?]]]]]; subst.
    + apply i_or1. apply i_and; auto.
    + apply i_or2. apply i_and; auto.
    + apply i_bl1; apply i_and; auto; apply i_real; auto.
    + apply i_bl2; apply i_and; auto; apply i_real; auto.
  - apply i_nocap_up; auto. left. eauto.
  - apply i_nocap_up; auto. right. left. eauto.
  - apply i_nocap_up; auto. right. right. left. eauto.
  - apply i_nocap_up; auto. right. right. right. left. eauto.
  - apply i_nocap_up; auto. right. right. right. right. eauto.
  - destruct k0.
    + apply i_bl1. apply i_nocap; auto. apply i_mutph; auto.
    + apply i_or1. apply i_nocap; auto.
    + apply i_or2. apply i_mutph; auto.
  - apply i_or2. apply Inv_marker; auto. apply mode_compl_objM; auto.
  - apply Inv_and in Hi. destruct Hi as [Hn _]. apply Inv_nocap in Hn. destruct Hn as [_ Hb].
    unfold bl in Hb. rewrite Hb in H0. discriminate.
  - eapply i_typ. apply Inv_marker; auto. apply mode_muttop_objM; auto.
    + intros. apply st_refl.
    + intros. apply st_top.
Qed.

Lemma CF_typ_normal: forall k y A S T, Inv k y (typ_rcd (dec_typ (typ_label_normal A) S T)) ->
  k <> VN -> exists U, Prec H y (typ_rcd (dec_typ (typ_label_normal A) U U)) /\
    (forall x, sub_t (open x S) (open x U)) /\ (forall x, sub_t (open x U) (open x T)).
Proof.
  introv Hi. remember (typ_rcd (dec_typ (typ_label_normal A) S T)) as X.
  gen S T. induction Hi; intros S0 T0 EX Hk; subst; try discriminate.
  - destruct (Prec_typ HSh H0) as [E _]. subst. exists T0. splits; auto; intros; apply st_refl.
  - inversion EX; subst. destruct (IHHi S1 T1 eq_refl Hk) as [U [Hp [Ha Hb]]].
    exists U. splits; auto; intros; eapply st_trans; eauto.
  - inversion EX; subst. destruct (IHHi1 S1 T1 eq_refl Hk) as [U [Hp [Ha Hb]]].
    destruct (IHHi2 S2 T2 eq_refl Hk) as [U' [Hp' [H1' H2']]].
    rewrite <- (Prec_typ_unique Hp Hp') in *.
    exists U. splits; auto; intros; simpl.
    + apply st_or2; auto.
    + apply st_and2; auto.
  - destruct (Inv_nocap Hi). subst. false.
  - eapply IHHi; eauto. discriminate.
Qed.

Lemma CF_mut: forall k y S T, Inv k y (typ_rcd (dec_typ mutL S T)) -> k <> VM ->
  Prec H y marker /\ (forall x, sub_t (open x S) typ_bot).
Proof.
  introv Hi. remember (typ_rcd (dec_typ mutL S T)) as X.
  gen S T. induction Hi; intros S0 T0 EX Hk; subst; try discriminate.
  - destruct (Prec_typ HSh H0) as [E [[_ [E2 _]]|[A EA]]]; try discriminate. subst.
    split; auto. intros. apply st_refl.
  - inversion EX; subst. destruct (IHHi S1 T1 eq_refl Hk) as [Hp Ha].
    split; auto. intros; eapply st_trans; eauto.
  - inversion EX; subst. destruct (IHHi1 S1 T1 eq_refl Hk) as [Hp Ha].
    destruct (IHHi2 S2 T2 eq_refl Hk) as [_ Hb].
    split; auto. intros. simpl. apply st_or2; auto.
  - ns.
  - exfalso. apply Hk. auto.
  - eapply IHHi; eauto. discriminate.
Qed.

Lemma CF_fld: forall y a S T, Inv VR y (typ_rcd (dec_fld a S T)) ->
  exists S0 T0, Prec H y (typ_rcd (dec_fld a S0 T0)) /\ sub_t S S0 /\ sub_t T0 T.
Proof.
  introv Hi. remember VR as k. remember (typ_rcd (dec_fld a S T)) as X.
  gen S T. induction Hi; intros S0 T0 EX; subst; try discriminate.
  - exists S0 T0. splits; auto; apply st_refl.
  - inversion EX; subst. destruct (IHHi eq_refl S1 T1 eq_refl) as [S' [T' [Hp [Ha Hb]]]].
    exists S' T'. splits; auto; eapply st_trans; eauto.
  - destruct (Inv_nocap Hi). discriminate.
  - eapply IHHi; eauto.
Qed.

Inductive msteps : typ -> typ -> typ -> typ -> typ -> typ -> Prop :=
| msteps_refl: forall TC TZ TR, msteps TC TZ TR TC TZ TR
| msteps_step: forall TC1 TZ1 TR1 TC2 TZ2 TR2 TC3 TZ3 TR3,
    msteps TC1 TZ1 TR1 TC2 TZ2 TR2 -> metstep typing_mode H TC2 TZ2 TR2 TC3 TZ3 TR3 ->
    msteps TC1 TZ1 TR1 TC3 TZ3 TR3.

Inductive fsteps : typ -> typ -> typ -> typ -> Prop :=
| fsteps_refl: forall S T, fsteps S T S T
| fsteps_step: forall S1 T1 S2 T2 S3 T3,
    fsteps S1 T1 S2 T2 -> funstep typing_mode H S2 T2 S3 T3 -> fsteps S1 T1 S3 T3.

Lemma CF_met: forall y m TC TZ TR, Inv VR y (typ_rcd (dec_met m TC TZ TR)) ->
  exists TC0 TZ0 TR0, Prec H y (typ_rcd (dec_met m TC0 TZ0 TR0)) /\ msteps TC0 TZ0 TR0 TC TZ TR.
Proof.
  introv Hi. remember VR as k. remember (typ_rcd (dec_met m TC TZ TR)) as X.
  gen TC TZ TR. induction Hi; intros TC' TZ' TR' EX; subst; try discriminate.
  - exists TC' TZ' TR'. split; auto. constructor.
  - inversion EX; subst. destruct (IHHi eq_refl _ _ _ eq_refl) as [A [B [C [Hp Hm]]]].
    exists A B C. split; auto. econstructor; eauto.
  - destruct (Inv_nocap Hi). discriminate.
  - eapply IHHi; eauto.
Qed.

Lemma CF_fun: forall y S T, Inv VR y (typ_fun S T) ->
  exists S0 T0, Prec H y (typ_fun S0 T0) /\ fsteps S0 T0 S T.
Proof.
  introv Hi. remember VR as k. remember (typ_fun S T) as X.
  gen S T. induction Hi; intros S' T' EX; subst; try discriminate.
  - exists S' T'. split; auto. constructor.
  - inversion EX; subst. destruct (IHHi eq_refl _ _ eq_refl) as [A [B [Hp Hm]]].
    exists A B. split; auto. econstructor; eauto.
  - destruct (Inv_nocap Hi). discriminate.
  - eapply IHHi; eauto.
Qed.

End InvLemmas.

(* ===================== D4_Gen ===================== *)

Lemma binds_in_dom: forall A x (v: A) E, binds x v E -> x \in dom E.
Proof.
  intros. destruct (classic (x \in dom E)); auto. false. eapply binds_fresh_inv; eauto.
Qed.

Section Gen.
Context (typing_mode: Mode).
Context (H: env typ).
Context (HSh: HShape typing_mode H).

Notation Gr := (ctx_of H).
Notation Inv := (Inv typing_mode H).
Notation sub_t := (sub_t typing_mode H).

Lemma mode_mut_objM: mode_has_mutability' typing_mode = true -> objM typing_mode = marker.
Proof. unfold objM. destruct typing_mode; simpl; intros; try discriminate; auto. Qed.

Lemma gen_to_inv:
  (forall G Go e x T, @obj_typing _ (ty_var typing_mode) G Go e x T ->
     G = Gr -> e = empty -> Inv VR x T /\ x \in dom H) /\
  (forall G Go e S T, @subtyping (subtyp typing_mode) G Go e S T ->
     G = Gr -> e = empty -> sub_t S T) /\
  (forall G Go e S T, @obj_ref_incap (ty_incap typing_mode) G Go e S T -> True).
Proof.
  apply ty_var_subtyp_mut; intros; subst; auto;
    repeat match goal with IH: ?a = ?a -> ?b = ?b -> _ |- _ => specialize (IH eq_refl eq_refl) end.
  - apply ctx_of_binds in c. split.
    + apply i_prec. exists T. split; auto. constructor.
    + eapply binds_in_dom; eauto.
  - destruct H0. split; auto. apply i_bnd; auto.
  - destruct H0. split; auto. apply Inv_bnd in H0. destruct H0; auto.
    destruct (Inv_nocap HSh H0). discriminate.
  - destruct H0, H1. split; auto. apply i_and; auto.
  - destruct H0. split; auto. eapply Inv_sub; eauto.
  - destruct H0. split; auto. eapply i_typ. apply Inv_marker; auto. apply mode_mut_objM; auto.
    + intros. apply st_refl.
    + intros. apply st_top.
  - apply st_top.
  - apply st_bot.
  - apply st_refl.
  - eapply st_trans; eauto.
  - apply st_and11.
  - apply st_and12.
  - apply st_and2; auto.
  - apply st_or11.
  - apply st_or12.
  - apply st_or2; auto.
  - apply st_fld; auto.
  - apply st_typ; auto.
  - destruct H0 as [Hi _]. destruct A as [A|C].
    + destruct (CF_typ_normal HSh Hi) as [U [Hp [Ha Hb]]]. discriminate.
      eapply st_trans. apply Ha. eapply st_sel2; eauto.
    + destruct C. destruct (CF_mut HSh Hi) as [Hp Ha]. discriminate.
      eapply st_trans. apply Ha. unfold marker in Hp.
      exact (@st_sel2 _ _ x _ y _ _ Hp).
  - destruct H0 as [Hi _]. destruct A as [A|C].
    + destruct (CF_typ_normal HSh Hi) as [U [Hp [Ha Hb]]]. discriminate.
      eapply st_trans. eapply st_sel1; eauto. apply Hb.
    + destruct C. destruct (CF_mut HSh Hi) as [Hp Ha]. discriminate.
      eapply st_trans. unfold marker in Hp. apply (@st_sel1 _ _ x _ y _ _ Hp). apply st_bot.
  - apply st_fun; auto. split; auto. exists L. auto.
  - apply st_met; auto. split; auto. exists L. auto.
  - apply st_tyq; auto.
  - apply st_typ_and.
  - apply st_dist.
  - apply st_nocap_bnd.
  - apply st_nocap_typ.
  - apply st_nocap_fld.
  - apply st_nocap_met.
  - apply st_nocap_fun; auto.
  - apply st_bl; auto.
  - apply st_compl; auto.
  - apply st_compl_bot; auto.
  - apply st_mut_top; auto.
Qed.

End Gen.

Section Back.
Context (typing_mode: Mode).
Context (H: env typ).
Context (HSh: HShape typing_mode H).

Notation Gr := (ctx_of H).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).

Lemma pf_gen: forall y P T, pf y P T -> binds y P H -> gvar Gr y T.
Proof.
  introv Hp Hb. induction Hp.
  - apply ty_var_var. apply ctx_of_binds. auto.
  - eapply ty_var_sub; eauto. apply subtyp_and11.
  - eapply ty_var_sub; eauto. apply subtyp_and12.
  - apply ty_rec_elim; auto.
    assert (Hpr: Prec H y (typ_bnd T)) by (exists P; auto).
    destruct (Prec_cases HSh Hpr) as [[T0 [Hr [Hi [Hb' [E|[E|[E|E]]]]]]]|[S0 [U0 [Hb' [Hf E]]]]];
      try discriminate.
    + inversion E; subst; auto.
    + destruct (objM_cases typing_mode) as [E'|E']; rewrite E' in E; discriminate.
    + apply recd_subrec in E; [inversion E | apply Hr].
Qed.

Lemma Prec_gen: forall y T, Prec H y T -> gvar Gr y T.
Proof. introv [P [Hb Hp]]. eapply pf_gen; eauto. Qed.

Lemma tight_gen: forall S T, sub_t typing_mode H S T -> gsub Gr S T.
Proof.
  introv Hs. induction Hs.
  - apply subtyp_top.
  - apply subtyp_bot.
  - apply subtyp_refl.
  - eapply subtyp_trans; eauto.
  - apply subtyp_and11.
  - apply subtyp_and12.
  - apply subtyp_and2; auto.
  - apply subtyp_or11.
  - apply subtyp_or12.
  - apply subtyp_or2; auto.
  - apply subtyp_fld; auto.
  - apply subtyp_typ; auto.
  - eapply subtyp_sel2. apply Prec_gen. eauto.
  - eapply subtyp_sel1. apply Prec_gen. eauto.
  - destruct H1 as [Hs [L HL]]. apply subtyp_fun with (L := L); auto.
  - destruct H0 as [Hs [L [HL1 HL2]]]. apply subtyp_met with (L := L); auto.
  - apply subtyp_tyq; auto.
  - apply subtyp_typ_and.
  - apply subtyp_dist.
  - apply subtyp_nocap_bnd.
  - apply subtyp_nocap_typ.
  - apply subtyp_nocap_fld.
  - apply subtyp_nocap_met.
  - apply subtyp_nocap_fun; auto.
  - apply subtyp_nocap_mut_top_boundless; auto.
  - apply subtyp_nocap_mut_top_complement; auto.
  - apply subtyp_nocap_mut_bot; auto.
  - apply subtyp_mut_top; auto.
Qed.

End Back.

(* ===================== E1_Util ===================== *)

(* ---------- dereferencing renaming ---------- *)

Definition sig (e: env var) : var -> var :=
  fun v => match get v e with Some y => y | None => v end.

Lemma sig_empty: forall v, sig empty v = v.
Proof. intros. unfold sig. rewrite get_empty. auto. Qed.

Lemma sig_push: forall e w y v, sig (e & w ~ y) v = If v = w then y else sig e v.
Proof. intros. unfold sig. rewrite get_push. case_if; auto. Qed.

Lemma sig_binds: forall e v y, binds v y e -> sig e v = y.
Proof. intros. unfold sig. rewrite (binds_get H). auto. Qed.

Lemma get_none_notin: forall A v (E: env A), v \notin dom E -> get v E = None.
Proof.
  intros. destruct (get v E) eqn:Eq; auto. false. apply H. eapply binds_in_dom. exact Eq.
Qed.

Lemma sig_notin: forall e v, v \notin dom e -> sig e v = v.
Proof. intros. unfold sig. rewrite get_none_notin; auto. Qed.

Lemma sig_push_neq: forall e w y v, v <> w -> sig (e & w ~ y) v = sig e v.
Proof. intros. rewrite sig_push. case_if; auto. Qed.

Lemma rn_sig_push_trm: forall e w y t, w \notin fv t ->
  rn_trm (sig (e & w ~ y)) t = rn_trm (sig e) t.
Proof.
  intros. apply rn_ext_trm. intros. apply sig_push_neq. intro; subst. auto.
Qed.

(* ---------- weakening for term typing ---------- *)

Section Weak.
Context (typing_mode: Mode).

Definition vis_incl (G G': ctx) := forall v, ctx_vis G v -> ctx_vis G' v.

Lemma weaken_trm: forall G G' t T,
  @obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T ->
  ctx_incl G G' -> vis_incl G G' ->
  @obj_typing _ (ty_trm typing_mode) G' objctx_empty empty t T.
Proof.
  intros. pose proof ((proj1 (subst4 typing_mode)) _ _ _ _ _ H eq_refl G' (fun x => x)) as Hs.
  rewrite rn_id_trm, rn_id_typ in Hs. apply Hs.
  - intros v T0 Hb. rewrite rn_id_typ. apply ty_var_var. auto.
  - intros Hm v Hv. auto.
Qed.

Lemma weaken_gvar: forall G G' x T,
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty x T -> ctx_incl G G' ->
  @obj_typing _ (ty_var typing_mode) G' objctx_empty empty x T.
Proof. intros. eapply weaken_var; eauto. Qed.

Lemma weaken_gsub: forall G G' S T,
  @subtyping (subtyp typing_mode) G objctx_empty empty S T -> ctx_incl G G' ->
  @subtyping (subtyp typing_mode) G' objctx_empty empty S T.
Proof. intros. eapply (proj1 (proj2 (weaken1 typing_mode))); eauto. Qed.

Lemma vis_incl_push: forall G G' x vk T, vis_incl G G' ->
  vis_incl (ctx_push G x vk T) (ctx_push G' x vk T).
Proof.
  unfold vis_incl. introv H Hv. inversion Hv; subst.
  - constructor.
  - apply ctx_vis_n; auto.
Qed.

Lemma incl_vhide: forall G G', ctx_incl G G' -> ctx_incl (vhide typing_mode G) (vhide typing_mode G').
Proof. unfold vhide. intros. destruct (mode_visibility' typing_mode); auto. apply ctx_incl_hide; auto. Qed.

Lemma vis_incl_vhide: forall G G', vis_incl G G' -> vis_incl (vhide typing_mode G) (vhide typing_mode G').
Proof.
  unfold vhide, vis_incl. intros. destruct (mode_visibility' typing_mode); auto. inversion H0.
Qed.

Lemma incl_ctx_of: forall (H: env typ) y P, y \notin dom H -> ctx_incl (ctx_of H) (ctx_of (H & y ~ P)).
Proof.
  intros. rewrite ctx_of_push. apply ctx_incl_push_fresh. apply ctx_of_dom. auto.
Qed.

Lemma vis_incl_ctx_of: forall (H: env typ) y P, vis_incl (ctx_of H) (ctx_of (H & y ~ P)).
Proof.
  unfold vis_incl. intros. rewrite ctx_of_push. destruct (classic (v = y)).
  - subst. constructor.
  - apply ctx_vis_n; auto.
Qed.

End Weak.

(* ---------- substitution of a top binder ---------- *)

Lemma rn_updid_typ: forall x z (T: typ), x \notin fv T -> rn_typ (upd (fun v => v) x z) T = T.
Proof. intros. rewrite rn_upd_notin; auto. apply rn_id_typ. Qed.

Lemma rn_updid_trm: forall x z (t: trm), x \notin fv t -> rn_trm (upd (fun v => v) x z) t = t.
Proof. intros. rewrite rn_upd_notin_trm; auto. apply rn_id_trm. Qed.

Lemma rn_upd2id_typ: forall x z y w (T: typ), x \notin fv T -> y \notin fv T ->
  rn_typ (upd (upd (fun v => v) x z) y w) T = T.
Proof. intros. rewrite rn_upd2_notin; auto. apply rn_id_typ. Qed.

Section SubstTop.
Context (typing_mode: Mode).

Lemma SubH_top: forall G x vk S z,
  x \notin ctx_dom G \u ctx_fv G \u fv S ->
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty z S ->
  SubH typing_mode (ctx_push G x vk S) G (upd (fun v => v) x z).
Proof.
  introv Hx Hz. intros v T Hb. inversion Hb; subst.
  - rewrite upd_eq. rewrite rn_updid_typ; auto.
  - rewrite upd_neq; auto. rewrite rn_updid_typ.
    + apply ty_var_var; auto.
    + intro Hin. apply Hx. rewrite !in_union. right; left. eapply ctx_binds_fv; eauto.
Qed.

Lemma VisH_top: forall G x vk S z,
  (mode_visibility' typing_mode = mode_visibility_hide_method -> ctx_vis G z) ->
  VisH typing_mode (ctx_push G x vk S) G (upd (fun v => v) x z).
Proof.
  introv Hz. intros Hm v Hv. inversion Hv; subst.
  - rewrite upd_eq. auto.
  - rewrite upd_neq; auto.
Qed.

Lemma subst_top_trm: forall G x vk S u U z,
  @obj_typing _ (ty_trm typing_mode) (ctx_push G x vk S) objctx_empty empty (open x u) U ->
  x \notin ctx_dom G \u ctx_fv G \u fv S \u fv u \u fv U ->
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty z S ->
  (mode_visibility' typing_mode = mode_visibility_hide_method -> ctx_vis G z) ->
  @obj_typing _ (ty_trm typing_mode) G objctx_empty empty (open z u) U.
Proof.
  introv Ht Hx Hz Hv.
  pose proof ((proj1 (subst4 typing_mode)) _ _ _ _ _ Ht eq_refl G (upd (fun v => v) x z)) as Hs.
  rewrite rn_open_trm, upd_eq, rn_updid_trm, rn_updid_typ in Hs by notin_solve.
  apply Hs.
  - apply SubH_top; auto.
  - apply VisH_top; auto.
Qed.

Lemma subst_top_sub: forall G x vk S T U z,
  @subtyping (subtyp typing_mode) (ctx_push G x vk S) objctx_empty empty (open x T) (open x U) ->
  x \notin ctx_dom G \u ctx_fv G \u fv S \u fv T \u fv U ->
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty z S ->
  @subtyping (subtyp typing_mode) G objctx_empty empty (open z T) (open z U).
Proof.
  introv Ht Hx Hz.
  assert (HS: SubH typing_mode (ctx_push G x vk S) G (upd (fun v => v) x z)) by (apply SubH_top; auto).
  pose proof (subst_sub Ht HS) as Hs.
  rewrite !rn_open_typ, upd_eq, !rn_updid_typ in Hs by notin_solve. auto.
Qed.

Lemma subst_top2_sub: forall G x TZ y TC T U z w,
  @subtyping (subtyp typing_mode) (ctx_met G x TZ y TC) objctx_empty empty
    (open_met x y T) (open_met x y U) ->
  x \notin ctx_dom G \u ctx_fv G \u fv TZ \u fv TC \u fv T \u fv U ->
  y \notin ctx_dom G \u ctx_fv G \u fv TZ \u fv TC \u fv T \u fv U \u \{x} ->
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty z TZ ->
  @obj_typing _ (ty_var typing_mode) G objctx_empty empty w (open z TC) ->
  @subtyping (subtyp typing_mode) G objctx_empty empty (open_met z w T) (open_met z w U).
Proof.
  introv Ht Hx Hy Hz Hw.
  assert (HS: SubH typing_mode (ctx_met G x TZ y TC) G (upd (upd (fun v => v) x z) y w)).
  { intros v T0 Hb. inversion Hb; subst.
    - rewrite upd_eq. rewrite rn_open_typ. rewrite upd_neq by notin_solve. rewrite upd_eq.
      rewrite rn_upd2id_typ by notin_solve. auto.
    - match goal with Hb2: ctx_binds _ _ (ctx_push G _ _ _) |- _ => inversion Hb2; subst end.
      + rewrite upd_neq by notin_solve. rewrite upd_eq. rewrite rn_upd2id_typ by notin_solve. auto.
      + rewrite !upd_neq by auto. rewrite rn_upd2id_typ.
        * apply ty_var_var; auto.
        * intro Hin. apply Hx. rewrite !in_union. right; left. eapply ctx_binds_fv; eauto.
        * intro Hin. apply Hy. rewrite !in_union. right; left. eapply ctx_binds_fv; eauto. }
  pose proof (subst_sub Ht HS) as Hs.
  rewrite !rn_open_typ in Hs. rewrite upd_eq in Hs. rewrite upd_neq in Hs by notin_solve.
  rewrite upd_eq in Hs. rewrite !rn_upd2id_typ in Hs by notin_solve. auto.
Qed.

End SubstTop.

(* ===================== E2_Inv ===================== *)

Section TrmInv.
Context (typing_mode: Mode).

Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation glit G t T := (@obj_typing _ (ty_lit typing_mode) G objctx_empty empty t T).

Lemma inv_var: forall G a T, gtrm G (trm_var a) T -> exists x, a = avar_f x /\ gvar G x T.
Proof.
  introv Ht. remember (trm_var a) as t0. remember (@empty var) as e0. remember objctx_empty as o.
  induction Ht; inversion Heqt0; subst; eauto.
  destruct IHHt as [x [E Hx]]; auto. exists x. split; auto. eapply ty_var_sub; eauto.
Qed.

Lemma inv_read: forall G a m T, gtrm G (trm_read a m) T -> exists x S T' U, a = avar_f x /\
  gvar G x (typ_rcd (dec_fld m S T')) /\ viewpoint_adapt typing_mode x G objctx_empty empty T' U /\
  gsub G U T.
Proof.
  introv Ht. remember (trm_read a m) as t0. remember (@empty var) as e0. remember objctx_empty as o.
  induction Ht; inversion Heqt0; subst.
  - exists x S T U. splits; auto. apply subtyp_refl.
  - destruct IHHt as [x [S [T' [U' [E [Ha [Hb Hc]]]]]]]; auto.
    exists x S T' U'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_write: forall G a m b T, gtrm G (trm_write a m b) T -> exists x y S T',
  a = avar_f x /\ b = avar_f y /\ gvar G x (typ_rcd (dec_fld m S T')) /\ gvar G y S /\ gsub G T' T.
Proof.
  introv Ht. remember (trm_write a m b) as t0. remember (@empty var) as e0. remember objctx_empty as o.
  induction Ht; inversion Heqt0; subst.
  - exists x y S T. splits; auto. apply subtyp_refl.
  - destruct IHHt as [x [y [S [T' [E1 [E2 [Ha [Hb Hc]]]]]]]]; auto.
    exists x y S T'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_call: forall G a m b T, gtrm G (trm_call a m b) T -> exists x y TC TZ TR,
  a = avar_f x /\ b = avar_f y /\ gvar G x (typ_rcd (dec_met m TC TZ TR)) /\ gvar G y TZ /\
  gvar G x (open y TC) /\ gsub G (open_met y x TR) T.
Proof.
  introv Ht. remember (trm_call a m b) as t0. remember (@empty var) as e0. remember objctx_empty as o.
  induction Ht; inversion Heqt0; subst.
  - exists x y TC TZ TR. splits; auto. apply subtyp_refl.
  - destruct IHHt as [x [y [TC [TZ [TR [E1 [E2 [Ha [Hb [Hc Hd]]]]]]]]]]; auto.
    exists x y TC TZ TR. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_apply: forall G a b T, gtrm G (trm_apply a b) T -> exists x z S U,
  a = avar_f x /\ b = avar_f z /\ gvar G x (typ_fun S U) /\ gvar G z S /\ gsub G (open z U) T.
Proof.
  introv Ht. remember (trm_apply a b) as t0. remember (@empty var) as e0. remember objctx_empty as o.
  induction Ht; inversion Heqt0; subst.
  - exists x z S T. splits; auto. apply subtyp_refl.
  - destruct IHHt as [x [z [S [U' [E1 [E2 [Ha [Hb Hc]]]]]]]]; auto.
    exists x z S U'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_let: forall G t u T, gtrm G (trm_let t u) T -> exists L T1 U,
  gtrm G t T1 /\ (forall x, x \notin L -> gtrm (ctx_push G x v_let T1) (open x u) U) /\ gsub G U T.
Proof.
  introv Ht. remember (trm_let t u) as t0. remember (@empty var) as e0. remember objctx_empty as o.
  induction Ht; inversion Heqt0; subst.
  - exists L T U. splits; auto. apply subtyp_refl.
  - destruct IHHt as [L [T1 [U' [Ha [Hb Hc]]]]]; auto.
    exists L T1 U'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_lit: forall G l u T, gtrm G (trm_lit l u) T -> exists L T1 U,
  glit G l T1 /\ (forall x, x \notin L -> gtrm (ctx_push G x v_let T1) (open x u) U) /\ gsub G U T.
Proof.
  introv Ht. remember (trm_lit l u) as t0. remember (@empty var) as e0. remember objctx_empty as o.
  induction Ht; inversion Heqt0; subst.
  - exists L T U. splits; auto. apply subtyp_refl.
  - destruct IHHt as [L [T1 [U' [Ha [Hb Hc]]]]]; auto.
    exists L T1 U'. splits; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_lit_fun: forall G T t Tl, glit G (lit_fun T t) Tl ->
  mode_has_fun' typing_mode = true /\ exists U L, Tl = typ_fun T U /\
  forall x, x \notin L -> gtrm (ctx_push G x v_par T) (open x t) (open x U).
Proof. introv Ht. inversion Ht; subst. split; eauto. Qed.

Lemma inv_lit_obj: forall G T ds Tl, glit G (lit_obj T ds) Tl ->
  Tl = typ_objlit typing_mode T /\ typ_indep_b 0 T /\ exists L, forall x, x \notin L ->
  @obj_typing _ (ty_defs typing_mode) G (objctx_lit x T) empty (open x ds) (open x T).
Proof. introv Ht. inversion Ht; subst. splits; eauto. Qed.

End TrmInv.

(* ===================== E3_Defs ===================== *)

Lemma subrec_rcd_inv: forall D X, subrec (typ_rcd D) X -> X = typ_rcd D.
Proof.
  introv H. remember (typ_rcd D) as R. induction H; subst; auto.
  - discriminate.
  - discriminate.
Qed.

Lemma subrec_and_inv: forall A B X, subrec (typ_and A B) X ->
  X = typ_and A B \/ subrec A X \/ subrec B X.
Proof.
  introv H. induction H; auto.
  - destruct IHsubrec as [E|[E|E]].
    + inversion E; subst. right; left. constructor.
    + right; left. eapply subrec_and1; eauto.
    + right; right. eapply subrec_and1; eauto.
  - destruct IHsubrec as [E|[E|E]].
    + inversion E; subst. right; right. constructor.
    + right; left. eapply subrec_and2; eauto.
    + right; right. eapply subrec_and2; eauto.
Qed.

Section Defs.
Context (typing_mode: Mode).

Lemma def_label: forall G Go e d D,
  @obj_dec_typing _ (ty_def typing_mode) G Go e d D -> label_of d = dlabel D.
Proof. introv H. inversion H; subst; reflexivity. Qed.

Lemma def_typ_shape: forall G Go e d L S U,
  @obj_dec_typing _ (ty_def typing_mode) G Go e d (dec_typ L S U) ->
  S = U /\ exists A, L = typ_label_normal A.
Proof. introv H. inversion H; subst. eauto. Qed.

Lemma defs_decs: forall G Go e ds T,
  @obj_typing _ (ty_defs typing_mode) G Go e ds T ->
  (forall D, subrec T (typ_rcd D) -> exists d, get_def (dlabel D) ds = Some d /\
     @obj_dec_typing _ (ty_def typing_mode) G Go e d D) /\ RecOK T.
Proof.
  introv H. induction H.
  - split.
    + introv Hs. apply subrec_rcd_inv in Hs. inversion Hs; subst. exists d. split; auto.
      simpl. erewrite def_label; eauto. case_if; auto.
    + splits.
      * constructor.
      * introv H1 H2 Hl. apply subrec_rcd_inv in H1. apply subrec_rcd_inv in H2.
        inversion H1; inversion H2; subst; auto.
      * introv Hs. apply subrec_rcd_inv in Hs. inversion Hs; subst. eapply def_typ_shape; eauto.
  - destruct IHty_defs as [IH1 [IHr [IHu IHt]]].
    assert (Hl: label_of d = dlabel D) by (eapply def_label; eauto).
    split.
    + introv Hs. apply subrec_and_inv in Hs. destruct Hs as [E|[E|E]]; try discriminate.
      * destruct (IH1 _ E) as [d' [Hg Hd]]. exists d'. split; auto. simpl.
        case_if; auto; unfold defs_hasnt in *; rewrite <- C in Hg; rewrite Hg in *; discriminate.
      * apply subrec_rcd_inv in E. inversion E; subst. exists d. split; auto.
        simpl. rewrite Hl. case_if; auto.
    + splits.
      * constructor. auto.
      * introv H2 H3 Hl'.
        apply subrec_and_inv in H2. apply subrec_and_inv in H3.
        destruct H2 as [E2|[E2|E2]]; try discriminate;
        destruct H3 as [E3|[E3|E3]]; try discriminate.
        -- apply IHu; auto.
        -- apply subrec_rcd_inv in E3. inversion E3; subst. destruct (IH1 _ E2) as [d' [Hg _]].
           unfold defs_hasnt in H1. rewrite Hl, <- Hl' in H1. rewrite Hg in H1. discriminate.
        -- apply subrec_rcd_inv in E2. inversion E2; subst. destruct (IH1 _ E3) as [d' [Hg _]].
           unfold defs_hasnt in H1. rewrite Hl, Hl' in H1. rewrite Hg in H1. discriminate.
        -- apply subrec_rcd_inv in E2. apply subrec_rcd_inv in E3.
           inversion E2; inversion E3; subst; auto.
      * introv Hs. apply subrec_and_inv in Hs. destruct Hs as [E|[E|E]]; try discriminate.
        -- apply IHt; auto.
        -- apply subrec_rcd_inv in E. inversion E; subst. eapply def_typ_shape; eauto.
Qed.

End Defs.

Lemma label_of_open: forall k x d, label_of (open_rec_def k x d) = label_of d.
Proof. destruct d; reflexivity. Qed.

Lemma get_def_open: forall l k x ds,
  get_def l (open_rec k x ds) =
  match get_def l ds with Some d => Some (open_rec_def k x d) | None => None end.
Proof.
  intros. induction ds; simpl; auto. rewrite label_of_open. case_if; auto.
Qed.

Lemma label_of_deref: forall e d, label_of (deref_def e d) = label_of d.
Proof. destruct d; reflexivity. Qed.

Lemma get_def_deref: forall l e ds,
  get_def l (deref_defs e ds) =
  match get_def l ds with Some d => Some (deref_def e d) | None => None end.
Proof.
  intros. induction ds; simpl; auto. unfold deref_defs in *. simpl. rewrite label_of_deref.
  case_if; auto.
Qed.

Lemma deref_avar_sig: forall (e: env var), ok e ->
  (forall w y, binds w y e -> y \notin dom e) ->
  forall v, deref e (avar_f v) = avar_f (sig e v).
Proof.
  intros e. induction e as [|e w y IH] using env_ind; introv Hok Hr; intros.
  - unfold deref, deref_avar. rewrite sig_empty. rewrite empty_def. reflexivity.
  - rewrite sig_push. unfold deref, deref_avar in *. rewrite <- cons_to_push. simpl.
    destruct (ok_push_inv Hok) as [Hok' Hw].
    assert (Hr': forall w0 y0, binds w0 y0 e -> y0 \notin dom e).
    { intros. assert (binds w0 y0 (e & w ~ y)).
      { apply binds_push_neq; auto. intro; subst. apply Hw. eapply binds_in_dom; eauto. }
      specialize (Hr _ _ H0). rewrite dom_push in Hr. notin_solve. }
    case_if.
    + subst. rewrite IH; auto. rewrite sig_notin; auto.
      specialize (Hr w y (binds_push_eq _ _ _)). rewrite dom_push in Hr. notin_solve.
    + rewrite IH; auto.
Qed.

Lemma defs_update_get: forall ds a x ds', defs_update ds a x ds' ->
  get_def (label_fld a) ds' = Some (def_fld a (avar_f x)) /\
  forall l, l <> label_fld a -> get_def l ds' = get_def l ds.
Proof.
  introv H. induction H; simpl.
  - split; [case_if; auto | intros; case_if; auto; case_if; auto].
  - destruct IHdefs_update as [H1 H2]. split.
    + case_if; auto; false; apply H0; auto.
    + intros. case_if; auto.
Qed.

Lemma defs_update_exists: forall ds a t x, get_def (label_fld a) ds = Some (def_fld a t) ->
  exists ds', defs_update ds a x ds'.
Proof.
  intros ds. induction ds; introv Hg; simpl in Hg; try discriminate.
  case_if.
  - inversion Hg; subst. eexists. constructor.
  - destruct (IHds _ _ x Hg) as [ds' Hu]. exists (defs_cons ds' d). constructor; auto.
Qed.

Section VPA.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).

Lemma incap_sub: forall G Go e T U, @obj_ref_incap (ty_incap typing_mode) G Go e T U ->
  Go = objctx_empty -> e = empty -> gsub G T U.
Proof.
  introv H. induction H; intros; subst.
  - apply subtyp_refl.
  - apply subtyp_bot.
  - apply subtyp_refl.
  - apply subtyp_top.
  - apply subtyp_refl.
  - apply subtyp_refl.
  - eapply subtyp_trans. eapply subtyp_sel1; eauto. auto.
  - apply subtyp_refl.
  - apply subtyp_and2.
    + eapply subtyp_trans. apply subtyp_and11. auto.
    + eapply subtyp_trans. apply subtyp_and12. auto.
  - apply subtyp_or2.
    + eapply subtyp_trans. eauto. apply subtyp_or11.
    + eapply subtyp_trans. eauto. apply subtyp_or12.
  - apply subtyp_refl.
  - apply subtyp_refl.
Qed.

Lemma mode_vpa_objM: mode_viewpoint_adaptation' typing_mode = mode_viewpoint_adapt_mutability ->
  objM typing_mode = marker.
Proof. unfold objM. destruct typing_mode; simpl; intros; try discriminate; auto. Qed.

Lemma vpa_value: forall G x T U z,
  viewpoint_adapt typing_mode x G objctx_empty empty T U -> gvar G z T ->
  (objM typing_mode = marker -> gvar G z marker) -> gvar G z U.
Proof.
  introv Hv Hz Hm. unfold viewpoint_adapt in Hv.
  destruct (mode_viewpoint_adaptation' typing_mode) eqn:Em.
  - subst; auto.
  - inversion Hv; subst. apply ty_var_and.
    + eapply ty_var_sub; eauto. eapply incap_sub; eauto.
    + eapply ty_var_sub. apply Hm. apply mode_vpa_objM; auto.
      unfold marker. apply subtyp_typ; intros; simpl.
      * apply subtyp_refl.
      * apply subtyp_bot.
Qed.

End VPA.

(* ===================== E4_Config ===================== *)

Section Config.
Context (typing_mode: Mode).

Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).

Inductive STy (H: env typ) (s: var -> var) : stack -> typ -> Prop :=
| sty_nil: forall T, STy H s stack_nil T
| sty_cons: forall u fs T U L,
    (forall x, x \notin L -> gtrm (ctx_push (ctx_of H) x v_let T) (open x (rn_trm s u)) U) ->
    STy H s fs U -> STy H s (stack_cons (frame_let u) fs) T.

Definition ObjT (H: env typ) (s: var -> var) (y: var) (T0: typ) (ds: defs) :=
  (forall a S U, subrec (open y T0) (typ_rcd (dec_fld a S U)) -> S = U /\
     exists v, get_def (label_fld a) ds = Some (def_fld a (avar_f v)) /\ v \in dom H /\
       gvar (ctx_of H) v U) /\
  (forall m TC TZ TR, subrec (open y T0) (typ_rcd (dec_met m TC TZ TR)) ->
     exists tb, get_def (label_met m) ds = Some (def_met m tb) /\ exists L,
       forall xz, xz \notin L -> forall xc, xc <> xz -> xc \notin L ->
       gtrm (ctx_obj_met typing_mode (ctx_of H) (objctx_heap y T0) xz TZ xc TC)
            (open_met xz xc (rn_trm s tb)) (open_met xz xc TR)).

Definition FunT (H: env typ) (s: var -> var) (S U: typ) (tb: trm) :=
  exists L, forall x, x \notin L -> gtrm (ctx_push (ctx_of H) x v_par S) (open x (rn_trm s tb)) (open x U).

Definition HeapT (H: env typ) (s: var -> var) (Sg: heap) :=
  forall y P, binds y P H ->
    (forall T0, P = typ_and (typ_bnd T0) (objM typing_mode) ->
       exists ds, binds y (item_obj ds) Sg /\ ObjT H s y T0 ds) /\
    (forall S U, P = typ_fun S U -> exists tb, binds y (item_fun tb) Sg /\ FunT H s S U tb).

Definition HeapFV (Sg: heap) :=
  (forall y ds m tb, binds y (item_obj ds) Sg -> get_def (label_met m) ds = Some (def_met m tb) ->
     forall x, x \in fv tb -> x \notin dom Sg) /\
  (forall y tb, binds y (item_fun tb) Sg -> forall x, x \in fv tb -> x \notin dom Sg).

Definition WT (C: config) : Prop :=
  match C with config_mk t fs Sg e Lv =>
  exists H T, ok Sg /\ ok e /\
   (forall y, y \in dom H <-> y \in dom Sg) /\
   (forall w y, binds w y e -> y \in dom Sg) /\
   (forall w, w \in dom e -> w \notin dom Sg) /\
   (forall x, x \in fv t -> x \notin dom Sg) /\
   (forall x, x \in fv fs -> x \notin dom Sg) /\
   HeapFV Sg /\ HShape typing_mode H /\
   gtrm (ctx_of H) (rn_trm (sig e) t) T /\
   STy H (sig e) fs T /\
   HeapT H (sig e) Sg
  end.

(* ---------- growth of the renaming environment ---------- *)

Lemma STy_sig_push: forall H e w y fs T, STy H (sig e) fs T -> w \notin fv fs ->
  STy H (sig (e & w ~ y)) fs T.
Proof.
  introv Hs Hw. induction Hs.
  - constructor.
  - match goal with Hc: forall x, x \notin ?L0 -> _ |- _ => apply sty_cons with (L := L0) (U := U) end.
    + intros. rewrite rn_sig_push_trm. auto. intro Hin. apply Hw. unfold fv; simpl. rewrite in_union. left. exact Hin.
    + apply IHHs. intro Hin. apply Hw. unfold fv; simpl. rewrite in_union. right. exact Hin.
Qed.

Lemma fv_get_def_met: forall l ds m tb x, get_def l ds = Some (def_met m tb) -> x \in fv tb ->
  x \in fv ds.
Proof.
  intros l ds. induction ds; introv Hg Hin; simpl in *; try discriminate.
  case_if.
  - inversion Hg; subst. rewrite in_union. right. simpl. auto.
  - rewrite in_union. left. eauto.
Qed.

Lemma HeapT_sig_push: forall H e w y Sg, HeapT H (sig e) Sg ->
  w \notin fv_in_values fv Sg -> HeapT H (sig (e & w ~ y)) Sg.
Proof.
  introv Hh Hw. intros y0 P Hb. destruct (Hh _ _ Hb) as [Ho Hf]. split.
  - intros T0 E. destruct (Ho _ E) as [ds [Hb' [HF HM]]]. exists ds. split; auto. split; auto.
    intros. destruct (HM _ _ _ _ H0) as [tb [Hg [L HL]]]. exists tb. split; auto. exists L.
    intros. rewrite rn_sig_push_trm; auto.
    pose proof (fv_in_values_binds _ Hb' Hw) as Hw'. simpl in Hw'.
    intro Hin. apply Hw'. eapply fv_get_def_met; eauto.
  - intros S U E. destruct (Hf _ _ E) as [tb [Hb' [L HL]]]. exists tb. split; auto. exists L.
    intros. rewrite rn_sig_push_trm; auto.
    pose proof (fv_in_values_binds _ Hb' Hw) as Hw'. simpl in Hw'. auto.
Qed.

End Config.

Section Grow.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).

Lemma weaken_H_trm: forall H y P t T, y \notin dom H -> gtrm (ctx_of H) t T ->
  gtrm (ctx_of (H & y ~ P)) t T.
Proof. intros. eapply weaken_trm; eauto. apply incl_ctx_of; auto. apply vis_incl_ctx_of. Qed.

Lemma weaken_H_var: forall H y P x T, y \notin dom H -> gvar (ctx_of H) x T ->
  gvar (ctx_of (H & y ~ P)) x T.
Proof. intros. eapply weaken_gvar; eauto. apply incl_ctx_of; auto. Qed.

Lemma weaken_H_sub: forall H y P S T, y \notin dom H -> gsub (ctx_of H) S T ->
  gsub (ctx_of (H & y ~ P)) S T.
Proof. intros. eapply weaken_gsub; eauto. apply incl_ctx_of; auto. Qed.

Lemma weaken_H_push: forall H y P x vk S t T, y \notin dom H ->
  gtrm (ctx_push (ctx_of H) x vk S) t T -> gtrm (ctx_push (ctx_of (H & y ~ P)) x vk S) t T.
Proof.
  intros. eapply weaken_trm; eauto.
  - apply ctx_incl_push. apply incl_ctx_of; auto.
  - apply vis_incl_push. apply vis_incl_ctx_of.
Qed.

Lemma weaken_H_met: forall H y P Go xz TZ xc TC t T, y \notin dom H ->
  gtrm (ctx_obj_met typing_mode (ctx_of H) Go xz TZ xc TC) t T ->
  gtrm (ctx_obj_met typing_mode (ctx_of (H & y ~ P)) Go xz TZ xc TC) t T.
Proof.
  intros. rewrite ctx_obj_met_eq in *. eapply weaken_trm; eauto.
  - apply ctx_incl_push. apply ctx_incl_push. apply incl_vhide.
    destruct Go; simpl; try apply ctx_incl_push; apply incl_ctx_of; auto.
  - apply vis_incl_push. apply vis_incl_push. apply vis_incl_vhide.
    destruct Go; simpl; try apply vis_incl_push; apply vis_incl_ctx_of.
Qed.

Lemma STy_weaken: forall H y P s fs T, y \notin dom H -> STy typing_mode H s fs T ->
  STy typing_mode (H & y ~ P) s fs T.
Proof.
  introv Hy Hs. induction Hs.
  - constructor.
  - match goal with Hc: forall x, x \notin ?L0 -> _ |- _ => apply sty_cons with (L := L0) (U := U) end; auto.
    intros. apply weaken_H_push; auto.
Qed.

Lemma ObjT_weaken: forall H y P s y0 T0 ds, y \notin dom H -> ObjT typing_mode H s y0 T0 ds ->
  ObjT typing_mode (H & y ~ P) s y0 T0 ds.
Proof.
  introv Hy [HF HM]. split.
  - intros. destruct (HF _ _ _ H0) as [E [v [Hg [Hv Ht]]]]. split; auto. exists v. splits; auto.
    + rewrite dom_push. rewrite in_union. auto.
    + apply weaken_H_var; auto.
  - intros. destruct (HM _ _ _ _ H0) as [tb [Hg [L HL]]]. exists tb. split; auto. exists L.
    intros. apply weaken_H_met; auto.
Qed.

Lemma FunT_weaken: forall H y P s S U tb, y \notin dom H -> FunT typing_mode H s S U tb ->
  FunT typing_mode (H & y ~ P) s S U tb.
Proof.
  introv Hy [L HL]. exists L. intros. apply weaken_H_push; auto.
Qed.

Lemma HeapT_extend: forall H s Sg y P it, HeapT typing_mode H s Sg ->
  y \notin dom H -> y \notin dom Sg ->
  (forall T0, P = typ_and (typ_bnd T0) (objM typing_mode) ->
     exists ds, it = item_obj ds /\ ObjT typing_mode (H & y ~ P) s y T0 ds) ->
  (forall S U, P = typ_fun S U -> exists tb, it = item_fun tb /\ FunT typing_mode (H & y ~ P) s S U tb) ->
  HeapT typing_mode (H & y ~ P) s (Sg & y ~ it).
Proof.
  introv Hh Hy Hy' Ho Hf. intros y0 P0 Hb. apply binds_push_inv in Hb.
  destruct Hb as [[E1 E2]|[Hne Hb]]; subst.
  - split.
    + intros. destruct (Ho _ H0) as [ds [E Hds]]. subst. exists ds. split; auto; apply binds_push_eq.
    + intros. destruct (Hf _ _ H0) as [tb [E Htb]]. subst. exists tb. split; auto; apply binds_push_eq.
  - destruct (Hh _ _ Hb) as [Ho' Hf']. split.
    + intros. destruct (Ho' _ H0) as [ds [Hb' Hds]]. exists ds. split.
      * apply binds_push_neq; auto.
      * apply ObjT_weaken; auto.
    + intros. destruct (Hf' _ _ H0) as [tb [Hb' Htb]]. exists tb. split.
      * apply binds_push_neq; auto.
      * apply FunT_weaken; auto.
Qed.

End Grow.

(* ===================== E5_Pres ===================== *)

Section Pres.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation WT := (WT typing_mode).

Ltac destr_WT_E5_Pres HW := destruct HW as [H [T [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

Lemma gvar_dom: forall H x T, HShape typing_mode H -> gvar (ctx_of H) x T -> x \in dom H.
Proof. intros. eapply (proj1 (gen_to_inv H0)); eauto. Qed.

Lemma gvar_inv: forall H x T, HShape typing_mode H -> gvar (ctx_of H) x T -> Inv typing_mode H VR x T.
Proof. intros. eapply (proj1 (gen_to_inv H0)); eauto. Qed.

Lemma Prec_rcd_obj: forall H y D, HShape typing_mode H -> Prec H y (typ_rcd D) ->
  dlabel D <> label_typ mutL ->
  exists T0, binds y (typ_and (typ_bnd T0) (objM typing_mode)) H /\ subrec (open y T0) (typ_rcd D).
Proof.
  introv HSh Hp Hl. destruct (Prec_cases HSh Hp) as [[T0 [Hr [Hi [Hb [E|[E|[E|E]]]]]]]|[S0 [U0 [Hb [Hf E]]]]];
    try discriminate.
  - destruct (objM_cases typing_mode) as [E'|E']; rewrite E' in E; try discriminate.
    unfold marker in E. inversion E; subst. false. apply Hl. reflexivity.
  - eauto.
Qed.

Lemma heap_obj: forall H s Sg y T0, HeapT typing_mode H s Sg ->
  binds y (typ_and (typ_bnd T0) (objM typing_mode)) H ->
  exists ds, binds y (item_obj ds) Sg /\ ObjT typing_mode H s y T0 ds.
Proof. introv Hh Hb. destruct (Hh _ _ Hb) as [Ho _]. apply Ho. auto. Qed.

Lemma ctx_vis_dom: forall H y, mode_visibility' typing_mode = mode_visibility_hide_method -> y \in dom H ->
  ctx_vis (ctx_of H) y.
Proof. intros. apply ctx_of_vis. auto. Qed.

Lemma gvar_marker: forall H y, HShape typing_mode H -> y \in dom H ->
  objM typing_mode = marker -> gvar (ctx_of H) y marker.
Proof. intros. apply (@Prec_gen typing_mode H); auto. apply (@Prec_marker typing_mode H); auto. Qed.

Lemma pres_read: forall yObj wObj m Sg e Lv yVal wVal ds fs,
  WT (config_mk (trm_read (avar_f wObj) m) fs Sg e Lv) ->
  fresh_in_config (cons wVal nil) (config_mk (trm_read (avar_f wObj) m) fs Sg e Lv) ->
  binds wObj yObj e -> binds yObj (item_obj ds) Sg -> defs_has ds (def_fld m (avar_f yVal)) ->
  WT (config_mk (trm_var (avar_f wVal)) fs Sg (e & wVal ~ yVal) (fv_config (config_mk (trm_read (avar_f wObj) m) fs Sg e Lv))).
Proof.
  introv HW Hfr Hbe Hbs Hdh. destr_WT_E5_Pres HW. simpl in Hfr. destruct Hfr as [Hfr _].
  simpl in Ht. rewrite (sig_binds Hbe) in Ht.
  destruct (inv_read Ht) as [x [S [T' [U [Ex [Hx [Hv Hs]]]]]]]. inversion Ex; subst x.
  destruct (CF_fld HSh (gvar_inv HSh Hx)) as [S0 [T0 [Hp [Hs1 Hs2]]]].
  destruct (Prec_rcd_obj HSh Hp ltac:(discriminate)) as [Tobj [Hbo Hsr]].
  destruct (heap_obj Hht Hbo) as [ds' [Hbs' [HF HM]]].
  pose proof (binds_functional Hbs Hbs') as Eds. inversion Eds; subst ds'.
  destruct (HF _ _ _ Hsr) as [ES [v [Hg [Hvd Hvt]]]]. subst S0.
  unfold defs_has in Hdh. simpl in Hdh. rewrite Hg in Hdh. inversion Hdh; subst v.
  assert (HyT: gvar (ctx_of H) yVal U).
  { apply (@vpa_value typing_mode (ctx_of H) yObj T' U yVal Hv).
    - eapply ty_var_sub; eauto. apply tight_gen; auto.
    - intros. apply gvar_marker; auto. }
  exists H T. splits; auto.
  - intros w y Hb. apply binds_push_inv in Hb. destruct Hb as [[E1 E2]|[E1 E2]]; subst.
    + apply Hdom. auto.
    + eapply Hre; eauto.
  - intros w Hw. rewrite dom_push in Hw. rewrite in_union in Hw. destruct Hw as [Hw|Hw].
    + rewrite in_singleton in Hw. subst. notin_solve.
    + auto.
  - intros x Hx'. simpl in Hx'. rewrite in_singleton in Hx'. subst. notin_solve.
  - splits; auto.
    + simpl. rewrite sig_push. case_if. apply ty_trm_var.
      * intros. apply ctx_vis_dom; auto.
      * eapply ty_var_sub; eauto.
    + apply STy_sig_push; auto; notin_solve.
    + apply HeapT_sig_push; auto; notin_solve.
Qed.

Lemma hu_binds_inv: forall Sg yObj m yArg Sg' z v, heap_update Sg yObj m yArg Sg' ->
  binds z v Sg' -> z <> yObj -> binds z v Sg.
Proof.
  introv [Hok [Hok' [Hd [Hb _]]]] Hz Hne.
  assert (Hzd: z \in dom Sg) by (rewrite Hd; eapply binds_in_dom; eauto).
  destruct (get_some Hzd) as [v0 Hg]. specialize (Hb _ _ Hne Hg).
  rewrite (binds_functional Hz Hb). auto.
Qed.

Lemma obj_RecOK: forall H y T0, HShape typing_mode H ->
  binds y (typ_and (typ_bnd T0) (objM typing_mode)) H -> RecOK (open y T0).
Proof.
  introv HSh Hb. destruct (HSh _ _ Hb) as [[T1 [E [Hr _]]]|[S [U [E _]]]]; try discriminate.
  inversion E; subst. auto.
Qed.

End Pres.

(* ===================== E6_Write ===================== *)

Section PresW.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation WT := (WT typing_mode).

Ltac destr_WT_E6_Write HW := destruct HW as [H [T [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

Lemma pres_write: forall yObj wObj m Sg e Lv yArg wArg Sg' fs,
  WT (config_mk (trm_write (avar_f wObj) m (avar_f wArg)) fs Sg e Lv) ->
  heap_update Sg yObj m yArg Sg' -> binds wObj yObj e -> binds wArg yArg e ->
  WT (config_mk (trm_var (avar_f wArg)) fs Sg' e Lv).
Proof.
  introv HW Hu Hbe Hba. destr_WT_E6_Write HW.
  simpl in Ht. rewrite (sig_binds Hbe), (sig_binds Hba) in Ht.
  destruct (inv_write Ht) as [x [y [S [T' [Ex [Ey [Hx [Hy Hs]]]]]]]].
  inversion Ex; inversion Ey; subst x y.
  destruct (CF_fld HSh (gvar_inv HSh Hx)) as [S0 [T0 [Hp [Hs1 Hs2]]]].
  destruct (Prec_rcd_obj HSh Hp ltac:(discriminate)) as [Tobj [Hbo Hsr]].
  destruct (heap_obj Hht Hbo) as [ds [Hbs [HF HM]]].
  destruct (HF _ _ _ Hsr) as [ES _]. subst S0.
  pose proof Hu as Hu'. destruct Hu' as [_ [Hok' [Hd [Hbu [ds1 [ds' [Hb1 [Hdu Hb2]]]]]]]].
  pose proof (binds_functional Hbs Hb1) as Eds. inversion Eds; subst ds1. clear Eds.
  destruct (defs_update_get Hdu) as [Hg1 Hg2].
  assert (HyA: gvar (ctx_of H) yArg T0) by (eapply ty_var_sub; eauto; apply tight_gen; auto).
  assert (HRec := obj_RecOK HSh Hbo).
  exists H T. splits; auto.
  - intros y0. rewrite <- Hd. auto.
  - intros w0 y0 Hb0. rewrite <- Hd. eauto.
  - intros w0 Hw0. rewrite <- Hd. auto.
  - intros x Hx'. simpl in Hx'. rewrite in_singleton in Hx'. subst. rewrite <- Hd.
    apply Hft. simpl. rewrite in_union. right. rewrite in_singleton. auto.
  - intros x0 Hx0. rewrite <- Hd. auto.
  - split.
    { destruct Hfv as [Hfv1 Hfv2]. split.
      - intros y0 ds0 m0 tb Hb0 Hg0 x Hx0. rewrite <- Hd. destruct (classic (y0 = yObj)).
        + subst. pose proof (binds_functional Hb0 Hb2) as E0. inversion E0; subst ds0.
          rewrite Hg2 in Hg0; try discriminate. eapply Hfv1; [exact Hbs | exact Hg0 | exact Hx0].
        + eapply Hfv1; [eapply hu_binds_inv; eauto | exact Hg0 | exact Hx0].
      - intros y0 tb Hb0 x Hx0. rewrite <- Hd. destruct (classic (y0 = yObj)).
        + subst. pose proof (binds_functional Hb0 Hb2) as E0. discriminate.
        + eapply Hfv2; [eapply hu_binds_inv; eauto | exact Hx0]. }
    splits; auto.
    + simpl. rewrite (sig_binds Hba). apply ty_trm_var.
      * intros. apply (@ctx_vis_dom typing_mode); auto. eapply gvar_dom; eauto.
      * eapply ty_var_sub. apply HyA. eapply subtyp_trans; eauto. apply tight_gen; auto.
    + intros y0 P0 Hb0. destruct (Hht _ _ Hb0) as [Ho Hf]. split.
      * intros T1 E1. destruct (Ho _ E1) as [ds0 [Hb3 Hobj]]. destruct (classic (y0 = yObj)).
        -- subst. pose proof (binds_functional Hb0 Hbo) as E2.
           inversion E2; subst T1. exists ds'. split; auto.
           pose proof (binds_functional Hb3 Hbs) as E3. inversion E3; subst ds0. clear E3.
           destruct Hobj as [HF' HM']. split.
           ++ intros a S1 U1 Hsr1. destruct (HF' _ _ _ Hsr1) as [E4 [v [Hg3 [Hv3 Ht3]]]].
              split; auto. destruct (classic (a = m)).
              ** subst a. exists yArg. splits; auto.
                 --- eapply gvar_dom; eauto.
                 --- destruct HRec as [_ [Hu1 _]]. specialize (Hu1 _ _ Hsr Hsr1 eq_refl).
                     inversion Hu1; subst. auto.
              ** exists v. splits; auto. rewrite Hg2; auto. intro Hl. inversion Hl. auto.
           ++ intros m1 TC TZ TR Hsr1. destruct (HM' _ _ _ _ Hsr1) as [tb [Hg3 HL]].
              exists tb. split; auto. rewrite Hg2; auto. discriminate.
        -- exists ds0. split; auto.
      * intros S1 U1 E1. destruct (Hf _ _ E1) as [tb [Hb3 Htb]]. exists tb. split; auto.
        destruct (classic (y0 = yObj)).
        -- subst. pose proof (binds_functional Hb3 Hbs) as E3. discriminate.
        -- apply Hbu; auto.
Qed.

End PresW.

(* ===================== E7_Call ===================== *)

Lemma fv_open_all:
  (forall (t: trm) k x y, y \in fv_trm (open_rec_trm k x t) -> y \in fv_trm t \/ y = x) /\
  (forall (l: lit) k x y, y \in fv_lit (open_rec_lit k x l) -> y \in fv_lit l \/ y = x) /\
  (forall (d: def) k x y, y \in fv_def (open_rec_def k x d) -> y \in fv_def d \/ y = x) /\
  (forall (ds: defs) k x y, y \in fv_defs (open_rec_defs k x ds) -> y \in fv_defs ds \/ y = x).
Proof.
  apply trm_all_mut; intros; simpl in *; repeat rewrite in_union in *; auto;
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H
  | H: ?y \in fv_trm (open_rec_trm _ _ ?T), IH: forall k x y, y \in fv_trm (open_rec_trm k x ?T) -> _ |- _ =>
      destruct (IH _ _ _ H); clear H
  | H: ?y \in fv_lit (open_rec_lit _ _ ?T), IH: forall k x y, y \in fv_lit (open_rec_lit k x ?T) -> _ |- _ =>
      destruct (IH _ _ _ H); clear H
  | H: ?y \in fv_def (open_rec_def _ _ ?T), IH: forall k x y, y \in fv_def (open_rec_def k x ?T) -> _ |- _ =>
      destruct (IH _ _ _ H); clear H
  | H: ?y \in fv_defs (open_rec_defs _ _ ?T), IH: forall k x y, y \in fv_defs (open_rec_defs k x ?T) -> _ |- _ =>
      destruct (IH _ _ _ H); clear H
  | H: ?y \in fv (open_rec _ _ ?a) |- _ => first [destruct (fv_open_typ _ _ _ H) | destruct (fv_open_avar _ _ _ H)]; clear H
  | H: ?y \in fv_typ (open_rec_typ _ _ ?T) |- _ => destruct (fv_open_typ _ _ _ H); clear H
  end; tauto.
Qed.

Lemma fv_open_trm: forall (t: trm) k x y, y \in fv (open_rec k x t) -> y \in fv t \/ y = x.
Proof. apply fv_open_all. Qed.

Lemma rn_upd2id_open_trm: forall x z y w (t: trm), x \notin fv t -> y \notin fv t -> x <> y ->
  rn_trm (upd (upd (fun v => v) x z) y w) (open x (open_rec 1 y t)) = open z (open_rec 1 w t).
Proof. intros. rewrite rn_upd2_open_trm; auto. rewrite rn_id_trm. auto. Qed.

Lemma rn_upd2id_open_typ: forall x z y w (t: typ), x \notin fv t -> y \notin fv t -> x <> y ->
  rn_typ (upd (upd (fun v => v) x z) y w) (open x (open_rec 1 y t)) = open z (open_rec 1 w t).
Proof. intros. rewrite rn_upd2_open; auto. rewrite rn_id_typ. auto. Qed.

Section Call.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).

Definition CS (H: env typ) (y: var) (t: trm) (TC TZ TR: typ) :=
  forall z, z \in dom H -> gvar (ctx_of H) z TZ -> gvar (ctx_of H) y (open z TC) ->
    gtrm (ctx_of H) (open z (open_rec 1 y t)) (open_met z y TR).

Lemma CS_base: forall H y T0 t TC TZ TR L, HShape typing_mode H ->
  binds y (typ_and (typ_bnd T0) (objM typing_mode)) H ->
  (forall xz, xz \notin L -> forall xc, xc <> xz -> xc \notin L ->
     gtrm (ctx_obj_met typing_mode (ctx_of H) (objctx_heap y T0) xz TZ xc TC)
          (open_met xz xc t) (open_met xz xc TR)) ->
  CS H y t TC TZ TR.
Proof.
  introv HSh Hb Ht. intros z Hzd Hz Hy.
  assert (Hyd: y \in dom H) by (eapply binds_in_dom; eauto).
  assert (HyT: gvar (ctx_of H) y (open y T0)).
  { apply (@Prec_gen typing_mode H); auto. exists (typ_and (typ_bnd T0) (objM typing_mode)).
    split; auto. apply pf_bnd. eapply pf_and1. constructor. }
  pick_fresh_gen (L \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv t \u fv TC \u fv TZ \u fv TR \u fv T0 \u \{y} \u \{z}) xz.
  pick_fresh_gen (L \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv t \u fv TC \u fv TZ \u fv TR \u fv T0 \u \{y} \u \{z} \u \{xz}) xc.
  specialize (Ht xz ltac:(notin_solve) xc ltac:(notin_solve) ltac:(notin_solve)).
  rewrite ctx_obj_met_eq in Ht.
  pose proof ((proj1 (subst4 typing_mode)) _ _ _ _ _ Ht eq_refl (ctx_of H) (upd (upd (fun v => v) xz z) xc y)) as Hs.
  rewrite rn_upd2id_open_trm, rn_upd2id_open_typ in Hs by notin_solve.
  apply Hs.
  - intros v T1 Hb1. inversion Hb1; subst.
    + rewrite upd_eq. simpl. rewrite !rn_open_typ. rewrite upd_neq by notin_solve. rewrite upd_eq.
      rewrite upd_neq by notin_solve. rewrite upd_neq by notin_solve. rewrite upd_eq.
      rewrite rn_upd2id_typ by notin_solve. rewrite rn_upd2id_typ by notin_solve.
      apply ty_var_and; auto. apply ty_var_and; auto.
    + match goal with Hb2: ctx_binds _ _ (ctx_push _ _ _ _) |- _ => inversion Hb2; subst end.
      * rewrite upd_neq by notin_solve. rewrite upd_eq. rewrite rn_upd2id_typ by notin_solve. auto.
      * assert (Hg: ctx_binds v T1 (ctx_of H)).
        { unfold vhide in *. destruct (mode_visibility' typing_mode); auto.
          match goal with Hb3: ctx_binds _ _ (ctx_hide _) |- _ => inversion Hb3; subst; auto end. }
        assert (v <> xz). { intro; subst. apply ctx_binds_dom in Hg. assert (xz \notin ctx_dom (ctx_of H)) by notin_solve. contradiction. }
        assert (v <> xc). { intro; subst. apply ctx_binds_dom in Hg. assert (xc \notin ctx_dom (ctx_of H)) by notin_solve. contradiction. }
        rewrite !upd_neq by auto. rewrite rn_upd2id_typ.
        -- apply ty_var_var; auto.
        -- intro Hin. assert (xz \in ctx_fv (ctx_of H)) by (eapply ctx_binds_fv; eauto). assert (xz \notin ctx_fv (ctx_of H)) by notin_solve. contradiction.
        -- intro Hin. assert (xc \in ctx_fv (ctx_of H)) by (eapply ctx_binds_fv; eauto). assert (xc \notin ctx_fv (ctx_of H)) by notin_solve. contradiction.
  - intros Hm v Hv. inversion Hv; subst.
    + rewrite upd_eq. apply ctx_of_vis; auto.
    + match goal with Hv2: ctx_vis (ctx_push _ _ _ _) _ |- _ => inversion Hv2; subst end.
      * rewrite upd_neq by auto. rewrite upd_eq. apply ctx_of_vis; auto.
      * unfold vhide in *. rewrite Hm in *.
        match goal with Hv3: ctx_vis (ctx_hide _) _ |- _ => inversion Hv3 end.
Qed.


Lemma CS_step: forall H y t TC1 TZ1 TR1 TC2 TZ2 TR2,
  CS H y t TC1 TZ1 TR1 -> metstep typing_mode H TC1 TZ1 TR1 TC2 TZ2 TR2 -> CS H y t TC2 TZ2 TR2.
Proof.
  introv Hc [Hz [L [HL1 HL2]]]. intros z Hzd Hz2 Hy2.
  pick_fresh_gen (L \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv TC1 \u fv TZ1 \u fv TR1 \u fv TC2 \u fv TZ2 \u fv TR2) x.
  pick_fresh_gen (L \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv TC1 \u fv TZ1 \u fv TR1 \u fv TC2 \u fv TZ2 \u fv TR2 \u \{x}) x2.
  assert (Hz1: gvar (ctx_of H) z TZ1) by (eapply ty_var_sub; eauto).
  assert (Hy1: gvar (ctx_of H) y (open z TC1)).
  { eapply ty_var_sub. apply Hy2. apply (subst_top_sub _ _ (HL1 x ltac:(notin_solve)) ltac:(notin_solve) Hz2). }
  eapply ty_trm_sub. apply Hc; auto.
  apply (subst_top2_sub _ _ _ (HL2 x ltac:(notin_solve) x2 ltac:(notin_solve) ltac:(notin_solve)) ltac:(notin_solve) ltac:(notin_solve) Hz2 Hy2).
Qed.

Lemma CS_steps: forall H y t TC1 TZ1 TR1 TC2 TZ2 TR2,
  msteps typing_mode H TC1 TZ1 TR1 TC2 TZ2 TR2 -> CS H y t TC1 TZ1 TR1 -> CS H y t TC2 TZ2 TR2.
Proof. introv Hm Hc. induction Hm; auto. apply CS_step with (TC1 := TC2) (TZ1 := TZ2) (TR1 := TR2); auto. Qed.

End Call.

(* ===================== E8_PresCall ===================== *)

Section PresC.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation WT := (WT typing_mode).

Ltac destr_WT_E8_PresCall HW := destruct HW as [H [T [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

Lemma pres_call: forall yObj wObj m Sg e Lv Lv' wArg t ds fs,
  WT (config_mk (trm_call (avar_f wObj) m (avar_f wArg)) fs Sg e Lv) ->
  binds yObj (item_obj ds) Sg -> defs_has ds (def_met m t) -> binds wObj yObj e ->
  WT (config_mk (open wArg (open_rec 1 wObj t)) fs Sg e Lv').
Proof.
  introv HW Hbs Hdh Hbe. destr_WT_E8_PresCall HW.
  simpl in Ht. rewrite (sig_binds Hbe) in Ht.
  destruct (inv_call Ht) as [x [z [TC [TZ [TR [Ex [Ez [Hx [Hz [Hxc Hs]]]]]]]]]].
  inversion Ex; inversion Ez; subst x z.
  destruct (CF_met HSh (gvar_inv HSh Hx)) as [TC0 [TZ0 [TR0 [Hp Hms]]]].
  destruct (Prec_rcd_obj HSh Hp ltac:(discriminate)) as [Tobj [Hbo Hsr]].
  destruct (heap_obj Hht Hbo) as [ds' [Hbs' [HF HM]]].
  pose proof (binds_functional Hbs Hbs') as Eds. inversion Eds; subst ds'. clear Eds.
  destruct (HM _ _ _ _ Hsr) as [tb [Hg [L HL]]].
  unfold defs_has in Hdh. simpl in Hdh. rewrite Hg in Hdh. inversion Hdh; subst tb.
  assert (Hc: CS typing_mode H yObj (rn_trm (sig e) t) TC0 TZ0 TR0) by (eapply CS_base; eauto).
  assert (Hc': CS typing_mode H yObj (rn_trm (sig e) t) TC TZ TR) by (eapply CS_steps; eauto).
  exists H T. splits; auto.
  - intros x Hx'. apply fv_open_trm in Hx'. destruct Hx' as [Hx'|Hx'].
    + apply fv_open_trm in Hx'. destruct Hx' as [Hx'|Hx'].
      * destruct Hfv as [Hfv1 _]. eapply Hfv1; eauto.
      * subst. apply Hft. simpl. rewrite in_union. left. rewrite in_singleton. auto.
    + subst. apply Hft. simpl. rewrite in_union. right. rewrite in_singleton. auto.
  - splits; auto. rewrite !rn_open_trm. rewrite (sig_binds Hbe).
    eapply ty_trm_sub; [| exact Hs]. apply Hc'; auto. eapply gvar_dom; eauto.
Qed.

End PresC.

(* ===================== E9_PresApp ===================== *)

Section PresA.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation WT := (WT typing_mode).

Ltac destr_WT_E9_PresApp HW := destruct HW as [H [T [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

Lemma subst_top_trm2: forall G x vk S u U z,
  gtrm (ctx_push G x vk S) (open x u) (open x U) ->
  x \notin ctx_dom G \u ctx_fv G \u fv S \u fv u \u fv U ->
  gvar G z S ->
  (mode_visibility' typing_mode = mode_visibility_hide_method -> ctx_vis G z) ->
  gtrm G (open z u) (open z U).
Proof.
  introv Ht Hx Hz Hv.
  pose proof ((proj1 (subst4 typing_mode)) _ _ _ _ _ Ht eq_refl G (upd (fun v => v) x z)) as Hs.
  rewrite rn_open_trm, rn_open_typ, upd_eq, rn_updid_trm, rn_updid_typ in Hs by notin_solve.
  apply Hs.
  - apply SubH_top; auto.
  - apply VisH_top; auto.
Qed.

Definition FS (H: env typ) (t: trm) (S U: typ) :=
  forall z, z \in dom H -> gvar (ctx_of H) z S -> gtrm (ctx_of H) (open z t) (open z U).

Lemma FS_base: forall H t S U L,
  (forall x, x \notin L -> gtrm (ctx_push (ctx_of H) x v_par S) (open x t) (open x U)) ->
  FS H t S U.
Proof.
  introv HL. intros z Hzd Hz.
  pick_fresh_gen (L \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv S \u fv t \u fv U) x.
  apply (subst_top_trm2 _ _ (HL x ltac:(notin_solve)) ltac:(notin_solve) Hz).
  intros. apply ctx_of_vis; auto.
Qed.

Lemma FS_step: forall H t S1 T1 S2 T2, FS H t S1 T1 -> funstep typing_mode H S1 T1 S2 T2 ->
  FS H t S2 T2.
Proof.
  introv Hf [Hs [L HL]]. intros z Hzd Hz.
  pick_fresh_gen (L \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv S2 \u fv T1 \u fv T2) x.
  eapply ty_trm_sub. apply Hf; auto. eapply ty_var_sub; eauto.
  apply (subst_top_sub _ _ (HL x ltac:(notin_solve)) ltac:(notin_solve) Hz).
Qed.

Lemma FS_steps: forall H t S1 T1 S2 T2, fsteps typing_mode H S1 T1 S2 T2 -> FS H t S1 T1 ->
  FS H t S2 T2.
Proof. introv Hm Hc. induction Hm; auto. apply FS_step with (S1 := S2) (T1 := T2); auto. Qed.

Lemma pres_apply: forall yFun wFun wArg Sg e Lv Lv' t fs,
  WT (config_mk (trm_apply (avar_f wFun) (avar_f wArg)) fs Sg e Lv) ->
  binds yFun (item_fun t) Sg -> binds wFun yFun e ->
  WT (config_mk (open wArg t) fs Sg e Lv').
Proof.
  introv HW Hbs Hbe. destr_WT_E9_PresApp HW.
  simpl in Ht. rewrite (sig_binds Hbe) in Ht.
  destruct (inv_apply Ht) as [x [z [S [U [Ex [Ez [Hx [Hz Hs]]]]]]]].
  inversion Ex; inversion Ez; subst x z.
  destruct (CF_fun HSh (gvar_inv HSh Hx)) as [S0 [T0 [Hp Hms]]].
  destruct (Prec_cases HSh Hp) as [[T1 [Hr [Hi [Hb [E|[E|[E|E]]]]]]]|[S1 [U1 [Hb [Hf E]]]]];
    try discriminate.
  - destruct (objM_cases typing_mode) as [E'|E']; rewrite E' in E; discriminate.
  - apply recd_subrec in E; [inversion E | apply Hr].
  - inversion E; subst S1 U1.
    destruct (Hht _ _ Hb) as [_ Hfn]. destruct (Hfn _ _ eq_refl) as [tb [Hbs' [L HL]]].
    pose proof (binds_functional Hbs Hbs') as Et. inversion Et; subst tb. clear Et.
    assert (Hc: FS H (rn_trm (sig e) t) S0 T0) by (eapply FS_base; eauto).
    assert (Hc': FS H (rn_trm (sig e) t) S U) by (eapply FS_steps; eauto).
    exists H T. splits; auto.
    + intros x Hx'. apply fv_open_trm in Hx'. destruct Hx' as [Hx'|Hx'].
      * destruct Hfv as [_ Hfv2]. eapply Hfv2; eauto.
      * subst. apply Hft. simpl. rewrite in_union. right. rewrite in_singleton. auto.
    + splits; auto. rewrite rn_open_trm.
      eapply ty_trm_sub; [| exact Hs]. apply Hc'; auto. eapply gvar_dom; eauto.
Qed.

End PresA.

(* ===================== E10_PresLet ===================== *)

Section PresL.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation WT := (WT typing_mode).

Ltac destr_WT_E10_PresLet HW := destruct HW as [H [T [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

Lemma pres_letvar: forall t Sg e Lv Lv' x fs,
  WT (config_mk (trm_var (avar_f x)) (stack_cons (frame_let t) fs) Sg e Lv) ->
  WT (config_mk (open x t) fs Sg e Lv').
Proof.
  introv HW. destr_WT_E10_PresLet HW. simpl in Ht.
  destruct (inv_var Ht) as [x' [Ex Hx]]. inversion Ex; subst x'.
  inversion Hst; subst.
  exists H U. splits; auto.
  - intros y Hy. apply fv_open_trm in Hy. destruct Hy as [Hy|Hy].
    + apply Hfs. unfold fv; simpl. rewrite in_union. left. exact Hy.
    + subst. apply Hft. simpl. rewrite in_singleton. auto.
  - intros y Hy. apply Hfs. unfold fv; simpl. rewrite in_union. right. exact Hy.
  - splits; auto. rewrite rn_open_trm.
    pick_fresh_gen (L \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv T \u fv (rn_trm (sig e) t) \u fv U) x0.
    eapply (subst_top_trm _ (H2 x0 ltac:(notin_solve)) ltac:(notin_solve) Hx).
    intros. apply ctx_of_vis. eapply gvar_dom; eauto.
Qed.

Lemma pres_push: forall s t fs Sg e Lv Lv',
  WT (config_mk (trm_let s t) fs Sg e Lv) ->
  WT (config_mk s (stack_cons (frame_let t) fs) Sg e Lv').
Proof.
  introv HW. destr_WT_E10_PresLet HW. simpl in Ht.
  destruct (inv_let Ht) as [L [T1 [U [Hs [Hu HU]]]]].
  exists H T1. splits; auto.
  - intros y Hy. apply Hft. simpl. rewrite in_union. left. auto.
  - intros y Hy. unfold fv in Hy; simpl in Hy. rewrite in_union in Hy. destruct Hy as [Hy|Hy].
    + apply Hft. simpl. rewrite in_union. right. auto.
    + apply Hfs. auto.
  - splits; auto. apply sty_cons with (L := L \u ctx_dom (ctx_of H)) (U := T); auto.
    intros x Hx. eapply ty_trm_sub. apply Hu. notin_solve.
    eapply weaken_gsub; eauto. apply ctx_incl_push_fresh. notin_solve.
Qed.

End PresL.

(* ===================== E11_Alloc ===================== *)

Lemma HeapFV_push: forall Sg y it, HeapFV Sg -> y \notin fv_in_values fv Sg ->
  (forall ds m tb, it = item_obj ds -> get_def (label_met m) ds = Some (def_met m tb) ->
     forall x, x \in fv tb -> x \notin dom Sg /\ x <> y) ->
  (forall tb, it = item_fun tb -> forall x, x \in fv tb -> x \notin dom Sg /\ x <> y) ->
  HeapFV (Sg & y ~ it).
Proof.
  introv [H1 H2] Hy Ho Hf. split.
  - intros y0 ds m tb Hb Hg x Hx. rewrite dom_push. apply binds_push_inv in Hb.
    destruct Hb as [[E1 E2]|[E1 E2]]; subst.
    + destruct (Ho _ _ _ eq_refl Hg _ Hx). notin_solve.
    + assert (x <> y).
      { intro; subst. pose proof (fv_in_values_binds _ E2 Hy) as Hn. simpl in Hn.
        apply Hn. eapply fv_get_def_met; eauto. }
      assert (x \notin dom Sg) by (eapply H1; eauto). notin_solve.
  - intros y0 tb Hb x Hx. rewrite dom_push. apply binds_push_inv in Hb.
    destruct Hb as [[E1 E2]|[E1 E2]]; subst.
    + destruct (Hf _ eq_refl _ Hx). notin_solve.
    + assert (x <> y).
      { intro; subst. pose proof (fv_in_values_binds _ E2 Hy) as Hn. simpl in Hn. auto. }
      assert (x \notin dom Sg) by (eapply H2; eauto). notin_solve.
Qed.

Lemma fresh2: forall L y w, fresh L 2 (cons y (cons w nil)) -> y \notin L /\ w \notin L /\ y <> w.
Proof. introv Hf. simpl in Hf. destruct Hf as [H1 [H2 _]]. splits; notin_solve. Qed.

Ltac nsF := match goal with Hin: ?x \in ?A |- False => let Hn := fresh in assert (Hn: x \notin A) by notin_solve; exact (Hn Hin) end.

Section Alloc.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation WT := (WT typing_mode).

Ltac destr_WT_E11_Alloc HW := destruct HW as [H [Tt [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

(* common part: the new term and the structural invariants *)
Lemma alloc_common: forall t2 fs Sg e H y w P it Tl U Tt L (Lv': vars),
  ok Sg -> ok e -> (forall y0, y0 \in dom H <-> y0 \in dom Sg) ->
  (forall w0 y0, binds w0 y0 e -> y0 \in dom Sg) ->
  (forall w0, w0 \in dom e -> w0 \notin dom Sg) ->
  (forall x, x \in fv t2 -> x \notin dom Sg) -> (forall x, x \in fv fs -> x \notin dom Sg) ->
  y \notin dom Sg \u dom e \u fv t2 \u fv fs \u fv_in_values fv Sg \u fv_in_values fv e ->
  w \notin dom Sg \u dom e \u fv t2 \u fv fs \u fv_in_values fv Sg \u \{y} ->
  HeapFV (Sg & y ~ it) -> HShape typing_mode (H & y ~ P) ->
  (forall x, x \notin L -> gtrm (ctx_push (ctx_of H) x v_let Tl) (open x (rn_trm (sig e) t2)) U) ->
  gsub (ctx_of H) U Tt -> P = Tl ->
  STy typing_mode H (sig e) fs Tt ->
  HeapT typing_mode (H & y ~ P) (sig (e & w ~ y)) (Sg & y ~ it) ->
  WT (config_mk (open w t2) fs (Sg & y ~ it) (e & w ~ y) (fv_config (config_mk t2 fs Sg e \{}))).
Proof.
  intros t2 fs Sg e H y w P it Tl U Tt L Lv' Hok Hoke Hdom Hre Hde Hft Hfs Hy Hw Hfv HSh Hb HUU EP Hst Hht. subst P.
  assert (HyH: y \notin dom H) by (intro Hin; apply Hdom in Hin; nsF).
  exists (H & y ~ Tl) Tt. splits.
  - apply ok_push; auto; notin_solve.
  - apply ok_push; auto; notin_solve.
  - intros y0. rewrite !dom_push, !in_union. rewrite Hdom. tauto.
  - intros w0 y0 Hb0. rewrite dom_push, in_union. apply binds_push_inv in Hb0.
    destruct Hb0 as [[E1 E2]|[E1 E2]]; subst.
    + left. rewrite in_singleton. auto.
    + right. eauto.
  - intros w0 Hw0. rewrite dom_push in *. rewrite in_union in Hw0. destruct Hw0 as [Hw0|Hw0].
    + rewrite in_singleton in Hw0. subst. notin_solve.
    + assert (w0 <> y) by (intro; subst; nsF). assert (w0 \notin dom Sg) by auto. notin_solve.
  - intros x Hx. rewrite dom_push. apply fv_open_trm in Hx. destruct Hx as [Hx|Hx].
    + assert (x <> y) by (intro; subst; nsF). assert (x \notin dom Sg) by auto. notin_solve.
    + subst. notin_solve.
  - intros x Hx. rewrite dom_push.
    assert (x <> y) by (intro; subst; nsF). assert (x \notin dom Sg) by auto. notin_solve.
  - splits; auto.
    + rewrite rn_open_trm. rewrite sig_push. case_if. rewrite rn_sig_push_trm by notin_solve.
      pick_fresh_gen (L \u ctx_dom (ctx_of (H & y ~ Tl)) \u ctx_fv (ctx_of (H & y ~ Tl)) \u fv Tl \u fv (rn_trm (sig e) t2) \u fv U) x0.
      eapply ty_trm_sub.
      * apply (subst_top_trm _ (weaken_H_push Tl HyH (Hb x0 ltac:(notin_solve))) ltac:(notin_solve)).
        -- apply ty_var_var. apply ctx_of_binds. apply binds_push_eq.
        -- intros. apply ctx_of_vis. rewrite dom_push, in_union, in_singleton. auto.
      * apply weaken_H_sub; auto.
    + apply STy_sig_push. apply STy_weaken; auto. notin_solve.
Qed.


Lemma HShape_push: forall H y P, HShape typing_mode H ->
  ObjShape typing_mode y P \/ FunShape typing_mode P -> HShape typing_mode (H & y ~ P).
Proof.
  introv HS Hn. intros y0 P0 Hb. apply binds_push_inv in Hb.
  destruct Hb as [[E1 E2]|[E1 E2]]; subst; auto.
Qed.

Lemma pres_letfun: forall T t1 t2 Sg e Lv (Lv': vars) y w fs,
  WT (config_mk (trm_lit (lit_fun T t1) t2) fs Sg e Lv) ->
  fresh_in_config (cons y (cons w nil)) (config_mk (trm_lit (lit_fun T t1) t2) fs Sg e Lv) ->
  WT (config_mk (open w t2) fs (Sg & y ~ item_fun t1) (e & w ~ y) Lv').
Proof.
  introv HW Hfr. destr_WT_E11_Alloc HW. simpl in Ht.
  destruct (inv_lit Ht) as [L1 [Tl [U [Hl [Hb HUU]]]]].
  destruct (inv_lit_fun Hl) as [Hmf [U0 [L2 [ETl Hbody]]]]. subst Tl.
  destruct (fresh2 Hfr) as [Hy [Hw Hyw]]. simpl in Hy, Hw.
  change (fv_trm t1) with (fv t1) in *. change (fv_trm t2) with (fv t2) in *.
  assert (HyH: y \notin dom H) by (intro Hin; apply Hdom in Hin; nsF).
  assert (Hft1: forall x, x \in fv t1 -> x \notin dom Sg).
  { intros. apply Hft. simpl. rewrite !in_union. auto. }
  assert (Hft2: forall x, x \in fv t2 -> x \notin dom Sg).
  { intros. apply Hft. simpl. rewrite !in_union. auto. }
  eapply alloc_common with (P := typ_fun (rn_typ (sig e) T) U0) (L := L1); eauto.
  - apply HeapFV_push; auto.
    + intros. discriminate.
    + intros tb E x Hx. inversion E; subst. split; auto. intro; subst. nsF.
  - apply HShape_push; auto. right. exists (rn_typ (sig e) T) U0. auto.
  - apply HeapT_extend; [ (apply HeapT_sig_push; auto) | auto | auto | intros; discriminate | ].
    introv E. inversion E; subst. exists t1. split; auto. exists L2. intros x Hx.
    rewrite rn_sig_push_trm by notin_solve. apply weaken_H_push; auto.
Qed.

End Alloc.

(* ===================== E12_Obj ===================== *)

Lemma rn_id_defs: forall ds, rn_defs (fun x => x) ds = ds.
Proof. apply rn_id_all. Qed.

Lemma rn_updid_open_defs: forall x y k (ds: defs), x \notin fv ds ->
  rn_defs (upd (fun v => v) x y) (open_rec k x ds) = open_rec k y ds.
Proof. intros. rewrite rn_upd_open_defs; auto. rewrite rn_id_defs. auto. Qed.

Lemma rn_sig_push_defs: forall e w y ds, w \notin fv ds ->
  rn_defs (sig (e & w ~ y)) ds = rn_defs (sig e) ds.
Proof.
  intros. apply rn_ext_defs. intros. apply sig_push_neq. intro; subst. auto.
Qed.

Lemma fv_open_defs: forall (ds: defs) k x y, y \in fv (open_rec k x ds) -> y \in fv ds \/ y = x.
Proof. intros. apply (proj2 (proj2 (proj2 fv_open_all))) in H. auto. Qed.

Section Obj.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).

Lemma weaken_SubH: forall G G' t T, gtrm G t T -> SubH typing_mode G G' (fun x => x) ->
  VisH typing_mode G G' (fun x => x) -> gtrm G' t T.
Proof.
  intros. pose proof ((proj1 (subst4 typing_mode)) _ _ _ _ _ H eq_refl G' (fun x => x) H0 H1) as Hs.
  rewrite rn_id_trm, rn_id_typ in Hs. auto.
Qed.

Lemma SubH_self: forall H y P S, y \notin dom H ->
  gvar (ctx_of (H & y ~ P)) y S ->
  SubH typing_mode (ctx_push (ctx_of H) y v_self S) (ctx_of (H & y ~ P)) (fun x => x).
Proof.
  introv Hy Hys. intros v T Hb. rewrite rn_id_typ. inversion Hb; subst; auto.
  apply ty_var_var. eapply incl_ctx_of; eauto.
Qed.

Lemma SubH_lit_heap: forall H y P T xz TZ xc TC,
  y \notin dom H -> xz \notin dom H \u \{y} -> xc \notin dom H \u \{y} \u \{xz} ->
  gvar (ctx_of (H & y ~ P)) y (open y T) ->
  SubH typing_mode (ctx_obj_met typing_mode (ctx_of H) (objctx_lit y T) xz TZ xc TC)
    (ctx_obj_met typing_mode (ctx_of (H & y ~ P)) (objctx_heap y T) xz TZ xc TC) (fun x => x).
Proof.
  introv Hy Hz Hc Hys. rewrite !ctx_obj_met_eq. simpl.
  intros v T0 Hb. rewrite rn_id_typ. inversion Hb; subst.
  - apply ty_var_var. constructor.
  - match goal with Hb2: ctx_binds _ _ (ctx_push _ _ _ _) |- _ => inversion Hb2; subst end.
    + apply ty_var_var. apply ctx_binds_n; auto. constructor.
    + assert (Hb3: ctx_binds v T0 (ctx_push (ctx_of H) y v_self (open y T))).
      { unfold vhide in *. destruct (mode_visibility' typing_mode); auto.
        match goal with Hb4: ctx_binds _ _ (ctx_hide _) |- _ => inversion Hb4; subst; auto end. }
      assert (Hin: ctx_incl (ctx_of (H & y ~ P))
        (ctx_push (ctx_push (vhide typing_mode (ctx_of (H & y ~ P))) xz v_par TZ) xc v_recv
          (typ_and (open xz TC) (typ_and (open y T) (open xc T))))).
      { intros u U Hu. apply ctx_binds_n.
        - intro; subst. apply ctx_binds_dom in Hu. eapply (@ctx_of_dom (H & y ~ P)); [|exact Hu].
          rewrite dom_push. notin_solve.
        - apply ctx_binds_n.
          + intro; subst. apply ctx_binds_dom in Hu. eapply (@ctx_of_dom (H & y ~ P)); [|exact Hu].
            rewrite dom_push. notin_solve.
          + unfold vhide. destruct (mode_visibility' typing_mode); auto. constructor. auto. }
      inversion Hb3; subst.
      * eapply weaken_gvar; eauto.
      * apply ty_var_var. apply Hin. eapply incl_ctx_of; eauto.
Qed.

Lemma VisH_lit_heap: forall H y P T xz TZ xc TC,
  VisH typing_mode (ctx_obj_met typing_mode (ctx_of H) (objctx_lit y T) xz TZ xc TC)
    (ctx_obj_met typing_mode (ctx_of (H & y ~ P)) (objctx_heap y T) xz TZ xc TC) (fun x => x).
Proof.
  intros. rewrite !ctx_obj_met_eq. simpl. intros Hm v Hv.
  unfold vhide in *. rewrite Hm in *. inversion Hv; subst.
  - constructor.
  - apply ctx_vis_n; auto.
    match goal with Hv2: ctx_vis (ctx_push _ _ _ _) _ |- _ => inversion Hv2; subst end.
    + constructor.
    + match goal with Hv3: ctx_vis (ctx_hide _) _ |- _ => inversion Hv3 end.
Qed.

End Obj.

(* ===================== E13_PresObj ===================== *)

Section PresO.
Context (typing_mode: Mode).
Notation gsub G T U := (@subtyping (subtyp typing_mode) G objctx_empty empty T U).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).
Notation gtrm G t T := (@obj_typing _ (ty_trm typing_mode) G objctx_empty empty t T).
Notation WT := (WT typing_mode).

Ltac destr_WT_E13_PresObj HW := destruct HW as [H [Tt [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

Lemma pres_letobj: forall T ds t Sg e Lv (Lv': vars) y w fs,
  WT (config_mk (trm_lit (lit_obj T ds) t) fs Sg e Lv) ->
  fresh_in_config (cons y (cons w nil)) (config_mk (trm_lit (lit_obj T ds) t) fs Sg e Lv) ->
  WT (config_mk (open w t) fs (Sg & y ~ item_obj (deref_defs (e & w ~ y) (open w ds))) (e & w ~ y) Lv').
Proof.
  introv HW Hfr. destr_WT_E13_PresObj HW. simpl in Ht.
  destruct (inv_lit Ht) as [L1 [Tl [U [Hl [Hb HUU]]]]].
  destruct (inv_lit_obj Hl) as [ETl [Hind [L2 Hds]]]. subst Tl.
  rewrite typ_objlit_eq in Hb.
  destruct (fresh2 Hfr) as [Hy [Hw Hyw]]. simpl in Hy, Hw.
  change (fv_defs ds) with (fv ds) in *. change (fv_trm t) with (fv t) in *.
  assert (HyH: y \notin dom H) by (intro Hin; apply Hdom in Hin; nsF).
  assert (Hftd: forall x, x \in fv ds -> x \notin dom Sg).
  { intros. apply Hft. simpl. rewrite !in_union. auto. }
  assert (Hftt: forall x, x \in fv t -> x \notin dom Sg).
  { intros. apply Hft. simpl. rewrite !in_union. auto. }
  set (Ts := rn_typ (sig e) T) in *. set (dss := rn_defs (sig e) ds) in *.
  set (P := typ_and (typ_bnd Ts) (objM typing_mode)).
  set (H' := H & y ~ P).
  set (e' := e & w ~ y).
  set (dsH := deref_defs e' (open w ds)).
  assert (Edss: rn_defs (sig e') (open w ds) = open y dss).
  { unfold e', dss. rewrite rn_open_defs. rewrite sig_push. case_if.
    rewrite rn_sig_push_defs; auto; notin_solve. }
  (* Step A: rename the self variable to y *)
  assert (Hdy: @obj_typing _ (ty_defs typing_mode) (ctx_of H) (objctx_lit y Ts) empty (open y dss) (open y Ts)).
  { pick_fresh_gen (L2 \u ctx_dom (ctx_of H) \u ctx_fv (ctx_of H) \u fv Ts \u fv dss \u \{y}) x0.
    pose proof ((proj2 (proj2 (proj2 (subst4 typing_mode)))) _ _ _ _ _ (Hds x0 ltac:(notin_solve)) eq_refl
      (ctx_of H) (objctx_lit y Ts) (upd (fun v => v) x0 y)) as Hs.
    rewrite rn_updid_open_defs, rn_open_typ, upd_eq, rn_updid_typ in Hs by notin_solve.
    apply Hs. split; [|split]; simpl.
    - apply SubH_push'.
      + intros v T0 Hb0. rewrite rn_id_typ. apply ty_var_var. auto.
      + notin_solve.
      + apply ctx_of_dom; auto.
      + rewrite rn_open_typ, upd_eq, rn_updid_typ by notin_solve. auto.
    - apply VisH_push. intros Hm v Hv. auto.
    - rewrite upd_eq, rn_updid_typ by notin_solve. auto. }
  destruct (defs_decs Hdy) as [Hdec HRec].
  assert (HSh': HShape typing_mode H').
  { apply HShape_push; auto. left. exists Ts. splits; auto; apply indep_rn; auto. }
  assert (HyP: gvar (ctx_of H') y (open y Ts)).
  { apply (@Prec_gen typing_mode H'); auto. exists P. split.
    - apply binds_push_eq.
    - apply pf_bnd. eapply pf_and1. constructor. }
  assert (Hoke': ok e') by (apply ok_push; auto; notin_solve).
  assert (Hrng: forall w0 y0, binds w0 y0 e' -> y0 \notin dom e').
  { intros w0 y0 Hb0. unfold e' in *. rewrite dom_push. apply binds_push_inv in Hb0.
    destruct Hb0 as [[E1 E2]|[E1 E2]]; subst.
    - notin_solve.
    - assert (y0 \in dom Sg) by eauto.
      assert (y0 \notin dom e) by (intro Hin; apply Hde in Hin; auto).
      assert (y0 <> w) by (intro; subst; nsF). notin_solve. }
  assert (HObj: ObjT typing_mode H' (sig e') y Ts dsH).
  { split.
    - intros a S0 U0 Hsr. destruct (Hdec _ Hsr) as [d [Hg Hd]]. simpl in Hg.
      inversion Hd; subst.
      assert (Hv': gvar (ctx_of H') t0 U0).
      { match goal with Hv0: @obj_typing var _ _ objctx_empty empty t0 U0 |- _ => pose proof (subst_var Hv0 (@SubH_self typing_mode H y P _ HyH HyP)) as Hs end. rewrite rn_id_typ in Hs. auto. }
      split; auto. exists t0. splits.
      + unfold dsH. rewrite get_def_deref. rewrite <- Edss in Hg. rewrite get_def_rn in Hg.
        destruct (get_def (label_fld a) (open w ds)) as [d0|] eqn:Eg; try discriminate.
        inversion Hg. destruct d0; try discriminate. simpl in *.
        destruct a0 as [n0|v0]; simpl in *; [discriminate|].
        rewrite deref_avar_sig; auto.
      + eapply gvar_dom; eauto.
      + auto.
    - intros m TC TZ TR Hsr. destruct (Hdec _ Hsr) as [d [Hg Hd]]. simpl in Hg.
      inversion Hd; subst.
      rewrite <- Edss in Hg. rewrite get_def_rn in Hg.
      destruct (get_def (label_met m) (open w ds)) as [d0|] eqn:Eg; try discriminate.
      inversion Hg. destruct d0; try discriminate. simpl in *.
      match goal with E: def_met _ _ = def_met _ _ |- _ => inversion E; subst end.
      exists t1. split.
      + unfold dsH. rewrite get_def_deref. rewrite Eg. reflexivity.
      + match goal with Hm0: forall xz, xz \notin ?L3 -> forall xc, _ |- _ =>
          exists (L3 \u dom H \u \{y}); intros xz Hxz xc Hne Hxc; eapply weaken_SubH;
          [apply Hm0; notin_solve | apply SubH_lit_heap; auto; notin_solve | apply VisH_lit_heap] end. }
  (* Step D: common part *)
  eapply alloc_common with (P := P) (L := L1) (it := item_obj dsH); eauto.
  - apply HeapFV_push; auto.
    + intros ds0 m tb E Hg x Hx. inversion E; subst ds0.
      unfold dsH in Hg. rewrite get_def_deref in Hg.
      destruct (get_def (label_met m) (open w ds)) as [d0|] eqn:Eg; try discriminate.
      inversion Hg. destruct d0; try discriminate. simpl in *.
      match goal with E: def_met _ _ = def_met _ _ |- _ => inversion E; subst end.
      assert (Hx2: x \in fv (open w ds)) by (eapply fv_get_def_met; eauto).
      apply fv_open_defs in Hx2. destruct Hx2 as [Hx2|Hx2].
      * split; auto. intro; subst. nsF.
      * subst. split; [notin_solve | auto].
    + intros. discriminate.
  - apply HeapT_extend; [ (apply HeapT_sig_push; auto) | auto | auto | | intros; discriminate ].
    intros T0 E. unfold P in E. inversion E; subst. exists dsH. split; auto.
Qed.

End PresO.

(* ===================== E14_Pres ===================== *)

Section Preservation.
Context (typing_mode: Mode).

Lemma WT_Lv: forall t fs Sg e Lv Lv',
  WT typing_mode (config_mk t fs Sg e Lv) -> WT typing_mode (config_mk t fs Sg e Lv').
Proof. intros. exact H. Qed.

Lemma preservation: forall C C', WT typing_mode C -> red C C' -> WT typing_mode C'.
Proof.
  introv HW Hr. inversion Hr; subst.
  - eapply pres_read; eauto.
  - eapply WT_Lv. eapply pres_write; eauto.
  - eapply pres_call; eauto.
  - eapply pres_apply; eauto.
  - eapply pres_letfun; eauto.
  - eapply pres_letobj; eauto.
  - eapply pres_letvar; eauto.
  - eapply pres_push; eauto.
Qed.

End Preservation.

(* ===================== E15_Prog ===================== *)

Fixpoint upd_env (E: list (var * item)) (y: var) (it: item) : list (var * item) :=
  match E with
  | nil => nil
  | cons (x, v) E' => cons (x, If x = y then it else v) (upd_env E' y it)
  end.

Lemma upd_env_push: forall (E: env item) x v y it,
  upd_env (E & x ~ v) y it = upd_env E y it & x ~ (If x = y then it else v).
Proof. intros. rewrite <- !cons_to_push. reflexivity. Qed.

Lemma upd_env_empty: forall y it, upd_env empty y it = empty.
Proof. intros. rewrite empty_def. reflexivity. Qed.

Lemma upd_env_dom: forall (E: env item) y it, dom (upd_env E y it) = dom E.
Proof.
  intros E. induction E as [|E x v IH] using env_ind; intros.
  - rewrite upd_env_empty. auto.
  - rewrite upd_env_push, !dom_push, IH. auto.
Qed.

Lemma upd_env_ok: forall (E: env item) y it, ok E -> ok (upd_env E y it).
Proof.
  intros E. induction E as [|E x v IH] using env_ind; intros.
  - rewrite upd_env_empty. auto.
  - rewrite upd_env_push. destruct (ok_push_inv H). apply ok_push; auto.
    rewrite upd_env_dom. auto.
Qed.

Lemma upd_env_binds_neq: forall (E: env item) y it z v, binds z v E -> z <> y ->
  binds z v (upd_env E y it).
Proof.
  intros E. induction E as [|E x v0 IH] using env_ind; intros.
  - false. eapply binds_empty_inv; eauto.
  - rewrite upd_env_push. apply binds_push_inv in H. destruct H as [[E1 E2]|[E1 E2]]; subst.
    + case_if. apply binds_push_eq.
    + apply binds_push_neq; auto.
Qed.

Lemma upd_env_binds_eq: forall (E: env item) y it, y \in dom E -> binds y it (upd_env E y it).
Proof.
  intros E. induction E as [|E x v0 IH] using env_ind; intros.
  - rewrite dom_empty in H. rewrite in_empty in H. false.
  - rewrite upd_env_push. rewrite dom_push in H. rewrite in_union in H.
    destruct (classic (y = x)).
    + subst. case_if. apply binds_push_eq.
    + apply binds_push_neq; auto. apply IH. destruct H; auto. rewrite in_singleton in H. false.
Qed.

Lemma heap_update_exists: forall Sg yObj ds m yArg ds', ok Sg ->
  binds yObj (item_obj ds) Sg -> defs_update ds m yArg ds' ->
  exists Sg', heap_update Sg yObj m yArg Sg'.
Proof.
  intros. exists (upd_env Sg yObj (item_obj ds')). unfold heap_update. splits.
  - auto.
  - apply upd_env_ok; auto.
  - rewrite upd_env_dom. auto.
  - intros. apply upd_env_binds_neq; auto.
  - exists ds ds'. splits; auto. apply upd_env_binds_eq. eapply binds_in_dom; eauto.
Qed.

Section Progress.
Context (typing_mode: Mode).
Notation gvar G x T := (@obj_typing _ (ty_var typing_mode) G objctx_empty empty x T).

Ltac destr_WT_E15_Prog HW := destruct HW as [H [T [Hok [Hoke [Hdom [Hre [Hde [Hft [Hfs [Hfv [HSh [Ht [Hst Hht]]]]]]]]]]]]].

Lemma var_in_e: forall H (e: env var) (Sg: heap) x U, HShape typing_mode H ->
  (forall y, y \in dom H <-> y \in dom Sg) -> x \notin dom Sg ->
  gvar (ctx_of H) (sig e x) U -> binds x (sig e x) e.
Proof.
  introv HSh Hdom Hx Hg. destruct (classic (x \in dom e)).
  - destruct (get_some H0) as [v Hv]. rewrite (sig_binds Hv). auto.
  - rewrite sig_notin in Hg; auto. apply gvar_dom in Hg; auto. apply Hdom in Hg. false.
Qed.

Lemma progress: forall C, WT typing_mode C -> answer C \/ exists C', red C C'.
Proof.
  intros [t fs Sg e Lv] HW. destr_WT_E15_Prog HW.
  destruct t as [a|a m|a b|t1 t2|l t2|a m b|a m b]; simpl in Ht.
  - destruct (inv_var Ht) as [x [Ex _]]. destruct a as [n|x0]; simpl in Ex; inversion Ex; subst.
    destruct fs as [|f fs'].
    + left. constructor.
    + destruct f as [u]. right. eexists. apply red_let_var.
  - destruct (inv_read Ht) as [x [S [T' [U [Ex [Hx [Hv Hs]]]]]]].
    destruct a as [n|wObj]; simpl in Ex; inversion Ex; subst.
    assert (Hbe: binds wObj (sig e wObj) e).
    { eapply var_in_e; eauto. apply Hft. simpl. rewrite in_singleton. auto. }
    destruct (CF_fld HSh (gvar_inv HSh Hx)) as [S0 [T0 [Hp [Hs1 Hs2]]]].
    destruct (Prec_rcd_obj HSh Hp ltac:(discriminate)) as [Tobj [Hbo Hsr]].
    destruct (heap_obj Hht Hbo) as [ds [Hbs [HF HM]]].
    destruct (HF _ _ _ Hsr) as [_ [v [Hg _]]].
    destruct (var_fresh (fv_config (config_mk (trm_read (avar_f wObj) m) fs Sg e Lv))) as [wVal Hfr].
    right. eexists. eapply red_read; [ simpl; split; [exact Hfr | auto] | exact Hbe | exact Hbs | unfold defs_has; simpl; exact Hg ].
  - destruct (inv_apply Ht) as [x [z [S [U [Ex [Ez [Hx [Hz Hs]]]]]]]].
    destruct a as [n|wFun]; simpl in Ex; inversion Ex; subst.
    destruct b as [n|wArg]; simpl in Ez; inversion Ez; subst.
    assert (Hbe: binds wFun (sig e wFun) e).
    { eapply var_in_e; eauto. apply Hft. simpl. rewrite in_union, in_singleton. auto. }
    destruct (CF_fun HSh (gvar_inv HSh Hx)) as [S0 [T0 [Hp Hms]]].
    destruct (Prec_cases HSh Hp) as [[T1 [Hr [Hi [Hb [E|[E|[E|E]]]]]]]|[S1 [U1 [Hb [Hf E]]]]];
      try discriminate.
    + destruct (objM_cases typing_mode) as [E'|E']; rewrite E' in E; discriminate.
    + apply recd_subrec in E; [inversion E | apply Hr].
    + inversion E; subst S1 U1.
      destruct (Hht _ _ Hb) as [_ Hfn]. destruct (Hfn _ _ eq_refl) as [tb [Hbs _]].
      right. eexists. eapply red_apply; eauto.
  - right. eexists. apply red_let_push.
  - destruct (var_freshes (fv_config (config_mk (trm_lit l t2) fs Sg e Lv)) 2) as [xs Hfr].
    destruct xs as [|y [|w [|? ?]]]; simpl in Hfr; try solve [destruct Hfr as [? [? ?]]; tauto | tauto].
    assert (Hyw: y <> w) by (destruct Hfr as [_ [Hw _]]; intro; subst; apply Hw; rewrite in_union; right; rewrite in_singleton; auto).
    destruct l as [Tf tf|To dso].
    + right. eexists. apply red_let_fun; [simpl; exact Hfr | exact Hyw].
    + right. eexists. apply red_let_obj; [simpl; exact Hfr | intro; apply Hyw; auto].
  - destruct (inv_write Ht) as [x [y [S [T' [Ex [Ey [Hx [Hy Hs]]]]]]]].
    destruct a as [n|wObj]; simpl in Ex; inversion Ex; subst.
    destruct b as [n|wArg]; simpl in Ey; inversion Ey; subst.
    assert (Hbe: binds wObj (sig e wObj) e).
    { eapply var_in_e; eauto. apply Hft. simpl. rewrite in_union, in_singleton. auto. }
    assert (Hba: binds wArg (sig e wArg) e).
    { eapply var_in_e; eauto. apply Hft. simpl. rewrite in_union, !in_singleton. auto. }
    destruct (CF_fld HSh (gvar_inv HSh Hx)) as [S0 [T0 [Hp [Hs1 Hs2]]]].
    destruct (Prec_rcd_obj HSh Hp ltac:(discriminate)) as [Tobj [Hbo Hsr]].
    destruct (heap_obj Hht Hbo) as [ds [Hbs [HF HM]]].
    destruct (HF _ _ _ Hsr) as [_ [v [Hg _]]].
    destruct (@defs_update_exists ds m (avar_f v) (sig e wArg) Hg) as [ds' Hdu].
    destruct (heap_update_exists Hok Hbs Hdu) as [Sg' Hu].
    right. eexists. eapply red_write; eauto.
  - destruct (inv_call Ht) as [x [y [TC [TZ [TR [Ex [Ey [Hx [Hy [Hxc Hs]]]]]]]]]].
    destruct a as [n|wObj]; simpl in Ex; inversion Ex; subst.
    destruct b as [n|wArg]; simpl in Ey; inversion Ey; subst.
    assert (Hbe: binds wObj (sig e wObj) e).
    { eapply var_in_e; eauto. apply Hft. simpl. rewrite in_union, in_singleton. auto. }
    destruct (CF_met HSh (gvar_inv HSh Hx)) as [TC0 [TZ0 [TR0 [Hp Hms]]]].
    destruct (Prec_rcd_obj HSh Hp ltac:(discriminate)) as [Tobj [Hbo Hsr]].
    destruct (heap_obj Hht Hbo) as [ds [Hbs [HF HM]]].
    destruct (HM _ _ _ _ Hsr) as [tb [Hg _]].
    right. eexists. eapply red_call; [exact Hbs | unfold defs_has; simpl; exact Hg | exact Hbe].
Qed.

End Progress.

Section MainAux.
Context (typing_mode: Mode).

Lemma WT_initial: forall t T, ctx_empty⁏empty ⊢ t ∶ T ->
  WT typing_mode (config_mk t stack_nil empty empty \{}).
Proof.
  introv Ht. exists (@empty typ) T. splits.
  - apply ok_empty.
  - apply ok_empty.
  - intros. rewrite !dom_empty. tauto.
  - intros. false. eapply binds_empty_inv; eauto.
  - intros. rewrite dom_empty in H. rewrite in_empty in H. false.
  - intros x0 Hx0 Hin. rewrite dom_empty in Hin. rewrite in_empty in Hin. auto.
  - intros x0 Hx0 Hin. rewrite dom_empty in Hin. rewrite in_empty in Hin. auto.
  - splits.
    + split; intros; false; eapply binds_empty_inv; eauto.
    + intros y P Hb. false. eapply binds_empty_inv; eauto.
    + rewrite ctx_of_empty. replace (rn_trm (sig empty) t) with t; [exact Ht|].
      rewrite <- (rn_id_trm t) at 1. apply rn_ext_trm. intros. rewrite sig_empty. auto.
    + constructor.
    + intros y P Hb. false. eapply binds_empty_inv; eauto.
Qed.

Lemma runs_forever: forall C,
  WT typing_mode C ->
  ~ (exists (n : nat) (Ca : config), answer Ca /\ (C ⊣n↦* Ca)) ->
  forall n, exists Cn, (C ⊣n↦* Cn) /\ WT typing_mode Cn.
Proof.
  introv HW Hna. intros n. induction n.
  - exists C. split; auto. constructor.
  - destruct IHn as [Cn [Hr Hw]]. destruct (@progress typing_mode Cn Hw) as [Ha|[C' Hs]].
    + false. apply Hna. exists n Cn. auto.
    + exists C'. split.
      * eapply red_trans; eauto.
      * eapply preservation; eauto.
Qed.

End MainAux.

Section WithTypingMode.

Context (typing_mode: Mode).

Theorem soundness_initial (t : trm) (T : typ):

    closed t ->
    closed T ->
    ctx_empty⁏empty ⊢ t ∶ T ->
    exists C, (config_initial t C) /\ (

      (exists (n : nat) (Ca : config),
          answer Ca /\ (C ⊣n↦* Ca)) \/

      (forall (n : nat), exists (Cn : config),
            C ⊣n↦* Cn)
    ).
Proof.
  intros _ _ Ht. exists (config_mk t stack_nil empty empty \{}). split.
  - constructor.
  - destruct (classic (exists (n : nat) (Ca : config), answer Ca /\
       (config_mk t stack_nil empty empty \{} ⊣n↦* Ca))) as [Hc|Hc].
    + left. auto.
    + right. intros n. destruct (@runs_forever typing_mode _ (@WT_initial typing_mode _ _ Ht) Hc n) as [Cn [Hr _]]. eauto.
Qed.

End WithTypingMode.
