Set Implicit Arguments.

Require Import LibExtra.

Require Import AbstractSyntax Typing GeneralTyping RecordTypes InertTypes DefRecordInertTyping OperationalSemantics Effects Initialization InitTyping ConfigTyping.
Require Import HeapCorrespondence HeapUpdate InitLookup HeapEffects HeapDefsPointsTo WellPointed FreeItems CommittedSubHeap FreeSubHeapSingle FreeSubHeapStack EffectCorrespondence StackTyping InertInitContexts.

(* ===== M1 ===== *)

(** * Substitution of a variable for a variable *)

Definition sv (x y z : var) : var := If z = x then y else z.

Definition sb_avar (x y : var) (a : avar) : avar :=
  match a with
  | avar_b i => avar_b i
  | avar_f z => avar_f (sv x y z)
  end.

Fixpoint sb_typ (x y : var) (T : typ) {struct T} : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (sb_dec x y D)
  | typ_and T1 T2 => typ_and (sb_typ x y T1) (sb_typ x y T2)
  | typ_sel a L => typ_sel (sb_avar x y a) L
  | typ_bnd T => typ_bnd (sb_typ x y T)
  | typ_all T1 T2 => typ_all (sb_typ x y T1) (sb_typ x y T2)
  | typ_con Ts is' T => typ_con (sb_typs x y Ts) is' (sb_typ x y T)
  end
with sb_typs (x y : var) (Ts : typs) {struct Ts} : typs :=
  match Ts with
  | typs_nil => typs_nil
  | typs_cons T Ts => typs_cons (sb_typ x y T) (sb_typs x y Ts)
  end
with sb_dec (x y : var) (D : dec) {struct D} : dec :=
  match D with
  | dec_typ L T U => dec_typ L (sb_typ x y T) (sb_typ x y U)
  | dec_trm m T U => dec_trm m (sb_typ x y T) (sb_typ x y U)
  end.

Definition sb_def (x y : var) (d : def) : def :=
  match d with
  | def_typ L T => def_typ L (sb_typ x y T)
  | def_trm m => def_trm m
  end.

Definition sb_defs (x y : var) (ds : defs) : defs := List.map (sb_def x y) ds.
Definition sb_avars (x y : var) (avs : avars) : avars := List.map (sb_avar x y) avs.

Fixpoint sb_trm (x y : var) (t : trm) {struct t} : trm :=
  match t with
  | trm_var a => trm_var (sb_avar x y a)
  | trm_sel a m => trm_sel (sb_avar x y a) m
  | trm_app a b => trm_app (sb_avar x y a) (sb_avar x y b)
  | trm_let T t1 t2 => trm_let (sb_typ x y T) (sb_trm x y t1) (sb_trm x y t2)
  | trm_lit T l t => trm_lit (sb_typ x y T) (sb_lit x y l) (sb_trm x y t)
  | trm_asn a m b => trm_asn (sb_avar x y a) m (sb_avar x y b)
  | trm_new a avs => trm_new (sb_avar x y a) (sb_avars x y avs)
  end
with sb_lit (x y : var) (l : lit) {struct l} : lit :=
  match l with
  | lit_fun T t => lit_fun (sb_typ x y T) (sb_trm x y t)
  | lit_con Ts is' T ds t =>
    lit_con (sb_typs x y Ts) is' (sb_typ x y T) (sb_defs x y ds) (sb_trm x y t)
  end.

Definition sb_ctx (x y : var) (G : ctx) : ctx := map (sb_typ x y) G.

(** Free variables *)

Definition fv_avar (a : avar) : vars := fv a.

Fixpoint fvt_trm (t : trm) : vars :=
  match t with
  | trm_var a => fv a
  | trm_sel a m => fv a
  | trm_app a b => fv a \u fv b
  | trm_let T t1 t2 => fv T \u fvt_trm t1 \u fvt_trm t2
  | trm_lit T l t => fv T \u fvt_lit l \u fvt_trm t
  | trm_asn a m b => fv a \u fv b
  | trm_new a avs => fv a \u fv avs
  end
with fvt_lit (l : lit) : vars :=
  match l with
  | lit_fun T t => fv T \u fvt_trm t
  | lit_con Ts is' T ds t => fv_typs Ts \u fv T \u fv ds \u fvt_trm t
  end.

Lemma sv_eq : forall x y, sv x y x = y.
Proof. intros. unfold sv. case_if; auto. Qed.

Lemma sv_neq : forall x y z, z <> x -> sv x y z = z.
Proof. intros. unfold sv. case_if; auto. Qed.

Lemma sv_fresh : forall x y z, z \notin \{x} -> sv x y z = z.
Proof. intros. apply sv_neq. intro; subst. apply H. rewrite in_singleton. auto. Qed.

(** Opening with a variable that gets substituted *)

Scheme typ_mut := Induction for typ Sort Prop
  with typs_mut := Induction for typs Sort Prop
  with dec_mut := Induction for dec Sort Prop.
Combined Scheme typ_mutind from typ_mut, typs_mut, dec_mut.

Scheme trm_mut := Induction for trm Sort Prop
  with lit_mut := Induction for lit Sort Prop.
Combined Scheme trm_mutind from trm_mut, lit_mut.

Lemma sb_length_typs : forall Ts x y, length_s (sb_typs x y Ts) = length_s Ts.
Proof.
  induction Ts; intros; simpl; auto.
  unfold length_s in *; simpl in *. rewrite IHTs. auto.
Qed.

Lemma sb_open_typ_aux :
  (forall T k u x y, sb_typ x y (open_rec k u T) = open_rec k (sv x y u) (sb_typ x y T)) /\
  (forall Ts k u x y, sb_typs x y (open_rec k u Ts) = open_rec k (sv x y u) (sb_typs x y Ts)) /\
  (forall D k u x y, sb_dec x y (open_rec_dec k u D) = open_rec_dec k (sv x y u) (sb_dec x y D)).
Proof.
  apply typ_mutind; intros; simpl in *; auto;
    try (rewrite ?H, ?H0; simpl; auto; fail).
  - destruct a; simpl; auto. case_if; simpl; auto.
  - rewrite H, H0, sb_length_typs. auto.
Qed.

Lemma sb_avar_open : forall a k u x y, sb_avar x y (open_rec k u a) = open_rec k (sv x y u) (sb_avar x y a).
Proof. destruct a; simpl; intros; auto. case_if; simpl; auto. Qed.

Lemma sb_open_typ : forall T k u x y, sb_typ x y (open_rec k u T) = open_rec k (sv x y u) (sb_typ x y T).
Proof. apply sb_open_typ_aux. Qed.

Lemma sb_open_typs : forall T k u x y, sb_typs x y (open_rec k u T) = open_rec k (sv x y u) (sb_typs x y T).
Proof. apply sb_open_typ_aux. Qed.

Lemma sb_open_def : forall d k u x y, sb_def x y (open_rec k u d) = open_rec k (sv x y u) (sb_def x y d).
Proof. destruct d; simpl; intros; auto. rewrite sb_open_typ. auto. Qed.

Lemma sb_open_defs : forall ds k u x y, sb_defs x y (open_rec k u ds) = open_rec k (sv x y u) (sb_defs x y ds).
Proof.
  induction ds; intros; simpl; auto. unfold sb_defs in *; simpl.
  rewrite sb_open_def. f_equal. apply IHds.
Qed.

Lemma sb_open_avars : forall ds k u x y, sb_avars x y (open_rec k u ds) = open_rec k (sv x y u) (sb_avars x y ds).
Proof.
  induction ds; intros; simpl; auto. unfold sb_avars in *; simpl.
  rewrite sb_avar_open. f_equal. apply IHds.
Qed.

Lemma sb_open_trm_aux :
  (forall t k u x y, sb_trm x y (open_rec k u t) = open_rec k (sv x y u) (sb_trm x y t)) /\
  (forall l k u x y, sb_lit x y (open_rec_lit k u l) = open_rec_lit k (sv x y u) (sb_lit x y l)).
Proof.
  apply trm_mutind; intros; simpl in *; auto;
   rewrite ?sb_avar_open, ?sb_open_typ, ?sb_open_typs, ?sb_open_avars, ?sb_open_defs, ?H, ?H0, ?H1, ?sb_length_typs; auto.
Qed.

Lemma sb_open_trm : forall t k u x y, sb_trm x y (open_rec k u t) = open_rec k (sv x y u) (sb_trm x y t).
Proof. apply sb_open_trm_aux. Qed.

Lemma sb_open_lit : forall t k u x y, sb_lit x y (open_rec_lit k u t) = open_rec_lit k (sv x y u) (sb_lit x y t).
Proof. apply sb_open_trm_aux. Qed.

(** Opening with lists of variables *)

Lemma sb_open_vars_gen : forall {A} `{Openable A} (sb : A -> A) x y,
    (forall k u X, sb (open_rec k u X) = open_rec k (sv x y u) (sb X)) ->
    forall ys k X, sb (open_rec_vars k ys X) = open_rec_vars k (List.map (sv x y) ys) (sb X).
Proof.
  intros A OA sb x y H ys. induction ys; intros; simpl; auto.
  rewrite IHys, H. auto.
Qed.

Lemma sb_open_vars_typ : forall ys k T x y, sb_typ x y (open_rec_vars k ys T) = open_rec_vars k (List.map (sv x y) ys) (sb_typ x y T).
Proof. intros. apply sb_open_vars_gen. intros; apply sb_open_typ. Qed.
Lemma sb_open_vars_defs : forall ys k T x y, sb_defs x y (open_rec_vars k ys T) = open_rec_vars k (List.map (sv x y) ys) (sb_defs x y T).
Proof. intros. apply sb_open_vars_gen. intros; apply sb_open_defs. Qed.
Lemma sb_open_vars_trm : forall ys k T x y, sb_trm x y (open_rec_vars k ys T) = open_rec_vars k (List.map (sv x y) ys) (sb_trm x y T).
Proof. intros. apply sb_open_vars_gen. intros; apply sb_open_trm. Qed.

(** Substituting a variable that does not occur *)

Ltac notin_split :=
  repeat match goal with H : _ \notin (_ \u _) |- _ => apply notin_union in H; destruct H end.

Lemma sb_avar_fresh : forall a x y, x \notin fv a -> sb_avar x y a = a.
Proof. destruct a; simpl; intros; auto. rewrite sv_fresh; auto. Qed.

Lemma sb_fresh_typ_aux :
  (forall T x y, x \notin fv_typ T -> sb_typ x y T = T) /\
  (forall Ts x y, x \notin fv_typs Ts -> sb_typs x y Ts = Ts) /\
  (forall D x y, x \notin fv_dec D -> sb_dec x y D = D).
Proof.
  apply typ_mutind; intros; simpl in *; notin_split; try (f_equal; auto; fail).
  rewrite sb_avar_fresh; auto.
Qed.

Lemma sb_fresh_typ : forall T x y, x \notin fv T -> sb_typ x y T = T.
Proof. apply sb_fresh_typ_aux. Qed.
Lemma sb_fresh_typs : forall T x y, x \notin fv_typs T -> sb_typs x y T = T.
Proof. apply sb_fresh_typ_aux. Qed.

Lemma sb_fresh_defs : forall ds x y, x \notin fv ds -> sb_defs x y ds = ds.
Proof.
  induction ds; intros; simpl in *; auto. unfold sb_defs in *; simpl in *. notin_split.
  f_equal; auto. destruct a; simpl in *; auto. rewrite sb_fresh_typ; auto.
Qed.

Lemma sb_fresh_avars : forall ds x y, x \notin fv ds -> sb_avars x y ds = ds.
Proof.
  induction ds; intros; simpl in *; auto. unfold sb_avars in *; simpl in *. notin_split.
  f_equal; auto. apply sb_avar_fresh; auto.
Qed.

Lemma sb_fresh_trm_aux :
  (forall t x y, x \notin fvt_trm t -> sb_trm x y t = t) /\
  (forall l x y, x \notin fvt_lit l -> sb_lit x y l = l).
Proof.
  apply trm_mutind; intros; simpl in *; notin_split;
    rewrite ?sb_avar_fresh, ?sb_fresh_typ, ?sb_fresh_typs, ?sb_fresh_avars, ?sb_fresh_defs, ?H, ?H0, ?H1; auto.
Qed.

Lemma sb_fresh_trm : forall t x y, x \notin fvt_trm t -> sb_trm x y t = t.
Proof. apply sb_fresh_trm_aux. Qed.
Lemma sb_fresh_lit : forall t x y, x \notin fvt_lit t -> sb_lit x y t = t.
Proof. apply sb_fresh_trm_aux. Qed.

(** Introduction of a substitution *)
Lemma sb_intro_typ : forall T k x y, x \notin fv T -> open_rec k y T = sb_typ x y (open_rec k x T).
Proof. intros. rewrite sb_open_typ, sv_eq, sb_fresh_typ; auto. Qed.
Lemma sb_intro_trm : forall T k x y, x \notin fvt_trm T -> open_rec k y T = sb_trm x y (open_rec k x T).
Proof. intros. rewrite sb_open_trm, sv_eq, sb_fresh_trm; auto. Qed.
Lemma sb_intro_defs : forall T k x y, x \notin fv T -> open_rec k y T = sb_defs x y (open_rec k x T).
Proof. intros. rewrite sb_open_defs, sv_eq, sb_fresh_defs; auto. Qed.

Lemma sb_ctx_empty : forall x y, sb_ctx x y empty = empty.
Proof. intros. unfold sb_ctx. rewrite map_empty. auto. Qed.
Lemma sb_ctx_push : forall x y G z T, sb_ctx x y (G & z ~ T) = sb_ctx x y G & z ~ sb_typ x y T.
Proof. intros. unfold sb_ctx. rewrite map_concat, map_single. auto. Qed.
Lemma sb_ctx_concat : forall x y G H, sb_ctx x y (G & H) = sb_ctx x y G & sb_ctx x y H.
Proof. intros. unfold sb_ctx. rewrite map_concat. auto. Qed.
Lemma dom_sb_ctx : forall x y G, dom (sb_ctx x y G) = dom G.
Proof. intros. unfold sb_ctx. rewrite dom_map. auto. Qed.

(* ===== T2 ===== *)
From Stdlib Require Import Lia.
Scheme t2_ty_trm_mut := Induction for ty_trm Sort Prop
  with t2_ty_lit_mut := Induction for ty_lit Sort Prop
  with t2_subtyp_mut := Induction for subtyp Sort Prop
  with t2_ty_avars_mut := Induction for ty_avars Sort Prop.
Combined Scheme t2_ty_mutind from t2_ty_trm_mut, t2_ty_lit_mut, t2_subtyp_mut, t2_ty_avars_mut.

(** ===== Preliminaries on contexts ===== *)

Lemma t2_app_eq : forall (A : Type) (l1 l2 : list A), LibList.app l1 l2 = List.app l1 l2.
Proof. induction l1; intros; simpl; auto using LibList.app_nil_l. rewrite LibList.app_cons_l, IHl1. auto. Qed.

Lemma t2_length_eq : forall (A : Type) (l : list A), LibList.length l = List.length l.
Proof. induction l; simpl; auto using LibList.length_nil. rewrite LibList.length_cons, IHl. auto. Qed.

Lemma t2_singles_cons : forall (Tl : list typ) ys y T,
    length ys = length Tl -> (y :: ys) ~** (T :: Tl) = y ~ T & ys ~** Tl.
Proof.
  intros. simpl List.rev.
  assert (E: forall A (l1 l2 : list A), (l1 ++ l2)%list = LibList.app l1 l2) by (intros; rewrite t2_app_eq; auto).
  rewrite !E. rewrite <- concat_singles.
  - rewrite singles_one. auto.
  - rewrite !t2_length_eq. rewrite !List.length_rev. auto.
  - rewrite !t2_length_eq. simpl; auto.
Qed.

(** ===== Typing of definitions does not depend on the context ===== *)

Lemma t2_def_ctx : forall G G' (d : def) D, G ⊢ d ∶d D -> G' ⊢ d ∶d D.
Proof. intros. inversion H; subst; [apply ty_def_typ | apply (ty_def_trm G' a t)]. Qed.

Lemma t2_defs_ctx : forall G G' (ds : defs) T, G ⊢ ds ∶ T -> G' ⊢ ds ∶ T.
Proof.
  intros. induction H.
  - apply ty_defs_one. eapply t2_def_ctx; eauto.
  - apply ty_defs_cons; auto. eapply t2_def_ctx; eauto.
Qed.

Lemma t2_dom_ys : forall (Tl : list typ) ys,
    length ys = length Tl -> dom (ys ~** Tl) = from_list ys.
Proof.
  induction Tl; intros; destruct ys; simpl in H; try discriminate.
  - simpl. rewrite singles_nil. rewrite dom_empty, from_list_nil. auto.
  - inversion H. rewrite t2_singles_cons by auto. rewrite dom_concat, dom_single, IHTl by auto.
    rewrite from_list_cons. rewrite union_comm. auto.
Qed.

Lemma t2_ok_ys : forall (Tl : list typ) ys G,
    ok G -> length ys = length Tl -> fresh (dom G) (length ys) ys -> ok (G & ys ~** Tl).
Proof.
  induction Tl; intros; destruct ys; simpl in H0; try discriminate.
  - simpl. rewrite singles_nil. rewrite concat_empty_r. auto.
  - inversion H0. rewrite t2_singles_cons by auto. rewrite concat_assoc.
    simpl in H1. destruct H1.
    apply IHTl; [apply ok_push; auto | auto | rewrite dom_concat, dom_single; auto].
Qed.

Lemma t2_ok_ext : forall (Tl : list typ) ys x G A,
    ok G -> length ys = length Tl -> fresh (dom G) (S (length ys)) (x :: ys) ->
    ok (G & ys ~** Tl & x ~ A).
Proof.
  intros. simpl in H1. destruct H1.
  apply ok_push.
  - apply t2_ok_ys; auto; try (eapply fresh_union_r1; eauto).
  - rewrite dom_concat, t2_dom_ys by auto.
    apply notin_union. split; auto.
    apply fresh_single_notin with (n := length ys).
    eapply fresh_union_r2; eauto.
Qed.

(** ===== Weakening ===== *)

Lemma t2_weaken_mut :
  (forall G t T, G ⊢ t ∶ T -> forall G1 G3, G = G1 & G3 -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ t ∶ T) /\
  (forall G (l : lit) T, G ⊢ l ∶ T -> forall G1 G3, G = G1 & G3 -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ l ∶ T) /\
  (forall G T U, G ⊢ T <: U -> forall G1 G3, G = G1 & G3 -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ T <: U) /\
  (forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall G1 G3, G = G1 & G3 -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ avs :: Ts).
Proof.
  apply t2_ty_mutind.
  - intros G x T Hb G1 G3 -> G2 Hok. apply ty_var. eapply binds_weaken; eauto.
  - intros G x z S T H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. eapply ty_all_elim; eauto.
  - intros G x avs xs Ts is' T H1 IH1 H2 IH2 Hv G1 G3 EQ G2 Hok. eapply ty_new; eauto.
  - intros G x a S T H1 IH1 G1 G3 EQ G2 Hok. eapply ty_rcd_elim; eauto.
  - intros G x y a S T H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. eapply ty_fld_asn; eauto.
  - intros L G t u T U H1 IH1 H2 IH2 G1 G3 EQ G2 Hok.
    apply ty_let with (L := L \u dom (G1 & G2 & G3)); eauto.
    intros x Hx. notin_split.
    assert (ok (G1 & G2 & G3 & x ~ T)) by (apply ok_push; auto).
    specialize (IH2 x ltac:(auto) G1 (G3 & x ~ T) ltac:(subst; rewrite concat_assoc; auto) G2).
    rewrite !concat_assoc in IH2. apply IH2; auto.
  - intros L G l u T U H1 IH1 H2 IH2 G1 G3 EQ G2 Hok.
    apply ty_llit with (L := L \u dom (G1 & G2 & G3)) (T := T); eauto.
    intros x Hx. notin_split.
    assert (ok (G1 & G2 & G3 & x ~ T)) by (apply ok_push; auto).
    specialize (IH2 x ltac:(auto) G1 (G3 & x ~ T) ltac:(subst; rewrite concat_assoc; auto) G2).
    rewrite !concat_assoc in IH2. apply IH2; auto.
  - intros G x T H1 IH1 G1 G3 EQ G2 Hok. apply ty_rec_intro. eauto.
  - intros G x T H1 IH1 G1 G3 EQ G2 Hok. apply ty_rec_elim. eauto.
  - intros G x T U H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. apply ty_and_intro; eauto.
  - intros G t T U H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. eapply ty_sub; eauto.
  - intros L G T t U H1 IH1 G1 G3 EQ G2 Hok.
    apply ty_all_intro with (L := L \u dom (G1 & G2 & G3)).
    intros x Hx. notin_split.
    assert (ok (G1 & G2 & G3 & x ~ T)) by (apply ok_push; auto).
    specialize (IH1 x ltac:(auto) G1 (G3 & x ~ T) ltac:(subst; rewrite concat_assoc; auto) G2).
    rewrite !concat_assoc in IH1. apply IH1; auto.
  - intros L G Ts is' T ds t T' Hds Ht IH G1 G3 EQ G2 Hok.
    apply ty_con_intro with (L := L \u dom (G1 & G2 & G3)) (T' := T').
    + intros x ys Hl Hf. eapply t2_defs_ctx. eapply Hds; eauto; try (eapply fresh_union_r1; eauto).
    + intros x ys Hl Hf.
      assert (Hok' : ok (G1 & G2 & G3 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)).
      { apply t2_ok_ext; auto; try (eapply fresh_union_r2; eauto). }
      specialize (IH x ys Hl ltac:(eapply fresh_union_r1; eauto) G1
        (G3 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T) ltac:(subst; rewrite !concat_assoc; auto) G2).
      rewrite !concat_assoc in IH. apply IH; auto.
  - intros. apply subtyp_top.
  - intros. apply subtyp_bot.
  - intros. apply subtyp_refl.
  - intros G S T U H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. eapply subtyp_trans; eauto.
  - intros. apply subtyp_and11.
  - intros. apply subtyp_and12.
  - intros G S T U H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. apply subtyp_and2; eauto.
  - intros G a T1 T2 U1 U2 H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. apply subtyp_fld; eauto.
  - intros G A S1 T1 S2 T2 H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. apply subtyp_typ; eauto.
  - intros G x A S T H1 IH1 G1 G3 EQ G2 Hok. eapply subtyp_sel2; eauto.
  - intros G x A S T H1 IH1 G1 G3 EQ G2 Hok. eapply subtyp_sel1; eauto.
  - intros L G S1 T1 S2 T2 H1 IH1 H2 IH2 G1 G3 EQ G2 Hok.
    apply subtyp_all with (L := L \u dom (G1 & G2 & G3)); eauto.
    intros x Hx. notin_split.
    assert (ok (G1 & G2 & G3 & x ~ S2)) by (apply ok_push; auto).
    specialize (IH2 x ltac:(auto) G1 (G3 & x ~ S2) ltac:(subst; rewrite concat_assoc; auto) G2).
    rewrite !concat_assoc in IH2. apply IH2; auto.
  - intros. apply typ_avars_nil.
  - intros G x T avs Ts H1 IH1 H2 IH2 G1 G3 EQ G2 Hok. apply typ_avars_cons; eauto.
Qed.

Lemma weaken_trm : forall G1 G3 t T, G1 & G3 ⊢ t ∶ T -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ t ∶ T.
Proof. intros. eapply (proj1 t2_weaken_mut); eauto. Qed.
Lemma weaken_lit : forall G1 G3 (l : lit) T, G1 & G3 ⊢ l ∶ T -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ l ∶ T.
Proof. intros. eapply (proj1 (proj2 t2_weaken_mut)); eauto. Qed.
Lemma weaken_sub : forall G1 G3 T U, G1 & G3 ⊢ T <: U -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ T <: U.
Proof. intros. eapply (proj1 (proj2 (proj2 t2_weaken_mut))); eauto. Qed.
Lemma weaken_avars : forall G1 G3 (avs : avars) Ts, G1 & G3 ⊢ avs :: Ts -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ avs :: Ts.
Proof. intros. eapply (proj2 (proj2 (proj2 t2_weaken_mut))); eauto. Qed.
Lemma weaken_defs : forall G1 G3 (ds : defs) T, G1 & G3 ⊢ ds ∶ T -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ ds ∶ T.
Proof. intros. eapply t2_defs_ctx; eauto. Qed.
Lemma weaken_hdefs : forall G1 G3 (hds : heap_defs) T, G1 & G3 ⊢ hds ∶ T -> forall G2, ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ hds ∶ T.
Proof.
  intros G1 G3 hds T H. remember (G1 & G3) as G eqn:EQ. induction H; intros G2 Hok; subst.
  - apply ty_defs_one. inversion H; subst.
    + apply ty_heap_def_typ.
    + apply ty_heap_def_trm_none.
    + apply ty_heap_def_trm_some. eapply weaken_trm; eauto.
  - apply ty_defs_cons; auto.
    inversion H0; subst.
    + apply ty_heap_def_typ.
    + apply ty_heap_def_trm_none.
    + apply ty_heap_def_trm_some. eapply weaken_trm; eauto.
Qed.

(** ===== Helper lemmas for substitution ===== *)

Definition t2_nofv (y : var) (G : ctx) : Prop := forall x T, binds x T G -> y \notin fv T.

Lemma t2_ok_sb : forall G1 y S G2 z, ok (G1 & y ~ S & G2) -> ok (G1 & sb_ctx y z G2).
Proof. intros. unfold sb_ctx. apply ok_concat_map. eapply ok_remove; eauto. Qed.

Lemma t2_sv_map : forall xs n y z L, y \in L -> fresh L n xs -> List.map (sv y z) xs = xs.
Proof.
  induction xs; intros; simpl; auto.
  simpl in H0. destruct n; try contradiction. destruct H0.
  rewrite sv_fresh.
  - f_equal. eapply IHxs; [|eauto]. rewrite in_union. auto.
  - intro Hin. rewrite in_singleton in Hin. subst. auto.
Qed.

Lemma t2_vars_of_avars_sb : forall xs avs y z, vars_of_avars xs avs ->
    vars_of_avars (List.map (sv y z) xs) (sb_avars y z avs).
Proof.
  intros. induction H; unfold sb_avars in *; simpl in *; constructor; auto.
Qed.

Lemma t2_sb_to_list : forall Ts y z, to_list (sb_typs y z Ts) = List.map (sb_typ y z) (to_list Ts).
Proof. induction Ts; intros; simpl; auto. f_equal. auto. Qed.

Lemma t2_sb_ctx_ys : forall (Tl : list typ) ys y z, length ys = length Tl ->
    sb_ctx y z (ys ~** Tl) = ys ~** List.map (sb_typ y z) Tl.
Proof.
  induction Tl; intros; destruct ys; simpl in H; try discriminate.
  - simpl. rewrite singles_nil. apply sb_ctx_empty.
  - inversion H. rewrite t2_singles_cons by auto. simpl List.map. rewrite t2_singles_cons by (rewrite List.length_map; auto).
    rewrite sb_ctx_concat. rewrite IHTl by auto. unfold sb_ctx. rewrite map_single. auto.
Qed.

Lemma t2_labels_map : forall (f : def -> def) l ds,
    (forall d, label_of (f d) = label_of d) ->
    labels_hasnt ds l -> labels_hasnt (List.map f ds) l.
Proof.
  unfold labels_hasnt. induction ds; intros; simpl in *; auto.
  rewrite H. case_if; auto; try discriminate.
Qed.

Lemma t2_sb_defs_typ : forall G G' (ds : defs) T y z, G ⊢ ds ∶ T -> G' ⊢ sb_defs y z ds ∶ sb_typ y z T.
Proof.
  intros. induction H.
  - apply ty_defs_one. inversion H; subst; simpl.
    + apply ty_def_typ.
    + apply (ty_def_trm G' a (trm_var (avar_b 0))).
  - unfold sb_defs. simpl. apply ty_defs_cons; auto.
    + inversion H0; subst; simpl.
      * apply ty_def_typ.
      * apply (ty_def_trm G' a (trm_var (avar_b 0))).
    + assert (Hl : label_of (sb_def y z d) = label_of d) by (destruct d; auto).
      rewrite Hl. apply (t2_labels_map (sb_def y z)); auto. intros d0; destruct d0; auto.
Qed.

(** ===== Substitution (general form) ===== *)

Lemma t2_subst_mut :
  (forall G (t : trm) T, G ⊢ t ∶ T -> forall G1 y S G2, G = G1 & y ~ S & G2 -> ok G ->
      t2_nofv y G1 -> forall z, G1 ⊢ trm_var (avar_f z) ∶ sb_typ y z S ->
      G1 & sb_ctx y z G2 ⊢ sb_trm y z t ∶ sb_typ y z T) /\
  (forall G (l : lit) T, G ⊢ l ∶ T -> forall G1 y S G2, G = G1 & y ~ S & G2 -> ok G ->
      t2_nofv y G1 -> forall z, G1 ⊢ trm_var (avar_f z) ∶ sb_typ y z S ->
      G1 & sb_ctx y z G2 ⊢ sb_lit y z l ∶ sb_typ y z T) /\
  (forall G T U, G ⊢ T <: U -> forall G1 y S G2, G = G1 & y ~ S & G2 -> ok G ->
      t2_nofv y G1 -> forall z, G1 ⊢ trm_var (avar_f z) ∶ sb_typ y z S ->
      G1 & sb_ctx y z G2 ⊢ sb_typ y z T <: sb_typ y z U) /\
  (forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall G1 y S G2, G = G1 & y ~ S & G2 -> ok G ->
      t2_nofv y G1 -> forall z, G1 ⊢ trm_var (avar_f z) ∶ sb_typ y z S ->
      G1 & sb_ctx y z G2 ⊢ sb_avars y z avs :: sb_typs y z Ts).
Proof.
  apply t2_ty_mutind.
  - intros G x T Hb G1 y S G2 EQ Hok Hnf z Hz. subst G.
    destruct (binds_middle_inv Hb) as [Hb2 | [[Hn [Hx HT]] | [Hn [Hx Hb1]]]].
    + assert (Hyn : y # G2) by (eapply ok_middle_inv_r; eauto).
      assert (Hxy : x <> y) by (intro Heq; subst; eapply binds_fresh_inv; eauto).
      simpl. rewrite sv_neq by auto. apply ty_var. apply binds_concat_right.
      unfold sb_ctx. apply binds_map. auto.
    + subst x. subst T. simpl. rewrite sv_eq.
      replace (G1 & sb_ctx y z G2) with (G1 & sb_ctx y z G2 & empty) by (rewrite concat_empty_r; auto).
      apply (weaken_trm (G1 := G1) (G3 := empty)).
      * rewrite concat_empty_r. auto.
      * rewrite concat_empty_r. eapply t2_ok_sb; eauto.
    + simpl. rewrite sv_neq by auto.
      rewrite sb_fresh_typ by (eapply Hnf; eauto).
      apply ty_var. apply binds_concat_left_ok; auto. eapply t2_ok_sb; eauto.
  - intros G x z' S T H1 IH1 H2 IH2 G1 y S0 G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S0 G2 EQ Hok Hnf z Hz). specialize (IH2 G1 y S0 G2 EQ Hok Hnf z Hz).
    simpl in *. rewrite sb_open_typ. eapply ty_all_elim; eauto.
  - intros G x avs xs Ts is' T H1 IH1 H2 IH2 Hv G1 y S G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S G2 EQ Hok Hnf z Hz). specialize (IH2 G1 y S G2 EQ Hok Hnf z Hz).
    simpl in *. rewrite sb_open_vars_typ. eapply ty_new; eauto.
    apply t2_vars_of_avars_sb; auto.
  - intros G x a S T H1 IH1 G1 y S0 G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S0 G2 EQ Hok Hnf z Hz). simpl in *. eapply ty_rcd_elim; eauto.
  - intros G x y' a S T H1 IH1 H2 IH2 G1 y S0 G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S0 G2 EQ Hok Hnf z Hz). specialize (IH2 G1 y S0 G2 EQ Hok Hnf z Hz).
    simpl in *. eapply ty_fld_asn; eauto.
  - intros L G t u T U H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz. subst G.
    simpl. apply ty_let with (L := (L \u \{y}) \u dom (G1 & y ~ S & G2)).
    + eapply IH1; eauto.
    + intros x Hx. notin_split.
      assert (Hok' : ok (G1 & y ~ S & G2 & x ~ T)) by (apply ok_push; auto).
      specialize (IH2 x ltac:(auto) G1 y S (G2 & x ~ T) ltac:(rewrite concat_assoc; auto) Hok' Hnf z Hz).
      rewrite sb_ctx_push, sb_open_trm, sv_fresh in IH2 by auto.
      rewrite concat_assoc in IH2. auto.
  - intros L G l u T U H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz. subst G.
    simpl. apply ty_llit with (L := (L \u \{y}) \u dom (G1 & y ~ S & G2)).
    + eapply IH1; eauto.
    + intros x Hx. notin_split.
      assert (Hok' : ok (G1 & y ~ S & G2 & x ~ T)) by (apply ok_push; auto).
      specialize (IH2 x ltac:(auto) G1 y S (G2 & x ~ T) ltac:(rewrite concat_assoc; auto) Hok' Hnf z Hz).
      rewrite sb_ctx_push, sb_open_trm, sv_fresh in IH2 by auto.
      rewrite concat_assoc in IH2. auto.
  - intros G x T H1 IH1 G1 y S G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S G2 EQ Hok Hnf z Hz). simpl in *. rewrite sb_open_typ in IH1.
    apply ty_rec_intro. auto.
  - intros G x T H1 IH1 G1 y S G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S G2 EQ Hok Hnf z Hz). simpl in *. rewrite sb_open_typ.
    apply ty_rec_elim. auto.
  - intros G x T U H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S G2 EQ Hok Hnf z Hz). specialize (IH2 G1 y S G2 EQ Hok Hnf z Hz).
    simpl in *. apply ty_and_intro; auto.
  - intros G t T U H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz.
    eapply ty_sub; eauto.
  - intros L G T t U H1 IH1 G1 y S G2 EQ Hok Hnf z Hz. subst G.
    simpl. apply ty_all_intro with (L := (L \u \{y}) \u dom (G1 & y ~ S & G2)).
    intros x Hx. notin_split.
    assert (Hok' : ok (G1 & y ~ S & G2 & x ~ T)) by (apply ok_push; auto).
    specialize (IH1 x ltac:(auto) G1 y S (G2 & x ~ T) ltac:(rewrite concat_assoc; auto) Hok' Hnf z Hz).
    rewrite sb_ctx_push, sb_open_trm, sb_open_typ, sv_fresh in IH1 by auto.
    rewrite concat_assoc in IH1. auto.
  - intros L G Ts is' T ds t T' Hds Ht IH G1 y S G2 EQ Hok Hnf z Hz. subst G.
    simpl. apply ty_con_intro with (L := (L \u \{y}) \u dom (G1 & y ~ S & G2)) (T' := sb_typ y z T').
    + intros x ys Hl Hf. rewrite sb_length_typs in Hl.
      destruct (fresh_union_r Hf) as [Hf12 Hf3]. destruct (fresh_union_r Hf12) as [Hf1 Hf2].
      assert (Hm : List.map (sv y z) (cons x ys) = cons x ys).
      { eapply t2_sv_map; [|eauto]. apply in_singleton_self. }
      pose proof (Hds x ys Hl Hf1) as Hd.
      match goal with |- ?C ⊢ _ ∶ _ => pose proof (@t2_sb_defs_typ _ C _ _ y z Hd) as Hd2 end.
      rewrite sb_open_vars_defs, !sb_open_vars_typ, Hm in Hd2. auto.
    + intros x ys Hl Hf. rewrite sb_length_typs in Hl.
      destruct (fresh_union_r Hf) as [Hf12 Hf3]. destruct (fresh_union_r Hf12) as [Hf1 Hf2].
      assert (Hm : List.map (sv y z) (cons x ys) = cons x ys).
      { eapply t2_sv_map; [|eauto]. apply in_singleton_self. }
      assert (Hok' : ok (G1 & y ~ S & G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)).
      { apply t2_ok_ext; auto. }
      specialize (IH x ys Hl Hf1 G1 y S (G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)
         ltac:(rewrite !concat_assoc; auto) Hok' Hnf z Hz).
      rewrite sb_ctx_push, sb_ctx_concat, t2_sb_ctx_ys, sb_open_vars_trm, !sb_open_vars_typ, Hm in IH by auto.
      rewrite t2_sb_to_list. rewrite !concat_assoc in IH. auto.
  - intros. simpl. apply subtyp_top.
  - intros. simpl. apply subtyp_bot.
  - intros. apply subtyp_refl.
  - intros G S T U H1 IH1 H2 IH2 G1 y S0 G2 EQ Hok Hnf z Hz.
    eapply subtyp_trans; eauto.
  - intros. simpl. apply subtyp_and11.
  - intros. simpl. apply subtyp_and12.
  - intros G S T U H1 IH1 H2 IH2 G1 y S0 G2 EQ Hok Hnf z Hz.
    simpl. apply subtyp_and2; eauto.
  - intros G a T1 T2 U1 U2 H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz.
    simpl. apply subtyp_fld; eauto.
  - intros G A S1 T1 S2 T2 H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz.
    simpl. apply subtyp_typ; eauto.
  - intros G x A S T H1 IH1 G1 y S0 G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S0 G2 EQ Hok Hnf z Hz). simpl in *. eapply subtyp_sel2; eauto.
  - intros G x A S T H1 IH1 G1 y S0 G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S0 G2 EQ Hok Hnf z Hz). simpl in *. eapply subtyp_sel1; eauto.
  - intros L G S1 T1 S2 T2 H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz. subst G.
    simpl. apply subtyp_all with (L := (L \u \{y}) \u dom (G1 & y ~ S & G2)).
    + eapply IH1; eauto.
    + intros x Hx. notin_split.
      assert (Hok' : ok (G1 & y ~ S & G2 & x ~ S2)) by (apply ok_push; auto).
      specialize (IH2 x ltac:(auto) G1 y S (G2 & x ~ S2) ltac:(rewrite concat_assoc; auto) Hok' Hnf z Hz).
      rewrite sb_ctx_push, !sb_open_typ, !sv_fresh in IH2 by auto.
      rewrite concat_assoc in IH2. auto.
  - intros. simpl. apply typ_avars_nil.
  - intros G x T avs Ts H1 IH1 H2 IH2 G1 y S G2 EQ Hok Hnf z Hz.
    specialize (IH1 G1 y S G2 EQ Hok Hnf z Hz). specialize (IH2 G1 y S G2 EQ Hok Hnf z Hz).
    unfold sb_avars in *. simpl in *. apply typ_avars_cons; auto.
Qed.

Lemma t2_nofv_of : forall y G1, y \notin fv_in_values fv G1 -> t2_nofv y G1.
Proof. intros y G1 H x T Hb. eapply fv_in_values_binds; eauto. Qed.

Lemma subst_trm : forall G1 y S G2 (t : trm) T z,
    G1 & y ~ S & G2 ⊢ t ∶ T -> ok (G1 & y ~ S & G2) ->
    y \notin fv_in_values fv G1 -> y \notin fv S ->
    G1 ⊢ trm_var (avar_f z) ∶ S ->
    G1 & sb_ctx y z G2 ⊢ sb_trm y z t ∶ sb_typ y z T.
Proof.
  intros. eapply (proj1 t2_subst_mut); eauto using t2_nofv_of. rewrite sb_fresh_typ; auto.
Qed.
Lemma subst_sub : forall G1 y S G2 T U z,
    G1 & y ~ S & G2 ⊢ T <: U -> ok (G1 & y ~ S & G2) ->
    y \notin fv_in_values fv G1 -> y \notin fv S ->
    G1 ⊢ trm_var (avar_f z) ∶ S ->
    G1 & sb_ctx y z G2 ⊢ sb_typ y z T <: sb_typ y z U.
Proof.
  intros. eapply (proj1 (proj2 (proj2 t2_subst_mut))); eauto using t2_nofv_of. rewrite sb_fresh_typ; auto.
Qed.
Lemma subst_lit : forall G1 y S G2 (l : lit) T z,
    G1 & y ~ S & G2 ⊢ l ∶ T -> ok (G1 & y ~ S & G2) ->
    y \notin fv_in_values fv G1 -> y \notin fv S ->
    G1 ⊢ trm_var (avar_f z) ∶ S ->
    G1 & sb_ctx y z G2 ⊢ sb_lit y z l ∶ sb_typ y z T.
Proof.
  intros. eapply (proj1 (proj2 t2_subst_mut)); eauto using t2_nofv_of. rewrite sb_fresh_typ; auto.
Qed.
Lemma subst_avars : forall G1 y S G2 (avs : avars) Ts z,
    G1 & y ~ S & G2 ⊢ avs :: Ts -> ok (G1 & y ~ S & G2) ->
    y \notin fv_in_values fv G1 -> y \notin fv S ->
    G1 ⊢ trm_var (avar_f z) ∶ S ->
    G1 & sb_ctx y z G2 ⊢ sb_avars y z avs :: sb_typs y z Ts.
Proof.
  intros. eapply (proj2 (proj2 (proj2 t2_subst_mut))); eauto using t2_nofv_of. rewrite sb_fresh_typ; auto.
Qed.
Lemma subst_defs : forall G1 y S G2 (ds : defs) T z,
    G1 & y ~ S & G2 ⊢ ds ∶ T -> ok (G1 & y ~ S & G2) ->
    y \notin fv_in_values fv G1 -> y \notin fv S ->
    G1 ⊢ trm_var (avar_f z) ∶ S ->
    G1 & sb_ctx y z G2 ⊢ sb_defs y z ds ∶ sb_typ y z T.
Proof. intros. eapply t2_sb_defs_typ; eauto. Qed.

(** ===== Narrowing ===== *)

Lemma t2_narrow_mut :
  (forall G (t : trm) T, G ⊢ t ∶ T -> forall G1 x S G2 S', G = G1 & x ~ S & G2 -> ok G ->
      G1 ⊢ S' <: S -> G1 & x ~ S' & G2 ⊢ t ∶ T) /\
  (forall G (l : lit) T, G ⊢ l ∶ T -> forall G1 x S G2 S', G = G1 & x ~ S & G2 -> ok G ->
      G1 ⊢ S' <: S -> G1 & x ~ S' & G2 ⊢ l ∶ T) /\
  (forall G T U, G ⊢ T <: U -> forall G1 x S G2 S', G = G1 & x ~ S & G2 -> ok G ->
      G1 ⊢ S' <: S -> G1 & x ~ S' & G2 ⊢ T <: U) /\
  (forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall G1 x S G2 S', G = G1 & x ~ S & G2 -> ok G ->
      G1 ⊢ S' <: S -> G1 & x ~ S' & G2 ⊢ avs :: Ts).
Proof.
  apply t2_ty_mutind.
  - intros G x0 T Hb G1 x S G2 S' EQ Hok Hs. subst G.
    assert (Hok' : ok (G1 & x ~ S' & G2)) by (eapply ok_middle_change; eauto).
    destruct (binds_middle_inv Hb) as [Hb2 | [[Hn [Hx HT]] | [Hn [Hx Hb1]]]].
    + apply ty_var. apply binds_concat_right. auto.
    + subst x0. subst T. eapply ty_sub.
      * apply ty_var. apply binds_middle_eq. auto.
      * pose proof (weaken_sub (G1 := G1) (G3 := empty) (T := S') (U := S)) as Hw.
        specialize (Hw ltac:(rewrite concat_empty_r; auto) (x ~ S' & G2)).
        rewrite concat_empty_r in Hw. rewrite concat_assoc in Hw. apply Hw. 
        try rewrite concat_empty_r. auto.
    + apply ty_var. apply binds_concat_left_ok; auto.
  - intros G x z S T H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. eapply ty_all_elim; eauto.
  - intros G x avs xs Ts is' T H1 IH1 H2 IH2 Hv G1 x0 S0 G2 S' EQ Hok Hs. eapply ty_new; eauto.
  - intros G x a S T H1 IH1 G1 x0 S0 G2 S' EQ Hok Hs. eapply ty_rcd_elim; eauto.
  - intros G x y a S T H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. eapply ty_fld_asn; eauto.
  - intros L G t u T U H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. subst G.
    apply ty_let with (L := L \u dom (G1 & x0 ~ S0 & G2)).
    + eapply IH1; eauto.
    + intros x Hx. notin_split.
      assert (Hok' : ok (G1 & x0 ~ S0 & G2 & x ~ T)) by (apply ok_push; auto).
      specialize (IH2 x ltac:(auto) G1 x0 S0 (G2 & x ~ T) S' ltac:(rewrite concat_assoc; auto) Hok' Hs).
      rewrite concat_assoc in IH2. auto.
  - intros L G l u T U H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. subst G.
    apply ty_llit with (L := L \u dom (G1 & x0 ~ S0 & G2)) (T := T).
    + eapply IH1; eauto.
    + intros x Hx. notin_split.
      assert (Hok' : ok (G1 & x0 ~ S0 & G2 & x ~ T)) by (apply ok_push; auto).
      specialize (IH2 x ltac:(auto) G1 x0 S0 (G2 & x ~ T) S' ltac:(rewrite concat_assoc; auto) Hok' Hs).
      rewrite concat_assoc in IH2. auto.
  - intros G x T H1 IH1 G1 x0 S0 G2 S' EQ Hok Hs. apply ty_rec_intro. eauto.
  - intros G x T H1 IH1 G1 x0 S0 G2 S' EQ Hok Hs. apply ty_rec_elim. eauto.
  - intros G x T U H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. apply ty_and_intro; eauto.
  - intros G t T U H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. eapply ty_sub; eauto.
  - intros L G T t U H1 IH1 G1 x0 S0 G2 S' EQ Hok Hs. subst G.
    apply ty_all_intro with (L := L \u dom (G1 & x0 ~ S0 & G2)).
    intros x Hx. notin_split.
    assert (Hok' : ok (G1 & x0 ~ S0 & G2 & x ~ T)) by (apply ok_push; auto).
    specialize (IH1 x ltac:(auto) G1 x0 S0 (G2 & x ~ T) S' ltac:(rewrite concat_assoc; auto) Hok' Hs).
    rewrite concat_assoc in IH1. auto.
  - intros L G Ts is' T ds t T' Hds Ht IH G1 x0 S0 G2 S' EQ Hok Hs. subst G.
    apply ty_con_intro with (L := L \u dom (G1 & x0 ~ S0 & G2)) (T' := T').
    + intros x ys Hl Hf. eapply t2_defs_ctx. eapply Hds; eauto; try (eapply fresh_union_r1; eauto).
    + intros x ys Hl Hf.
      assert (Hok' : ok (G1 & x0 ~ S0 & G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)).
      { apply t2_ok_ext; auto; try (eapply fresh_union_r2; eauto). }
      specialize (IH x ys Hl ltac:(eapply fresh_union_r1; eauto) G1 x0 S0
        (G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T) S' ltac:(rewrite !concat_assoc; auto) Hok' Hs).
      rewrite !concat_assoc in IH. auto.
  - intros. apply subtyp_top.
  - intros. apply subtyp_bot.
  - intros. apply subtyp_refl.
  - intros G S T U H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. eapply subtyp_trans; eauto.
  - intros. apply subtyp_and11.
  - intros. apply subtyp_and12.
  - intros G S T U H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. apply subtyp_and2; eauto.
  - intros G a T1 T2 U1 U2 H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. apply subtyp_fld; eauto.
  - intros G A S1 T1 S2 T2 H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. apply subtyp_typ; eauto.
  - intros G x A S T H1 IH1 G1 x0 S0 G2 S' EQ Hok Hs. eapply subtyp_sel2; eauto.
  - intros G x A S T H1 IH1 G1 x0 S0 G2 S' EQ Hok Hs. eapply subtyp_sel1; eauto.
  - intros L G S1 T1 S2 T2 H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. subst G.
    apply subtyp_all with (L := L \u dom (G1 & x0 ~ S0 & G2)).
    + eapply IH1; eauto.
    + intros x Hx. notin_split.
      assert (Hok' : ok (G1 & x0 ~ S0 & G2 & x ~ S2)) by (apply ok_push; auto).
      specialize (IH2 x ltac:(auto) G1 x0 S0 (G2 & x ~ S2) S' ltac:(rewrite concat_assoc; auto) Hok' Hs).
      rewrite concat_assoc in IH2. auto.
  - intros. apply typ_avars_nil.
  - intros G x T avs Ts H1 IH1 H2 IH2 G1 x0 S0 G2 S' EQ Hok Hs. apply typ_avars_cons; eauto.
Qed.

Lemma narrow_trm : forall G1 x S G2 (t : trm) T S',
    G1 & x ~ S & G2 ⊢ t ∶ T -> ok (G1 & x ~ S & G2) ->
    G1 ⊢ S' <: S -> x # G1 ->
    G1 & x ~ S' & G2 ⊢ t ∶ T.
Proof. intros. eapply (proj1 t2_narrow_mut); eauto. Qed.
Lemma narrow_sub : forall G1 x S G2 T U S',
    G1 & x ~ S & G2 ⊢ T <: U -> ok (G1 & x ~ S & G2) ->
    G1 ⊢ S' <: S -> x # G1 ->
    G1 & x ~ S' & G2 ⊢ T <: U.
Proof. intros. eapply (proj1 (proj2 (proj2 t2_narrow_mut))); eauto. Qed.

(** ===== Instantiation ===== *)

Lemma t2_nofv_push : forall y G x S, t2_nofv y G -> y \notin fv S -> t2_nofv y (G & x ~ S).
Proof.
  intros y G x S H1 H2 x0 T Hb. destruct (binds_push_inv Hb) as [[_ ->] | [_ Hb']]; auto. eapply H1; eauto.
Qed.

Lemma inst_trm : forall L G z S (t : trm) T,
    ok G -> G ⊢ trm_var (avar_f z) ∶ S ->
    (forall y, y \notin L -> G & y ~ S ⊢ open y t ∶ T) ->
    G ⊢ open z t ∶ T.
Proof.
  intros L G z S t T Hok Hz Hall.
  destruct (var_fresh (L \u dom G \u fv_in_values fv G \u fv S \u fvt_trm t \u fv T)) as [y Hy].
  notin_split.
  assert (Hy1 : G & y ~ S & empty ⊢ open y t ∶ _) by (rewrite concat_empty_r; apply Hall; auto).
  pose proof (subst_trm (z := z) Hy1) as Hres.
  specialize (Hres ltac:(rewrite concat_empty_r; apply ok_push; auto) ltac:(auto) ltac:(auto) Hz).
  rewrite sb_ctx_empty, concat_empty_r in Hres.
  rewrite <- sb_intro_trm, sb_fresh_typ in Hres by auto. auto.
Qed.

Lemma inst_trm_dep : forall L G z S (t : trm) U,
    ok G -> G ⊢ trm_var (avar_f z) ∶ S ->
    (forall y, y \notin L -> G & y ~ S ⊢ open y t ∶ open y U) ->
    G ⊢ open z t ∶ open z U.
Proof.
  intros L G z S t U Hok Hz Hall.
  destruct (var_fresh (L \u dom G \u fv_in_values fv G \u fv S \u fvt_trm t \u fv U)) as [y Hy].
  notin_split.
  assert (Hy1 : G & y ~ S & empty ⊢ open y t ∶ _) by (rewrite concat_empty_r; apply Hall; auto).
  pose proof (subst_trm (z := z) Hy1) as Hres.
  specialize (Hres ltac:(rewrite concat_empty_r; apply ok_push; auto) ltac:(auto) ltac:(auto) Hz).
  rewrite sb_ctx_empty, concat_empty_r in Hres.
  rewrite <- sb_intro_trm, <- sb_intro_typ in Hres by auto. auto.
Qed.

Lemma inst_sub : forall L G z S T U,
    ok G -> G ⊢ trm_var (avar_f z) ∶ S ->
    (forall y, y \notin L -> G & y ~ S ⊢ open y T <: open y U) ->
    G ⊢ open z T <: open z U.
Proof.
  intros L G z S T U Hok Hz Hall.
  destruct (var_fresh (L \u dom G \u fv_in_values fv G \u fv S \u fv T \u fv U)) as [y Hy].
  notin_split.
  assert (Hy1 : G & y ~ S & empty ⊢ open y T <: open y U) by (rewrite concat_empty_r; apply Hall; auto).
  pose proof (subst_sub (z := z) Hy1) as Hres.
  specialize (Hres ltac:(rewrite concat_empty_r; apply ok_push; auto) ltac:(auto) ltac:(auto) Hz).
  rewrite sb_ctx_empty, concat_empty_r in Hres.
  rewrite <- sb_intro_typ, <- sb_intro_typ in Hres by auto. auto.
Qed.

Lemma inst_trm_fresh : forall L G x S (t : trm) T,
    ok G -> x # G ->
    (forall y, y \notin L -> G & y ~ S ⊢ open y t ∶ T) ->
    G & x ~ S ⊢ open x t ∶ T.
Proof.
  intros L G x S t T Hok Hx Hall.
  destruct (var_fresh (L \u \{x} \u dom G \u fv_in_values fv G \u fv S \u fvt_trm t \u fv T)) as [y Hy].
  notin_split.
  assert (Hok1 : ok (G & x ~ S)) by (apply ok_push; auto).
  assert (Hok2 : ok (G & x ~ S & y ~ S)) by (apply ok_push; auto).
  pose proof (@weaken_trm G (y ~ S) _ _ (Hall y ltac:(auto)) (x ~ S)) as Hw0.
  specialize (Hw0 Hok2).
  pose proof (proj1 t2_subst_mut _ _ _ Hw0 (G & x ~ S) y S empty ltac:(rewrite concat_empty_r; auto)
     Hok2) as Hres.
  specialize (Hres ltac:(apply t2_nofv_push; [apply t2_nofv_of|]; auto) x).
  rewrite sb_fresh_typ in Hres by auto.
  specialize (Hres ltac:(apply ty_var; apply binds_push_eq)).
  rewrite sb_ctx_empty, concat_empty_r in Hres.
  rewrite <- sb_intro_trm, sb_fresh_typ in Hres by auto. auto.
Qed.

(** ===== Inversion ===== *)

Ltac t2_ind P :=
  apply (t2_ty_trm_mut (fun G t V (_ : G ⊢ t ∶ V) => P G t V)
                       (fun _ _ _ (_ : ty_lit _ _ _) => True)
                       (fun _ _ _ (_ : subtyp _ _ _) => True)
                       (fun _ _ _ (_ : ty_avars _ _ _) => True));
  [ .. ]; cbv beta.

Lemma inv_let : forall G T t u V, G ⊢ trm_let T t u ∶ V ->
    exists U L, G ⊢ t ∶ T /\ (forall x, x \notin L -> G & x ~ T ⊢ open x u ∶ U) /\ G ⊢ U <: V.
Proof.
  intros G T t u V H.
  remember (trm_let T t u) as t0 eqn:Heq. revert T t u Heq. revert G t0 V H.
  t2_ind (fun G t0 V => forall T t u, t0 = trm_let T t u -> exists U L, G ⊢ t ∶ T /\ (forall x, x \notin L -> G & x ~ T ⊢ open x u ∶ U) /\ G ⊢ U <: V).
  all: try (intros; exact I).
  all: try (intros; discriminate).
  - intros L G t u T U H1 IH1 H2 IH2 T0 t0 u0 Heq. inversion Heq; subst.
    exists U, L. repeat split; auto. apply subtyp_refl.
  - intros G t T U H1 IH1 H2 _ T0 t0 u Heq.
    destruct (IH1 _ _ _ Heq) as [U0 [L0 [A [B C]]]].
    exists U0, L0. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_llit : forall G T l u V, G ⊢ trm_lit T l u ∶ V ->
    exists U L, G ⊢ l ∶ T /\ (forall x, x \notin L -> G & x ~ T ⊢ open x u ∶ U) /\ G ⊢ U <: V.
Proof.
  intros G T t u V H.
  remember (trm_lit T t u) as t0 eqn:Heq. revert T t u Heq. revert G t0 V H.
  t2_ind (fun G t0 V => forall T (l : lit) u, t0 = trm_lit T l u -> exists U L, G ⊢ l ∶ T /\ (forall x, x \notin L -> G & x ~ T ⊢ open x u ∶ U) /\ G ⊢ U <: V).
  all: try (intros; exact I).
  all: try (intros; discriminate).
  - intros L G l u T U H1 IH1 H2 IH2 T0 l0 u0 Heq. inversion Heq; subst.
    exists U, L. repeat split; auto. apply subtyp_refl.
  - intros G t T U H1 IH1 H2 _ T0 t0 u Heq.
    destruct (IH1 _ _ _ Heq) as [U0 [L0 [A [B C]]]].
    exists U0, L0. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_app : forall G f z V, G ⊢ trm_app (avar_f f) (avar_f z) ∶ V ->
    exists S T, G ⊢ trm_var (avar_f f) ∶ typ_all S T /\ G ⊢ trm_var (avar_f z) ∶ S /\ G ⊢ open z T <: V.
Proof.
  intros G f z V H.
  remember (trm_app (avar_f f) (avar_f z)) as t0 eqn:Heq. revert f z Heq. revert G t0 V H.
  t2_ind (fun G t0 V => forall f z, t0 = trm_app (avar_f f) (avar_f z) -> exists S T, G ⊢ trm_var (avar_f f) ∶ typ_all S T /\ G ⊢ trm_var (avar_f z) ∶ S /\ G ⊢ open z T <: V).
  all: try (intros; exact I).
  all: try (intros; discriminate).
  - intros G x z S T H1 IH1 H2 IH2 f z0 Heq. inversion Heq; subst.
    exists S, T. repeat split; auto. apply subtyp_refl.
  - intros G t T U H1 IH1 H2 _ f z Heq.
    destruct (IH1 _ _ Heq) as [S0 [T0 [A [B C]]]].
    exists S0, T0. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_sel : forall G x a V, G ⊢ trm_sel (avar_f x) a ∶ V ->
    exists S T, G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm a S T) /\ G ⊢ T <: V.
Proof.
  intros G x a V H.
  remember (trm_sel (avar_f x) a) as t0 eqn:Heq. revert x a Heq. revert G t0 V H.
  t2_ind (fun G t0 V => forall x a, t0 = trm_sel (avar_f x) a -> exists S T, G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm a S T) /\ G ⊢ T <: V).
  all: try (intros; exact I).
  all: try (intros; discriminate).
  - intros G x a S T H1 IH1 x0 a0 Heq. inversion Heq; subst.
    exists S, T. repeat split; auto. apply subtyp_refl.
  - intros G t T U H1 IH1 H2 _ x a Heq.
    destruct (IH1 _ _ Heq) as [S0 [T0 [A B]]].
    exists S0, T0. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_asn : forall G x a y V, G ⊢ trm_asn (avar_f x) a (avar_f y) ∶ V ->
    exists S T, G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm a S T) /\ G ⊢ trm_var (avar_f y) ∶ S /\ G ⊢ T <: V.
Proof.
  intros G x a y V H.
  remember (trm_asn (avar_f x) a (avar_f y)) as t0 eqn:Heq. revert x a y Heq. revert G t0 V H.
  t2_ind (fun G t0 V => forall x a y, t0 = trm_asn (avar_f x) a (avar_f y) -> exists S T, G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm a S T) /\ G ⊢ trm_var (avar_f y) ∶ S /\ G ⊢ T <: V).
  all: try (intros; exact I).
  all: try (intros; discriminate).
  - intros G x y a S T H1 IH1 H2 IH2 x0 a0 y0 Heq. inversion Heq; subst.
    exists S, T. repeat split; auto. apply subtyp_refl.
  - intros G t T U H1 IH1 H2 _ x a y Heq.
    destruct (IH1 _ _ _ Heq) as [S0 [T0 [A [B C]]]].
    exists S0, T0. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_new : forall G c avs V, G ⊢ trm_new (avar_f c) avs ∶ V ->
    exists xs Ts is' T, G ⊢ trm_var (avar_f c) ∶ typ_con Ts is' T /\ G ⊢ avs :: Ts /\ vars_of_avars xs avs /\
                        G ⊢ typ_bnd (open_rec_vars 1 xs T) <: V.
Proof.
  intros G c avs V H.
  remember (trm_new (avar_f c) avs) as t0 eqn:Heq. revert c avs Heq. revert G t0 V H.
  t2_ind (fun G t0 V => forall c (avs : avars), t0 = trm_new (avar_f c) avs -> exists xs Ts is' T, G ⊢ trm_var (avar_f c) ∶ typ_con Ts is' T /\ G ⊢ avs :: Ts /\ vars_of_avars xs avs /\
                        G ⊢ typ_bnd (open_rec_vars 1 xs T) <: V).
  all: try (intros; exact I).
  all: try (intros; discriminate).
  - intros G x avs xs Ts is' T H1 IH1 H2 IH2 Hv c avs0 Heq. inversion Heq; subst.
    exists xs, Ts, is', T. repeat split; auto. apply subtyp_refl.
  - intros G t T U H1 IH1 H2 _ c avs Heq.
    destruct (IH1 _ _ Heq) as [xs [Ts [is' [T0 [A [B [C D]]]]]]].
    exists xs, Ts, is', T0. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

Lemma inv_lit_fun : forall G T t V, G ⊢ lit_fun T t ∶ V ->
    exists U L, V = typ_all T U /\ (forall x, x \notin L -> G & x ~ T ⊢ open x t ∶ open x U).
Proof.
  intros G T t V H. inversion H; subst. eauto.
Qed.

Lemma inv_lit_con : forall G Ts is' T ds t V, G ⊢ lit_con Ts is' T ds t ∶ V ->
    V = typ_con Ts is' T /\
    exists L T', 
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
        G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T ⊢ open_vars (x :: ys) ds ∶ open_vars (x :: ys) T) /\
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
        G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T ⊢ open_vars (x :: ys) t ∶ open_vars (x :: ys) T').
Proof.
  intros G Ts is' T ds t V H. inversion H; subst. split; auto. eauto.
Qed.

(** ===== Variable typing facts ===== *)

Lemma ty_var_in_dom : forall G x T, G ⊢ trm_var (avar_f x) ∶ T -> x \in dom G.
Proof.
  intros G x T H.
  remember (trm_var (avar_f x)) as t0 eqn:Heq. revert x Heq. revert G t0 T H.
  t2_ind (fun (G : ctx) (t0 : trm) (V : typ) => forall x, t0 = trm_var (avar_f x) -> x \in dom G).
  all: try (intros; exact I).
  all: try (intros; discriminate).
  - intros G x T Hb x0 Heq. inversion Heq; subst.
    destruct (classicT (x0 \in dom G)); auto. exfalso. eapply binds_fresh_inv; eauto.
  - intros G x T H1 IH1 x0 Heq. inversion Heq; subst. auto.
  - intros G x T H1 IH1 x0 Heq. inversion Heq; subst. auto.
  - intros G x T U H1 IH1 H2 IH2 x0 Heq. inversion Heq; subst. auto.
  - intros G t T U H1 IH1 H2 _ x Heq. eauto.
Qed.

Definition lf_trm (t : trm) : Prop :=
  match t with
  | trm_var a => exists x, a = avar_f x
  | trm_sel a _ => exists x, a = avar_f x
  | trm_app a b => (exists x, a = avar_f x) /\ (exists z, b = avar_f z)
  | trm_asn a _ b => (exists x, a = avar_f x) /\ (exists z, b = avar_f z)
  | trm_new a avs => (exists x, a = avar_f x) /\ (exists xs, vars_of_avars xs avs)
  | _ => True
  end.

Lemma ty_trm_lf : forall G (t : trm) T, G ⊢ t ∶ T -> lf_trm t.
Proof.
  intros G t T H. revert G t T H.
  t2_ind (fun (G : ctx) (t : trm) (V : typ) => lf_trm t).
  all: try (intros; exact I).
  all: intros; simpl in *; try split; eauto.
Qed.

(** ===== Misc ===== *)

Lemma avars_forall2 : forall G (avs : avars) Ts ys, G ⊢ avs :: Ts -> vars_of_avars ys avs ->
    List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) ys (to_list Ts).
Proof.
  intros G avs Ts ys H Hv. revert Ts H. induction Hv; intros Ts H.
  - inversion H; subst. simpl. constructor.
  - inversion H; subst. simpl. constructor; auto.
Qed.

Lemma t2_labels_hmap : forall l (ds : defs),
    labels_hasnt ds l -> labels_hasnt (heap_defs_of_defs ds) l.
Proof.
  unfold labels_hasnt. induction ds; intros; simpl in *; auto.
  assert (Hl : label_of (heap_def_of_def a) = label_of a) by (destruct a; auto).
  rewrite Hl. case_if; auto; try discriminate.
Qed.

Lemma defs_to_hdefs : forall G (ds : defs) T, G ⊢ ds ∶ T -> G ⊢ heap_defs_of_defs ds ∶ T.
Proof.
  intros. induction H.
  - unfold heap_defs_of_defs. simpl. apply ty_defs_one. inversion H; subst; simpl.
    + apply ty_heap_def_typ.
    + apply ty_heap_def_trm_none.
  - unfold heap_defs_of_defs. simpl. apply ty_defs_cons; auto.
    + inversion H0; subst; simpl.
      * apply ty_heap_def_typ.
      * apply ty_heap_def_trm_none.
    + assert (Hl : label_of (heap_def_of_def d) = label_of d) by (destruct d; auto).
      rewrite Hl. apply t2_labels_hmap. auto.
Qed.

Lemma t2_open_hdefs : forall k y (ds : defs),
    open_rec k y (heap_defs_of_defs ds) = heap_defs_of_defs (open_rec k y ds).
Proof.
  induction ds; simpl; auto.
  unfold heap_defs_of_defs in *. simpl in *. change (open_rec_list k y (List.map heap_def_of_def ds)) with (open_rec k y (List.map heap_def_of_def ds)). rewrite IHds. f_equal.
  destruct a; simpl; auto.
Qed.

Lemma open_vars_hdefs : forall ys k (ds : defs), open_rec_vars k ys (heap_defs_of_defs ds) = heap_defs_of_defs (open_rec_vars k ys ds).
Proof.
  induction ys; intros; simpl; auto.
  rewrite t2_open_hdefs. apply IHys.
Qed.

(** ===== Helpers for constructor instantiation ===== *)

Lemma t2_fresh_mono : forall xs n (L1 L2 : vars),
    (forall v, v \in L2 -> v \in L1) -> fresh L1 n xs -> fresh L2 n xs.
Proof.
  induction xs; intros n L1 L2 Hsub Hf; destruct n; simpl in *; auto.
  destruct Hf as [Ha Hf]. split.
  - intro Hin. apply Ha. auto.
  - eapply IHxs; [|eauto]. intros v Hv. rewrite in_union in *. destruct Hv; auto.
Qed.

Lemma t2_in_from_list : forall (l : list var) v, List.In v l -> v \in from_list l.
Proof.
  induction l; intros v H; simpl in H; [contradiction|].
  rewrite from_list_cons, in_union. destruct H.
  - subst. left. rewrite in_singleton. auto.
  - right. auto.
Qed.

Lemma t2_neq_of_notin : forall (l : list var) y, y \notin from_list l -> forall v, List.In v l -> v <> y.
Proof.
  intros l y H v Hv Heq. subst. apply H. apply t2_in_from_list. auto.
Qed.

Lemma t2_map_sv_notin : forall (l : list var) y z, (forall v, List.In v l -> v <> y) -> List.map (sv y z) l = l.
Proof.
  induction l; intros; simpl; auto.
  rewrite sv_neq by (apply H; simpl; auto). f_equal. apply IHl. intros. apply H. simpl. auto.
Qed.

Lemma t2_sv_app : forall (pre suf : list var) y z,
    (forall v, List.In v pre -> v <> y) -> (forall v, List.In v suf -> v <> y) ->
    List.map (sv y z) (pre ++ y :: suf)%list = (pre ++ z :: suf)%list.
Proof.
  intros. rewrite List.map_app. simpl. rewrite sv_eq. rewrite t2_map_sv_notin by auto.
  rewrite t2_map_sv_notin by auto. auto.
Qed.

Lemma t2_map_sb_fresh : forall (Tl : list typ) y z, y \notin fv Tl -> List.map (sb_typ y z) Tl = Tl.
Proof.
  induction Tl; intros; simpl in *; auto. notin_split. rewrite sb_fresh_typ by auto. f_equal. auto.
Qed.

Lemma t2_fv_open_typ_aux :
  (forall T k u y, y \notin fv_typ T -> y <> u -> y \notin fv_typ (open_rec k u T)) /\
  (forall Ts k u y, y \notin fv_typs Ts -> y <> u -> y \notin fv_typs (open_rec k u Ts)) /\
  (forall D k u y, y \notin fv_dec D -> y <> u -> y \notin fv_dec (open_rec_dec k u D)).
Proof.
  apply typ_mutind; intros; simpl in *; notin_split; try (apply notin_union; split; auto; fail); auto.
  - destruct a; simpl; auto. case_if; simpl; auto.
Qed.

Lemma t2_fv_open_typ : forall (T : typ) k u y, y \notin fv T -> y <> u -> y \notin fv (open_rec k u T).
Proof. intros. apply (proj1 t2_fv_open_typ_aux); auto. Qed.

Lemma t2_fv_open_vars : forall (ys : list var) k (T : typ) y, y \notin fv T -> (forall v, List.In v ys -> v <> y) -> y \notin fv (open_rec_vars k ys T).
Proof.
  induction ys; intros; simpl; auto.
  apply IHys.
  - apply t2_fv_open_typ; auto. intro Heq. apply (H0 a); simpl; auto.
  - intros. apply H0. simpl. auto.
Qed.

Lemma t2_length_s_open : forall Ts k u, length_s (open_rec k u Ts) = length_s Ts.
Proof.
  induction Ts; intros; simpl; auto. unfold length_s in *; simpl in *. rewrite IHTs. auto.
Qed.

Lemma t2_open_comm_aux :
  (forall (T : typ) i j u v, i <> j -> open_rec i u (open_rec j v T) = open_rec j v (open_rec i u T)) /\
  (forall (Ts : typs) i j u v, i <> j -> open_rec i u (open_rec j v Ts) = open_rec j v (open_rec i u Ts)) /\
  (forall (D : dec) i j u v, i <> j -> open_rec_dec i u (open_rec_dec j v D) = open_rec_dec j v (open_rec_dec i u D)).
Proof.
  apply typ_mutind; intros; simpl in *; try (f_equal; auto; fail).
  - f_equal. destruct a; simpl; auto. repeat (simpl; case_if; auto); try congruence.
  - rewrite !t2_length_s_open. f_equal; [apply H | apply H0]; lia.
Qed.

Lemma t2_open_comm : forall (T : typ) i j u v, i <> j -> open_rec i u (open_rec j v T) = open_rec j v (open_rec i u T).
Proof. intros. apply (proj1 t2_open_comm_aux); auto. Qed.

Lemma t2_open_vars_comm : forall (ys : list var) k i (T : typ) x, i < k ->
    open_rec_vars k ys (open_rec i x T) = open_rec i x (open_rec_vars k ys T).
Proof.
  induction ys; intros; simpl; auto.
  rewrite t2_open_comm by lia. apply IHys. lia.
Qed.

(** ===== Constructor body instantiation (generic over trm / defs) ===== *)

Lemma t2_app_cons : forall (pre l : list var) z, ((pre ++ z :: nil) ++ l)%list = (pre ++ z :: l)%list.
Proof. intros. rewrite <- List.app_assoc. simpl. auto. Qed.

Section T2ConInst.
Context {A : Set} {OA : Openable A}.
Variables (sbA : var -> var -> A -> A) (fvA : A -> vars) (J : ctx -> A -> typ -> Prop).
Hypothesis H_open : forall ys k X y z, sbA y z (open_rec_vars k ys X) = open_rec_vars k (List.map (sv y z) ys) (sbA y z X).
Hypothesis H_fresh : forall X y z, y \notin fvA X -> sbA y z X = X.
Hypothesis H_subst : forall G1 y S G2 X T z, J (G1 & y ~ S & G2) X T -> ok (G1 & y ~ S & G2) ->
    t2_nofv y G1 -> G1 ⊢ trm_var (avar_f z) ∶ sb_typ y z S ->
    J (G1 & sb_ctx y z G2) (sbA y z X) (sb_typ y z T).
Hypothesis H_weaken : forall G1 G2 G3 X T, J (G1 & G3) X T -> ok (G1 & G2 & G3) -> J (G1 & G2 & G3) X T.

Lemma t2_ci_ys : forall (suf : list var) G pre ysall suf' (Tl : list typ) (X : A) (B T0 : typ) x,
  (pre ++ suf')%list = ysall -> ok G -> x # G ->
  length suf = length Tl -> length suf' = length Tl ->
  List.Forall2 (fun y T => G ⊢ trm_var (avar_f y) ∶ T) suf' Tl ->
  fresh (dom G \u fv_in_values fv G \u fv Tl \u fvA X \u fv B \u fv T0 \u from_list ysall \u \{x}) (length suf) suf ->
  J (G & suf ~** Tl & x ~ open_rec_vars 1 (pre ++ suf)%list B) (open_rec_vars 1 (pre ++ suf)%list X) (open_rec_vars 1 (pre ++ suf)%list T0) ->
  J (G & x ~ open_rec_vars 1 (pre ++ suf')%list B) (open_rec_vars 1 (pre ++ suf')%list X) (open_rec_vars 1 (pre ++ suf')%list T0).
Proof using H_open H_fresh H_subst.
  induction suf as [|y suf2 IH]; intros G pre ysall suf' Tl X B T0 x Hpre Hok Hx Hl1 Hl2 HF Hf HJ.
  - destruct Tl; simpl in Hl1; try discriminate. destruct suf'; simpl in Hl2; try discriminate.
    simpl in HJ. rewrite singles_nil, concat_empty_r in HJ. rewrite List.app_nil_r in *. auto.
  - destruct Tl as [|T1 Tl2]; simpl in Hl1; try discriminate.
    destruct suf' as [|z suf2']; simpl in Hl2; try discriminate.
    inversion HF as [|z' T1' suf2'' Tl2' Hz HF2]; subst.
    inversion Hl1 as [Hl1']. inversion Hl2 as [Hl2'].
    assert (Hf0 := Hf).
    simpl in Hf. destruct Hf as [Hyn Hf2].
    assert (Hpre_y : forall v, List.In v pre -> v <> y).
    { intros v Hv. assert (Hin : List.In v (pre ++ z :: suf2')%list) by (apply List.in_or_app; left; auto).
      eapply t2_neq_of_notin; [|exact Hin]. notin_split. auto. }
    assert (Hpre_y' : forall v, List.In v pre -> v <> y).
    { auto. }
    assert (Hsuf_y : forall v, List.In v suf2 -> v <> y).
    { intros v Hv. eapply t2_neq_of_notin; [|eauto]. apply fresh_single_notin with (n := length suf2).
      eapply fresh_union_r2; eauto. }
    assert (Hok0 : ok (G & (y :: suf2) ~** (T1 :: Tl2) & x ~ open_rec_vars 1 (pre ++ y :: suf2)%list B)).
    { apply t2_ok_ext; [auto | auto |].
      simpl. split; auto. }
    rewrite t2_singles_cons in HJ, Hok0 by auto.
    rewrite concat_assoc in HJ, Hok0. rewrite <- (concat_assoc (G & y ~ T1)) in HJ, Hok0.
    notin_split.
    assert (HzS : G ⊢ trm_var (avar_f z) ∶ sb_typ y z T1).
    { rewrite sb_fresh_typ; auto. }
    pose proof (H_subst HJ Hok0 (@t2_nofv_of y G ltac:(auto)) HzS) as HJ2.
    clear HJ Hok0.
    rewrite sb_ctx_push, t2_sb_ctx_ys, t2_map_sb_fresh in HJ2 by auto.
    rewrite !sb_open_vars_typ, H_open, !sb_fresh_typ in HJ2 by auto.
    rewrite !t2_sv_app in HJ2 by auto.
    rewrite H_fresh in HJ2 by auto.
    rewrite <- (t2_app_cons pre suf2 z) in HJ2.
    rewrite <- (t2_app_cons pre suf2' z).
    eapply (IH G (pre ++ z :: nil)%list (pre ++ z :: suf2')%list suf2' Tl2 X B T0 x); eauto.
    + rewrite t2_app_cons. auto.
    + change (fv (T1 :: Tl2)%list) with (fv T1 \u fv Tl2) in Hf2.
      eapply t2_fresh_mono; [|exact Hf2].
      intros v Hv. rewrite !in_union in *. tauto.
    + rewrite concat_assoc in HJ2. exact HJ2.
Qed.

Lemma t2_ci_x : forall G (ys' : list var) x x' (X : A) (T T' : typ),
  ok G -> x' # G -> x # G -> x <> x' -> x \notin fv_in_values fv G -> x \notin fvA X ->
  x \notin fv T -> x \notin fv T' -> (forall v, List.In v ys' -> v <> x) ->
  J (G & x ~ open_rec_vars 1 ys' (open x T)) (open_rec_vars 1 ys' (open x X)) (open_rec_vars 1 ys' (open x T')) ->
  J (G & x' ~ typ_bnd (open_rec_vars 1 ys' T)) (open_rec_vars 1 ys' (open x' X)) (open_rec_vars 1 ys' (open x' T')).
Proof using H_open H_fresh H_subst H_weaken.
  intros G ys' x x' X T T' Hok Hx' Hx Hne HxG HxX HxT HxT' Hys H.
  assert (HC : open_rec_vars 1 ys' (open x T) = open x (open_rec_vars 1 ys' T)).
  { apply t2_open_vars_comm. lia. }
  rewrite HC in H.
  assert (HxC : x \notin fv (open_rec_vars 1 ys' T)) by (apply t2_fv_open_vars; auto).
  set (C := open_rec_vars 1 ys' T) in *.
  assert (Hok0 : ok (G & x' ~ typ_bnd C)) by (apply ok_push; auto).
  assert (Hok1 : ok (G & x' ~ typ_bnd C & x ~ open x C)).
  { apply ok_push; auto. }
  pose proof (H_weaken (G2 := x' ~ typ_bnd C) H Hok1) as H1.
  assert (Hz : G & x' ~ typ_bnd C ⊢ trm_var (avar_f x') ∶ sb_typ x x' (open x C)).
  { rewrite sb_open_typ, sv_eq, sb_fresh_typ by auto.
    apply ty_rec_elim. apply ty_var. apply binds_push_eq. }
  assert (Hnf : t2_nofv x (G & x' ~ typ_bnd C)).
  { apply t2_nofv_push; [apply t2_nofv_of; auto|]. exact HxC. }
  pose proof (H_subst (G1 := G & x' ~ typ_bnd C) (y := x) (S := open x C) (G2 := empty) (z := x')
     ltac:(rewrite concat_empty_r; exact H1) ltac:(rewrite concat_empty_r; exact Hok1) Hnf Hz) as H2.
  rewrite sb_ctx_empty, concat_empty_r in H2.
  assert (HX : sbA x x' (open x X) = open x' X).
  { change (open x X) with (open_rec_vars 0 (cons x nil) X).
    rewrite H_open. simpl. rewrite sv_eq, H_fresh by auto. reflexivity. }
  rewrite H_open, t2_map_sv_notin, HX in H2 by auto.
  rewrite sb_open_vars_typ, t2_map_sv_notin, sb_open_typ, sv_eq, sb_fresh_typ in H2 by auto.
  exact H2.
Qed.

Lemma t2_ci_all : forall L G (Ts : typs) (T : typ) (X : A) (T' : typ) (ys' : list var) x',
  (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
      J (G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T) (open_vars (x :: ys) X) (open_vars (x :: ys) T')) ->
  ok G -> x' # G -> length ys' = length_s Ts -> x' \notin from_list ys' ->
  List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) ys' (to_list Ts) ->
  J (G & x' ~ typ_bnd (open_rec_vars 1 ys' T)) (open_vars (x' :: ys') X) (open_vars (x' :: ys') T').
Proof using H_open H_fresh H_subst H_weaken.
  intros L G Ts T X T' ys' x' Hpre Hok Hx' Hlen Hx'ys HF.
  destruct (var_fresh (L \u dom G \u fv_in_values fv G \u fv T \u fv T' \u fvA X \u fv (to_list Ts)
              \u \{x'} \u from_list ys')) as [x Hx].
  notin_split.
  destruct (var_freshes (L \u \{x} \u dom G \u fv_in_values fv G \u fv (to_list Ts) \u fvA (open x X)
              \u fv (open x T) \u fv (open x T') \u from_list ys' \u \{x}) (length ys')) as [ys Hys].
  assert (Hl : length ys = length ys') by (pose proof (fresh_length Hys) as E; rewrite t2_length_eq in E; auto).
  assert (Hl' : length ys = length_s Ts) by (rewrite Hl; auto).
  assert (Hf : fresh L (S (length ys)) (x :: ys)).
  { simpl. split; auto. }
  pose proof (Hpre x ys Hl' Hf) as Hprem.
  assert (Hmid : J (G & x ~ open_rec_vars 1 ys' (open x T)) (open_rec_vars 1 ys' (open x X)) (open_rec_vars 1 ys' (open x T'))).
  { replace (open_rec_vars 1 ys' (open x T)) with (open_rec_vars 1 (nil ++ ys')%list (open x T)) by reflexivity.
    replace (open_rec_vars 1 ys' (open x X)) with (open_rec_vars 1 (nil ++ ys')%list (open x X)) by reflexivity.
    replace (open_rec_vars 1 ys' (open x T')) with (open_rec_vars 1 (nil ++ ys')%list (open x T')) by reflexivity.
    eapply (@t2_ci_ys ys G nil ys' ys' (to_list Ts) (open x X) (open x T) (open x T') x); eauto.
  }
  eapply t2_ci_x; eauto.
  intros v Hv Heq. subst v. apply H7. apply t2_in_from_list. auto.
Qed.
End T2ConInst.

Lemma con_inst_trm : forall L G Ts T (t : trm) T' ys' x',
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
        G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T ⊢ open_vars (x :: ys) t ∶ open_vars (x :: ys) T') ->
    ok G -> x' # G -> length ys' = length_s Ts -> x' \notin from_list ys' ->
    List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) ys' (to_list Ts) ->
    G & x' ~ typ_bnd (open_rec_vars 1 ys' T) ⊢ open_vars (x' :: ys') t ∶ open_vars (x' :: ys') T'.
Proof.
  intros L G Ts T t T' ys' x' Hpre Hok Hx' Hl Hn HF.
  refine (@t2_ci_all trm _ sb_trm fvt_trm (fun G t T => G ⊢ t ∶ T) _ _ _ _ L G Ts T t T' ys' x' Hpre Hok Hx' Hl Hn HF).
  - intros. apply sb_open_vars_trm.
  - intros. apply sb_fresh_trm. auto.
  - intros G1 y S G2 X T0 z H Hok0 Hnf Hz. eapply (proj1 t2_subst_mut); eauto.
  - intros. eapply weaken_trm; eauto.
Qed.

Lemma con_inst_defs : forall L G Ts T (ds : defs) ys' x',
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
        G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T ⊢ open_vars (x :: ys) ds ∶ open_vars (x :: ys) T) ->
    ok G -> x' # G -> length ys' = length_s Ts -> x' \notin from_list ys' ->
    List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) ys' (to_list Ts) ->
    G & x' ~ typ_bnd (open_rec_vars 1 ys' T) ⊢ open_vars (x' :: ys') ds ∶ open x' (open_rec_vars 1 ys' T).
Proof.
  intros L G Ts T ds ys' x' Hpre Hok Hx' Hl Hn HF.
  assert (H : G & x' ~ typ_bnd (open_rec_vars 1 ys' T) ⊢ open_vars (x' :: ys') ds ∶ open_vars (x' :: ys') T).
  { refine (@t2_ci_all defs _ sb_defs (fun ds : defs => fv ds) (fun G (ds : defs) T => G ⊢ ds ∶ T) _ _ _ _ L G Ts T ds T ys' x' Hpre Hok Hx' Hl Hn HF).
    - intros. apply sb_open_vars_defs.
    - intros. apply sb_fresh_defs. auto.
    - intros G1 y S G2 X T0 z H Hok0 Hnf Hz. eapply t2_sb_defs_typ; eauto.
    - intros. eapply weaken_defs; eauto. }
  change (open_vars (x' :: ys') T) with (open_rec_vars 1 ys' (open x' T)) in H.
  rewrite t2_open_vars_comm in H by lia. exact H.
Qed.

(* ===== Core ===== *)

Scheme co_ty_trm_ind := Induction for ty_trm Sort Prop
  with co_ty_lit_ind := Induction for ty_lit Sort Prop
  with co_subtyp_ind := Induction for subtyp Sort Prop
  with co_ty_avars_ind := Induction for ty_avars Sort Prop.

(** Record types: components *)
Inductive rec_has : typ -> dec -> Prop :=
| rh_one : forall D, rec_has (typ_rcd D) D
| rh_and1 : forall T D D', rec_has T D -> rec_has (typ_and T (typ_rcd D')) D
| rh_and2 : forall T D, rec_has (typ_and T (typ_rcd D)) D.

Lemma inert_ok : forall G, inert G -> ok G.
Proof. induction 1. apply ok_empty. apply ok_push; auto. Qed.

Lemma co_inert_binds : forall G x T, inert G -> binds x T G -> inert_typ T.
Proof.
  induction 1; intros.
  - exfalso. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in H2. destruct H2 as [[? ?]|[? ?]]; subst; auto.
Qed.

(** ---- record types ---- *)

Lemma co_label_open_dec : forall D k u, label_of (open_rec_dec k u D) = label_of D.
Proof. destruct D; simpl; auto. Qed.

Lemma co_record_typ_open : forall T ls, record_typ T ls -> forall k u, record_typ (open_rec k u T) ls.
Proof.
  induction 1; intros k u.
  - change (record_typ (typ_rcd (open_rec_dec k u D)) \{l}).
    apply rt_one.
    + destruct H; simpl; constructor.
    + rewrite co_label_open_dec; auto.
  - change (record_typ (typ_and (open_rec k u T) (typ_rcd (open_rec_dec k u D))) (ls \u \{l})).
    apply rt_cons; auto.
    + destruct H0; simpl; constructor.
    + rewrite co_label_open_dec; auto.
Qed.

Lemma record_type_open_vars : forall k ys T, record_type T -> record_type (open_rec_vars k ys T).
Proof.
  intros k ys. revert k. induction ys; intros k T [ls H]; simpl.
  - exists ls; auto.
  - apply IHys. exists ls. apply co_record_typ_open; auto.
Qed.

Lemma co_rec_has_dec : forall V ls, record_typ V ls -> forall D, rec_has V D -> record_dec D.
Proof.
  induction 1; intros D0 R; inversion R; subst; auto.
Qed.

Lemma co_rec_has_in : forall V ls, record_typ V ls -> forall D, rec_has V D -> label_of D \in ls.
Proof.
  induction 1; intros D0 R; inversion R; subst.
  - rewrite in_singleton. auto.
  - rewrite in_union. left. eauto.
  - rewrite in_union. right. rewrite in_singleton. auto.
Qed.

Lemma co_rec_has_uniq : forall V ls, record_typ V ls -> forall D D', rec_has V D -> rec_has V D' ->
  label_of D = label_of D' -> D = D'.
Proof.
  induction 1; intros D1 D2 R1 R2 E; inversion R1; subst; inversion R2; subst; auto.
  - exfalso. apply H2. first [rewrite E | rewrite <- E]. eapply co_rec_has_in; eauto.
  - exfalso. apply H2. first [rewrite <- E | rewrite E]. eapply co_rec_has_in; eauto.
Qed.

Lemma co_rec_has_sub : forall G V D, rec_has V D -> G ⊢ V <: typ_rcd D.
Proof.
  induction 1.
  - apply subtyp_refl.
  - eapply subtyp_trans; [apply subtyp_and11|auto].
  - apply subtyp_and12.
Qed.

(** ---- precise typing ---- *)
Inductive co_pt (G : ctx) : var -> typ -> Prop :=
| co_pt_var : forall x T, binds x T G -> co_pt G x T
| co_pt_rcd : forall x U D, binds x (typ_bnd U) G -> rec_has (open x U) D -> co_pt G x (typ_rcd D).

Lemma co_pt_rcd_inv : forall G x D, inert G -> co_pt G x (typ_rcd D) ->
  exists U ls, binds x (typ_bnd U) G /\ rec_has (open x U) D /\ record_typ (open x U) ls.
Proof.
  intros G x D HI H0. inversion H0; subst.
  - exfalso. match goal with Hb : binds _ _ G |- _ => pose proof (co_inert_binds HI Hb) as HT; inversion HT end.
  - match goal with Hb : binds _ _ G |- _ => rename Hb into H1 end.
    exists U. pose proof (co_inert_binds HI H1) as HT. inversion HT; subst.
    match goal with Hr : record_type U |- _ => pose proof (record_type_open_vars 0 (x::nil) Hr) as [ls ?] end.
    simpl in *. exists ls; auto.
Qed.

Lemma co_pt_uniq : forall G y D D', inert G -> co_pt G y (typ_rcd D) -> co_pt G y (typ_rcd D') ->
  label_of D = label_of D' -> D = D'.
Proof.
  intros. apply co_pt_rcd_inv in H0; auto. apply co_pt_rcd_inv in H1; auto.
  destruct H0 as [U [ls [B1 [R1 RT]]]]. destruct H1 as [U' [ls' [B2 [R2 RT']]]].
  pose proof (binds_functional B1 B2). inversion H0; subst.
  eapply co_rec_has_uniq; eauto.
Qed.

Lemma co_pt_exact_typ : forall G y A S T, inert G -> co_pt G y (typ_rcd (dec_typ A S T)) -> S = T.
Proof.
  intros. apply co_pt_rcd_inv in H0; auto. destruct H0 as [U [ls [B [R RT]]]].
  pose proof (co_rec_has_dec RT R). inversion H0; auto.
Qed.

Lemma co_pt_exact_trm : forall G y a S T, inert G -> co_pt G y (typ_rcd (dec_trm a S T)) -> S = T.
Proof.
  intros. apply co_pt_rcd_inv in H0; auto. destruct H0 as [U [ls [B [R RT]]]].
  pose proof (co_rec_has_dec RT R). inversion H0; auto.
Qed.

Lemma co_pt_ty : forall G x T, co_pt G x T -> G ⊢ trm_var (avar_f x) ∶ T.
Proof.
  induction 1.
  - apply ty_var; auto.
  - eapply ty_sub.
    + apply ty_rec_elim. apply ty_var; eauto.
    + apply co_rec_has_sub; auto.
Qed.

(** ---- tight subtyping ---- *)
Inductive co_tsub (G : ctx) : typ -> typ -> Prop :=
| co_ts_top : forall T, co_tsub G T typ_top
| co_ts_bot : forall T, co_tsub G typ_bot T
| co_ts_refl : forall T, co_tsub G T T
| co_ts_trans : forall S T U, co_tsub G S T -> co_tsub G T U -> co_tsub G S U
| co_ts_and11 : forall T U, co_tsub G (typ_and T U) T
| co_ts_and12 : forall T U, co_tsub G (typ_and T U) U
| co_ts_and2 : forall S T U, co_tsub G S T -> co_tsub G S U -> co_tsub G S (typ_and T U)
| co_ts_fld : forall a T1 T2 U1 U2, co_tsub G T1 T2 -> co_tsub G U1 U2 ->
    co_tsub G (typ_rcd (dec_trm a T2 U1)) (typ_rcd (dec_trm a T1 U2))
| co_ts_typ : forall A S1 T1 S2 T2, co_tsub G S2 S1 -> co_tsub G T1 T2 ->
    co_tsub G (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))
| co_ts_sel2 : forall x A S T, co_pt G x (typ_rcd (dec_typ A S T)) -> co_tsub G S (typ_sel (avar_f x) A)
| co_ts_sel1 : forall x A S T, co_pt G x (typ_rcd (dec_typ A S T)) -> co_tsub G (typ_sel (avar_f x) A) T
| co_ts_all : forall L S1 T1 S2 T2, co_tsub G S2 S1 ->
    (forall x, x \notin L -> G & x ~ S2 ⊢ open x T1 <: open x T2) ->
    co_tsub G (typ_all S1 T1) (typ_all S2 T2).

Lemma co_tsub_sub : forall G T U, co_tsub G T U -> G ⊢ T <: U.
Proof.
  induction 1.
  - apply subtyp_top.
  - apply subtyp_bot.
  - apply subtyp_refl.
  - eapply subtyp_trans; eauto.
  - apply subtyp_and11.
  - apply subtyp_and12.
  - apply subtyp_and2; auto.
  - apply subtyp_fld; auto.
  - apply subtyp_typ; auto.
  - eapply subtyp_sel2. apply co_pt_ty; eauto.
  - eapply subtyp_sel1. apply co_pt_ty; eauto.
  - eapply subtyp_all; eauto.
Qed.

(** ---- invertible typing ---- *)
Inductive co_inv (G : ctx) (x : var) : typ -> Prop :=
| co_i_prec : forall T, co_pt G x T -> co_inv G x T
| co_i_trm : forall a S T S' T', co_inv G x (typ_rcd (dec_trm a S T)) ->
    co_tsub G S' S -> co_tsub G T T' -> co_inv G x (typ_rcd (dec_trm a S' T'))
| co_i_typ : forall A S T S' T', co_inv G x (typ_rcd (dec_typ A S T)) ->
    co_tsub G S' S -> co_tsub G T T' -> co_inv G x (typ_rcd (dec_typ A S' T'))
| co_i_all : forall L S T S2 T2, co_inv G x (typ_all S T) -> co_tsub G S2 S ->
    (forall y, y \notin L -> G & y ~ S2 ⊢ open y T <: open y T2) ->
    co_inv G x (typ_all S2 T2)
| co_i_and : forall T U, co_inv G x T -> co_inv G x U -> co_inv G x (typ_and T U)
| co_i_top : co_inv G x typ_top
| co_i_sel : forall y A S T, co_inv G x S -> co_pt G y (typ_rcd (dec_typ A S T)) ->
    co_inv G x (typ_sel (avar_f y) A)
| co_i_bnd : forall T, co_inv G x (open x T) -> co_inv G x (typ_bnd T).

(** inversion lemmas *)
Ltac co_pt_bad HI :=
  match goal with
  | Hb : binds _ _ _ |- _ => let HT := fresh "HT" in pose proof (co_inert_binds HI Hb) as HT; inversion HT
  end.

Lemma co_inv_of_record : forall G x V ls, record_typ V ls ->
  (forall D, rec_has V D -> co_inv G x (typ_rcd D)) -> co_inv G x V.
Proof.
  intros G x V ls H. induction H; intros R.
  - apply R. constructor.
  - apply co_i_and.
    + apply IHrecord_typ. intros D0 R0. apply R. constructor; auto.
    + apply R. apply rh_and2.
Qed.

Lemma co_inv_rec_elim : forall G x T0, inert G -> co_inv G x T0 -> forall T, T0 = typ_bnd T -> co_inv G x (open x T).
Proof.
  intros G x T0 HI H. induction H; intros T0' E; try discriminate; inversion E; subst.
  - inversion H; subst; try discriminate.
    pose proof (co_inert_binds HI H1) as HT. inversion HT; subst.
    match goal with Hr : record_type _ |- _ => pose proof (record_type_open_vars 0 (x::nil) Hr) as [ls ?] end.
    simpl in *.
    eapply co_inv_of_record; eauto.
    intros D R. apply co_i_prec. eapply co_pt_rcd; eauto.
  - auto.
Qed.

Lemma co_inv_and : forall G x T0, inert G -> co_inv G x T0 -> forall T U, T0 = typ_and T U -> co_inv G x T /\ co_inv G x U.
Proof.
  intros G x T0 HI H. induction H; intros T0' U0 E; try discriminate; inversion E; subst.
  - inversion H; subst; try discriminate. co_pt_bad HI.
  - auto.
Qed.

Lemma co_inv_bot : forall G x, inert G -> co_inv G x typ_bot -> False.
Proof.
  intros G x HI H. remember typ_bot as T0. induction H; try discriminate.
  inversion H; subst; try discriminate. co_pt_bad HI.
Qed.

Lemma co_inv_sel : forall G x T0, inert G -> co_inv G x T0 -> forall y A S T, T0 = typ_sel (avar_f y) A ->
  co_pt G y (typ_rcd (dec_typ A S T)) -> co_inv G x T.
Proof.
  intros G x T0 HI H. induction H; intros y0 A0 S0 T0' E P; try discriminate; inversion E; subst.
  - inversion H; subst; try discriminate. co_pt_bad HI.
  - pose proof (co_pt_uniq HI H0 P (eq_refl _)) as EE. inversion EE; subst.
    pose proof (co_pt_exact_typ HI P). subst. auto.
Qed.

Lemma co_inv_con : forall G x T0, inert G -> co_inv G x T0 -> forall Ts is' T, T0 = typ_con Ts is' T ->
  binds x (typ_con Ts is' T) G.
Proof.
  intros G x T0 HI H. induction H; intros Ts is' T1 E; try discriminate; inversion E; subst.
  inversion H; subst; try discriminate. auto.
Qed.

Lemma co_inv_all : forall G x T0, inert G -> co_inv G x T0 -> forall S T, T0 = typ_all S T ->
  exists S0 U0, binds x (typ_all S0 U0) G /\ G ⊢ S <: S0 /\
      exists L, forall y, y \notin L -> G & y ~ S ⊢ open y U0 <: open y T.
Proof.
  intros G x T0 HI H. induction H; intros S0 T1 E; try discriminate; inversion E; subst.
  - inversion H; subst; try discriminate.
    exists S0, T1. split; auto. split; [apply subtyp_refl|].
    exists (\{} : vars). intros. apply subtyp_refl.
  - match goal with IH : forall S T, _ = _ -> _ |- _ => destruct (IH _ _ (eq_refl _)) as [Sa [Ua [B [Hs [L0 HL]]]]] end.
    exists Sa, Ua. split; auto. split.
    + eapply subtyp_trans; [apply co_tsub_sub; eauto|auto].
    + exists (L \u L0 \u dom G). intros y Hy. notin_split.
      eapply subtyp_trans; [|auto].
      assert (HN : G & y ~ S0 & empty ⊢ open y Ua <: open y T).
      { eapply narrow_sub with (S := S); [rewrite concat_empty_r; apply HL; auto| | |].
        - rewrite concat_empty_r. apply ok_push; [apply inert_ok; auto|auto].
        - apply co_tsub_sub; auto.
        - auto. }
      rewrite concat_empty_r in HN. auto.
Qed.

Lemma co_inv_typ : forall G x T0, inert G -> co_inv G x T0 -> forall A S T, T0 = typ_rcd (dec_typ A S T) ->
  exists T', co_pt G x (typ_rcd (dec_typ A T' T')) /\ co_tsub G S T' /\ co_tsub G T' T.
Proof.
  intros G x T0 HI H. induction H; intros A0 S0 T1 E; try discriminate; inversion E; subst.
  - pose proof (co_pt_exact_typ HI H). subst. exists T1. repeat split; auto; constructor.
  - destruct (IHco_inv _ _ _ (eq_refl _)) as [T' [P [K1 K2]]].
    exists T'. split; auto. split; eapply co_ts_trans; eauto.
Qed.

Lemma co_inv_trm : forall G x T0, inert G -> co_inv G x T0 -> forall a S T, T0 = typ_rcd (dec_trm a S T) ->
  exists U T', binds x (typ_bnd U) G /\ rec_has (open x U) (dec_trm a T' T') /\ co_tsub G S T' /\ co_tsub G T' T.
Proof.
  intros G x T0 HI H. induction H; intros A0 S0 T1 E; try discriminate; inversion E; subst.
  - pose proof (co_pt_exact_trm HI H). subst.
    apply co_pt_rcd_inv in H; auto. destruct H as [U [ls [B [R RT]]]].
    exists U, T1. repeat split; auto; constructor.
  - destruct (IHco_inv _ _ _ (eq_refl _)) as [U [T' [B [R [K1 K2]]]]].
    exists U, T'. repeat split; auto; eapply co_ts_trans; eauto.
Qed.

(** closure of invertible typing under tight subtyping *)
Lemma co_inv_tsub : forall G T U, inert G -> co_tsub G T U -> forall x, co_inv G x T -> co_inv G x U.
Proof.
  intros G T U HI H. induction H; intros x0 I; auto.
  - apply co_i_top.
  - exfalso. eapply co_inv_bot; eauto.
  - eapply co_inv_and in I; eauto. destruct I; auto.
  - eapply co_inv_and in I; eauto. destruct I; auto.
  - apply co_i_and; auto.
  - eapply co_i_trm; eauto.
  - eapply co_i_typ; eauto.
  - eapply co_i_sel; eauto.
  - eapply co_inv_sel; eauto.
  - eapply co_i_all; eauto.
Qed.

(** general typing/subtyping in inert contexts is tight/invertible *)
Lemma co_gen_trm : forall G t T, G ⊢ t ∶ T -> inert G -> forall x, t = trm_var (avar_f x) -> co_inv G x T.
Proof.
  refine (co_ty_trm_ind
    (fun G t T _ => inert G -> forall x, t = trm_var (avar_f x) -> co_inv G x T)
    (fun _ _ _ _ => True)
    (fun G T U _ => inert G -> co_tsub G T U)
    (fun _ _ _ _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  all: cbv beta; try (intros; exact I); try (intros; discriminate).
  - (* var *) intros G x T b HI x0 E. inversion E; subst. apply co_i_prec. apply co_pt_var; auto.
  - (* rec_intro *) intros G x T t IH HI x0 E. inversion E; subst. apply co_i_bnd. apply IH; auto.
  - (* rec_elim *) intros G x T t IH HI x0 E. inversion E; subst.
    eapply co_inv_rec_elim; eauto.
  - (* and_intro *) intros G x T U t IH1 t0 IH2 HI x0 E. inversion E; subst.
    apply co_i_and; auto.
  - (* sub *) intros G t T U t0 IH s IH1 HI x E. subst.
    eapply co_inv_tsub; eauto.
  - intros. apply co_ts_top.
  - intros. apply co_ts_bot.
  - intros. apply co_ts_refl.
  - intros G S T U s IH1 s0 IH2 HI. eapply co_ts_trans; auto.
  - intros. apply co_ts_and11.
  - intros. apply co_ts_and12.
  - intros G S T U s IH1 s0 IH2 HI. apply co_ts_and2; auto.
  - intros G a T1 T2 U1 U2 s IH1 s0 IH2 HI. apply co_ts_fld; auto.
  - intros G A S1 T1 S2 T2 s IH1 s0 IH2 HI. apply co_ts_typ; auto.
  - (* sel2 *) intros G x A S T t IH HI.
    destruct (co_inv_typ HI (IH HI x (eq_refl _)) (eq_refl _)) as [T' [P [K1 K2]]].
    eapply co_ts_trans; [exact K1|]. eapply co_ts_sel2; eauto.
  - (* sel1 *) intros G x A S T t IH HI.
    destruct (co_inv_typ HI (IH HI x (eq_refl _)) (eq_refl _)) as [T' [P [K1 K2]]].
    eapply co_ts_trans; [|exact K2]. eapply co_ts_sel1; eauto.
  - (* all *) intros L G S1 T1 S2 T2 s IH1 s0 IH2 HI. eapply co_ts_all; eauto.
Qed.

(** ---- canonical forms for variables ---- *)
Lemma co_inv_of_typing : forall G x T, inert G -> G ⊢ trm_var (avar_f x) ∶ T -> co_inv G x T.
Proof. intros. eapply co_gen_trm; eauto. Qed.

Lemma var_all_inv : forall G x S T, inert G ->
    G ⊢ trm_var (avar_f x) ∶ typ_all S T ->
    exists S0 U0, binds x (typ_all S0 U0) G /\ G ⊢ S <: S0 /\
      exists L, forall y, y \notin L -> G & y ~ S ⊢ open y U0 <: open y T.
Proof.
  intros. eapply co_inv_all; eauto. apply co_inv_of_typing; auto.
Qed.

Lemma var_con_inv : forall G x Ts is' T, inert G ->
    G ⊢ trm_var (avar_f x) ∶ typ_con Ts is' T ->
    binds x (typ_con Ts is' T) G.
Proof.
  intros. eapply co_inv_con; eauto. apply co_inv_of_typing; auto.
Qed.

Lemma var_rcd_trm_inv : forall G x a S T, inert G ->
    G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm a S T) ->
    exists U T0, binds x (typ_bnd U) G /\ rec_has (open x U) (dec_trm a T0 T0) /\
                 G ⊢ S <: T0 /\ G ⊢ T0 <: T.
Proof.
  intros. destruct (co_inv_trm H (co_inv_of_typing H H0) (eq_refl _)) as [U [T0 [B [R [K1 K2]]]]].
  exists U, T0. repeat split; auto; apply co_tsub_sub; auto.
Qed.

(** ---- literals ---- *)
Lemma co_len_open_typs : forall Ts k u, length_s (open_rec_typs k u Ts) = length_s Ts.
Proof.
  induction Ts; intros; simpl; auto.
  unfold length_s in *; simpl in *. rewrite IHTs. auto.
Qed.

Lemma co_open_inj_avar : forall (a a' : avar) k u, u \notin fv a -> u \notin fv a' -> open_rec k u a = open_rec k u a' -> a = a'.
Proof.
  destruct a as [i|y]; destruct a' as [j|y']; simpl; intros k u H1 H2 E; auto.
  all: try (repeat (case_if in E); try discriminate; subst; auto; fail).
  - case_if in E; try discriminate. inversion E; subst. exfalso. apply H2. rewrite in_singleton. auto.
  - case_if in E; try discriminate. inversion E; subst. exfalso. apply H1. rewrite in_singleton. auto.
Qed.

Lemma co_open_inj_aux :
  (forall T k u T', u \notin fv_typ T -> u \notin fv_typ T' -> open_rec_typ k u T = open_rec_typ k u T' -> T = T') /\
  (forall Ts k u Ts', u \notin fv_typs Ts -> u \notin fv_typs Ts' -> open_rec_typs k u Ts = open_rec_typs k u Ts' -> Ts = Ts') /\
  (forall D k u D', u \notin fv_dec D -> u \notin fv_dec D' -> open_rec_dec k u D = open_rec_dec k u D' -> D = D').
Proof.
  apply typ_mutind.
  - intros k u T' _ _ E. destruct T'; simpl in E; try discriminate; auto.
  - intros k u T' _ _ E. destruct T'; simpl in E; try discriminate; auto.
  - intros D IH k u T' H1 H2 E. destruct T'; simpl in E; try discriminate. inversion E.
    f_equal. eapply IH; eauto.
  - intros T1 IH1 T2 IH2 k u T' H1 H2 E. destruct T'; simpl in E; try discriminate. inversion E.
    simpl in H1, H2. notin_split. f_equal; [eapply IH1|eapply IH2]; eauto.
  - intros a l k u T' H1 H2 E. destruct T'; simpl in E; try discriminate. inversion E.
    simpl in H1, H2. f_equal. eapply co_open_inj_avar; eauto.
  - intros T IH k u T' H1 H2 E. destruct T'; simpl in E; try discriminate. inversion E.
    f_equal. eapply IH; eauto.
  - intros T1 IH1 T2 IH2 k u T' H1 H2 E. destruct T'; simpl in E; try discriminate. inversion E.
    simpl in H1, H2. notin_split. f_equal; [eapply IH1|eapply IH2]; eauto.
  - intros Ts IHs is' T IH k u T' H1 H2 E. destruct T'; simpl in E; try discriminate. injection E as E1 E2 E3.
    simpl in H1, H2. notin_split.
    assert (Hl : length_s Ts = length_s t).
    { rewrite <- (co_len_open_typs Ts k u). rewrite E1. apply co_len_open_typs. }
    rewrite <- Hl in E3. subst. f_equal; [eapply IHs|eapply IH]; eauto.
  - intros k u T' _ _ E. destruct T'; simpl in E; try discriminate; auto.
  - intros T IH Ts IHs k u T' H1 H2 E. destruct T'; simpl in E; try discriminate. inversion E.
    simpl in H1, H2. notin_split. f_equal; [eapply IH|eapply IHs]; eauto.
  - intros l T IH1 U IH2 k u D' H1 H2 E. destruct D'; simpl in E; try discriminate. inversion E.
    simpl in H1, H2. notin_split. f_equal; [eapply IH1|eapply IH2]; eauto.
  - intros l T IH1 U IH2 k u D' H1 H2 E. destruct D'; simpl in E; try discriminate. inversion E.
    simpl in H1, H2. notin_split. f_equal; [eapply IH1|eapply IH2]; eauto.
Qed.

Lemma co_fv_open_aux :
  (forall T k u y, y \notin fv_typ T -> y <> u -> y \notin fv_typ (open_rec_typ k u T)) /\
  (forall Ts k u y, y \notin fv_typs Ts -> y <> u -> y \notin fv_typs (open_rec_typs k u Ts)) /\
  (forall D k u y, y \notin fv_dec D -> y <> u -> y \notin fv_dec (open_rec_dec k u D)).
Proof.
  apply typ_mutind; intros; simpl in *; notin_split; auto.
  - destruct a as [i|z]; simpl in *; auto. case_if; simpl; auto.
Qed.

Lemma co_fv_open_typ : forall T k u y, y \notin fv_typ T -> y <> u -> y \notin fv_typ (open_rec_typ k u T).
Proof. apply co_fv_open_aux. Qed.

Lemma co_fresh_mono : forall ys F F' n, (forall z, z \notin F -> z \notin F') -> fresh F n ys -> fresh F' n ys.
Proof.
  induction ys; intros F F' n Hm H; destruct n; simpl in *; auto.
  destruct H as [H1 H2]. split.
  - apply Hm; auto.
  - eapply IHys; [|exact H2]. intros z Hz. apply notin_union in Hz. destruct Hz as [Hz1 Hz2].
    apply notin_union. split; auto.
Qed.

Lemma co_record_dec_unopen : forall D k u, record_dec (open_rec_dec k u D) -> u \notin fv_dec D -> record_dec D.
Proof.
  intros D k u H Hu. destruct D; simpl in H, Hu; notin_split; inversion H; subst.
  - assert (t0 = t1) by (eapply (proj1 co_open_inj_aux); eauto). subst. constructor.
  - assert (t0 = t1) by (eapply (proj1 co_open_inj_aux); eauto). subst. constructor.
Qed.

Lemma co_unopen_typ : forall T' ls, record_typ T' ls -> forall T k u, u \notin fv_typ T -> open_rec_typ k u T = T' -> record_typ T ls.
Proof.
  induction 1; intros T0 k u Hu E; destruct T0; simpl in E; try discriminate.
  - inversion E; subst. simpl in Hu. apply rt_one.
    + eapply co_record_dec_unopen; eauto.
    + apply co_label_open_dec.
  - inversion E; subst. simpl in Hu. notin_split.
    destruct T0_2; simpl in *; try discriminate.
    inversion E as [E0]. inversion E0 as [[E1 E2]]. subst.
    rewrite co_label_open_dec in *.
    apply rt_cons; auto.
    + eapply IHrecord_typ; eauto.
    + eapply co_record_dec_unopen; eauto.
Qed.

Lemma co_unopen_vars : forall ys k T ls, fresh (fv_typ T) (length ys) ys ->
  record_typ (open_rec_vars k ys T) ls -> record_typ T ls.
Proof.
  induction ys; intros k T ls F R; simpl in *; auto.
  destruct F as [F1 F2].
  change (open_rec k a T) with (open_rec_typ k a T) in R.
  assert (Hr : record_typ (open_rec_typ k a T) ls).
  { eapply IHys; [|exact R]. eapply co_fresh_mono; [|exact F2].
    intros z Hz. apply notin_union in Hz. destruct Hz as [Hz1 Hz2].
    apply co_fv_open_typ; auto; rewrite notin_singleton in Hz2; auto. }
  eapply co_unopen_typ; eauto.
Qed.

Lemma co_defs_shape : forall G (ds : defs) V, G ⊢ ds ∶ V ->
  exists ls, record_typ V ls /\ forall l, labels_hasnt ds l -> l \notin ls.
Proof.
  intros G ds V H. induction H.
  - inversion H; subst.
    + exists \{label_typ A}. split.
      * apply rt_one; auto. constructor.
      * intros l Hl. unfold labels_hasnt in Hl. simpl in Hl. case_if in Hl; try discriminate.
        rewrite notin_singleton. intro; subst. apply C. auto.
    + exists \{label_trm a}. split.
      * apply rt_one; auto. constructor.
      * intros l Hl. unfold labels_hasnt in Hl. simpl in Hl. case_if in Hl; try discriminate.
        rewrite notin_singleton. intro; subst. apply C. auto.
  - destruct IHty_defs as [ls [R Hn]].
    assert (Hd : record_dec D /\ label_of D = label_of d).
    { inversion H0; subst; simpl; split; auto; constructor. }
    destruct Hd as [Hd1 Hd2].
    exists (ls \u \{label_of D}). split.
    + apply rt_cons; auto. rewrite Hd2. apply Hn. auto.
    + intros l Hl. unfold labels_hasnt in Hl. simpl in Hl. case_if in Hl; try discriminate.
      rewrite notin_union. split.
      * apply Hn. unfold labels_hasnt. auto.
      * rewrite notin_singleton. intro; subst. apply C. auto.
Qed.
Lemma co_fresh_length : forall xs L n, fresh L n xs -> length xs = n.
Proof.
  induction xs; intros L n H; destruct n; simpl in *; try contradiction; auto.
  destruct H as [H1 H2]. f_equal. eapply IHxs; eauto.
Qed.

Lemma lit_inert : forall G (l : lit) T, G ⊢ l ∶ T -> inert_typ T.
Proof.
  intros G l T H. inversion H; subst.
  - apply inert_typ_all.
  - match goal with L0 : vars |- _ => rename L0 into L end.
    destruct (var_freshes (L \u fv_typ T0) (S (length_s Ts))) as [xs Hxs].
    pose proof (@co_fresh_length _ _ _ Hxs) as Hlen.
    destruct xs as [|x ys]; simpl in Hlen; [discriminate|].
    inversion Hlen as [Hlen']. 
    pose proof (fresh_union_r1 Hxs) as F1. pose proof (fresh_union_r2 Hxs) as F2.
    rewrite <- Hlen' in F1. 
    destruct (co_defs_shape (H0 x ys Hlen' F1)) as [ls [R _]].
    apply inert_typ_con. exists ls. eapply co_unopen_vars; [|exact R]. simpl. rewrite Hlen'. exact F2.
Qed.

(* ===== Init ===== *)
From Stdlib Require Import Lia.

(** ===== Generic helpers ===== *)

Lemma in_fvv_push : forall (E : ctx) x (v : typ),
    fv_in_values fv (E & x ~ v) = fv v \u fv_in_values fv E.
Proof.
  intros. unfold fv_in_values.
  rewrite concat_def, single_def. rewrite values_def. simpl. reflexivity.
Qed.

Lemma in_snoc : forall (A : Type) y (T : A) xs (vs : list A),
    List.length xs = List.length vs -> ((xs ++ (y :: nil))%list ~* (vs ++ (T :: nil))%list) = y ~ T & (xs ~* vs).
Proof.
  intros A y T xs. induction xs; intros [|b vs] H; simpl in H; try discriminate.
  - simpl. rewrite singles_one, singles_nil, concat_empty_r. reflexivity.
  - simpl. rewrite !singles_cons. rewrite IHxs by congruence. rewrite concat_assoc. reflexivity.
Qed.

Lemma in_sing_cons : forall (A : Type) y (T : A) ys (Ts : list A),
    length ys = length Ts -> (y :: ys) ~** (T :: Ts) = y ~ T & (ys ~** Ts).
Proof.
  intros. simpl List.rev. apply in_snoc. rewrite !List.length_rev. auto.
Qed.

Lemma in_dom_ys : forall (A : Type) ys (Ts : list A),
    length ys = length Ts -> dom (ys ~** Ts) = from_list ys.
Proof.
  intros A ys. induction ys; intros [|T Ts] H; simpl in H; try discriminate.
  - simpl. rewrite singles_nil. rewrite dom_empty. rewrite from_list_nil. reflexivity.
  - rewrite in_sing_cons by (simpl; auto). rewrite dom_concat, dom_single, from_list_cons.
    rewrite IHys by congruence. reflexivity.
Qed.

Lemma in_ok_ys : forall (A : Type) ys (Ts : list A) (E : env A) n,
    fresh (dom E) n ys -> length ys = length Ts -> ok E -> ok (E & ys ~** Ts).
Proof.
  intros A ys. induction ys; intros [|T Ts] E n Hf H Hok; simpl in H; try discriminate.
  - simpl. rewrite singles_nil. rewrite concat_empty_r. auto.
  - rewrite in_sing_cons by (simpl; auto). rewrite concat_assoc.
    destruct n; simpl in Hf; try tauto. destruct Hf as [Hf1 Hf2].
    apply (IHys Ts (E & a ~ T) n).
    + rewrite dom_concat, dom_single. auto.
    + congruence.
    + apply ok_push; auto.
Qed.

Lemma in_ok_ys_x : forall (A : Type) ys (Ts : list A) (E : env A) x (v : A) n,
    fresh (dom E) (S n) (x :: ys) -> length ys = length Ts -> ok E ->
    ok (E & ys ~** Ts & x ~ v).
Proof.
  intros A ys Ts E x v n H H0 H1. simpl in H. destruct H as [H2 H3]. 
  apply ok_push.
  - eapply in_ok_ys; eauto. eapply fresh_union_r1; eauto.
  - rewrite dom_concat, in_dom_ys by auto. 
    apply notin_union_l; auto.
    apply fresh_single_notin with (n := n). eapply fresh_union_r2; eauto.
Qed.

Lemma in_fresh_notin_ys : forall L n x ys, fresh L (S n) (x :: ys) -> x \notin L /\ x \notin from_list ys /\ fresh L n ys.
Proof.
  intros. simpl in H. destruct H as [H1 H2]. refine (conj H1 (conj _ _)).
  - apply fresh_single_notin with (n := n). eapply fresh_union_r2; eauto.
  - eapply fresh_union_r1; eauto.
Qed.

Lemma in_incl_elim : forall (vs vs' : vars) x, vs \c vs' -> x \in vs -> x \in vs'.
Proof. intros. apply H. auto. Qed.

Lemma in_incl_union : forall (vs vs' : vars) x, vs \c vs' -> (vs \u \{x}) \c (vs' \u \{x}).
Proof. intros. intros z Hz. rewrite in_union in *. destruct Hz; auto. Qed.

Lemma in_in_single : forall (x : var), x \in \{x}.
Proof. intros. rewrite in_singleton. auto. Qed.

(** init_var transport *)
Lemma in_iv_map : forall D D' vs vs' x i,
    init_var D vs x i ->
    (forall j, binds x j D -> (j = committed \/ x \in vs) -> binds x j D') -> (x \in vs -> x \in vs') ->
    init_var D' vs' x i.
Proof.
  intros. induction H.
  - apply init_var_commit. apply H0; [assumption | left; reflexivity].
  - apply init_var_free; [apply H1; assumption | apply H0; [assumption | right; assumption]].
  - apply init_var_unspec; [apply H1; assumption | apply H0; [assumption | right; assumption]].
  - eapply init_var_sub; eauto.
Qed.

Lemma in_from_list_iff : forall (A : Type) (x : A) (l : list A), x \in from_list l <-> List.In x l.
Proof.
  intros. induction l; simpl.
  - rewrite from_list_nil. rewrite in_empty. split; auto.
  - rewrite from_list_cons, in_union, in_singleton, IHl. split; intros [H|H]; auto.
Qed.

Lemma in_from_list_ext : forall (A : Type) (l l' : list A),
    (forall a, List.In a l <-> List.In a l') -> from_list l = from_list l'.
Proof.
  intros. apply fset_extens; intros a Ha; apply in_from_list_iff in Ha; apply in_from_list_iff; apply H; auto.
Qed.

(** ===== Effects ===== *)
Definition in_sbe (y z : var) (e : effect) : effect := (sv y z (fst e), snd e).

Lemma in_eff_sb : forall (t : trm) e, ⊢e t ∶ e -> forall y z, ⊢e sb_trm y z t ∶ List.map (in_sbe y z) e.
Proof.
  intros t e H. induction H; intros y0 z0; simpl.
  - apply eff_ignore.
  - apply eff_fld_asn.
  - rewrite List.map_app. apply eff_let with (L := L \u \{ y0}).
    + apply IHeff_trm.
    + intros x Hx. apply notin_union in Hx. destruct Hx as [Hx1 Hx2].
      pose proof (H1 x Hx1 y0 z0) as H2. rewrite sb_open_trm in H2.
      rewrite sv_fresh in H2; auto.
  - apply eff_llit with (L := L \u \{ y0}).
    intros x Hx. apply notin_union in Hx. destruct Hx as [Hx1 Hx2].
    pose proof (H0 x Hx1 y0 z0) as H2. rewrite sb_open_trm in H2.
    rewrite sv_fresh in H2; auto.
Qed.

Lemma in_map_sbe_fresh : forall y z (e : effects),
    (forall a, List.In a e -> fst a <> y) -> List.map (in_sbe y z) e = e.
Proof.
  intros. induction e; simpl; auto.
  rewrite IHe.
  - destruct a as [a1 a2]. unfold in_sbe. simpl. rewrite sv_neq; auto.
    apply (H (a1, a2)). simpl. auto.
  - intros. apply H. simpl. auto.
Qed.

Lemma eff_inst : forall L (u : trm) e x,
    (forall y, y \notin L -> ⊢e open y u ∶ e) -> ⊢e open x u ∶ e.
Proof.
  intros L u e x H.
  destruct (var_fresh (L \u fvt_trm u \u from_list (List.map fst e))) as [y Hy].
  notin_split.
  pose proof (in_eff_sb (H y ltac:(auto)) y x) as Hs.
  rewrite in_map_sbe_fresh in Hs.
  - rewrite <- sb_intro_trm in Hs; auto.
  - intros a Ha Heq. apply H2. apply in_from_list_iff.
    apply List.in_map_iff. exists a. split; auto.
Qed.

Lemma in_def_eff_iff : forall x ds a,
    List.In a (def_eff x ds) <-> exists l, a = (x, l) /\ List.In (def_trm l) ds.
Proof.
  intros x ds. induction ds as [|d ds IHds]; intros a; simpl.
  - split; [tauto | intros [l [_ H]]; auto].
  - destruct d as [A T | l].
    + rewrite IHds. split.
      * intros [l [H1 H2]]. exists l. split; [exact H1 | simpl; auto].
      * intros [l [H1 H2]]. exists l. split; [exact H1 |]. simpl in H2. destruct H2 as [H2 | H2]; [discriminate | exact H2].
    + split.
      * intros [H | H].
        -- subst. exists l. split; [reflexivity | simpl; auto].
        -- apply IHds in H. destruct H as [l' [H1 H2]]. exists l'; split; [exact H1 | simpl; auto].
      * intros [l' [H1 H2]]. simpl in H2. destruct H2 as [H2 | H2].
        -- inversion H2; subst. left. auto.
        -- right. apply IHds. exists l'. auto.
Qed.

Lemma in_map_sv : forall a b (l : list var), ~ List.In a l -> List.map (sv a b) l = l.
Proof.
  intros. induction l; simpl; auto.
  rewrite IHl; [|intro; apply H; simpl; auto].
  rewrite sv_neq; auto. intro; apply H; simpl; auto.
Qed.

Lemma in_ren_step : forall pre a b post (t : trm) k e,
    ~ List.In a pre -> ~ List.In a post -> a \notin fvt_trm t ->
    ⊢e open_rec_vars k (pre ++ a :: post)%list t ∶ e ->
    ⊢e open_rec_vars k (pre ++ b :: post)%list t ∶ List.map (in_sbe a b) e.
Proof.
  intros. pose proof (in_eff_sb H2 a b) as Hs.
  rewrite sb_open_vars_trm, sb_fresh_trm in Hs by auto.
  rewrite List.map_app in Hs. simpl in Hs. rewrite sv_eq in Hs.
  rewrite in_map_sv in Hs by auto. rewrite in_map_sv in Hs by auto. auto.
Qed.

Lemma in_ren_iter : forall cs ds' pre k (t : trm) e,
    length cs = length ds' -> List.NoDup cs ->
    (forall c, List.In c cs -> ~ List.In c pre /\ c \notin fvt_trm t /\ ~ List.In c ds') ->
    (forall a, List.In a e -> ~ List.In (fst a) cs) ->
    ⊢e open_rec_vars k (pre ++ cs)%list t ∶ e ->
    ⊢e open_rec_vars k (pre ++ ds')%list t ∶ e.
Proof.
  induction cs as [|c cs IH]; intros [|d ds0] pre k t e Hl Hnd Hc He Ht; simpl in Hl; try discriminate.
  - auto.
  - inversion Hnd; subst.
    destruct (Hc c (or_introl eq_refl)) as [Hc1 [Hc2 Hc3]].
    pose proof (@in_ren_step pre c d cs t k e Hc1 H1 Hc2 Ht) as Hs.
    rewrite in_map_sbe_fresh in Hs.
    + pose proof (IH ds0 (pre ++ d :: nil)%list k t e) as IH'.
      assert (E : ((pre ++ d :: nil) ++ ds0)%list = (pre ++ d :: ds0)%list) by (rewrite <- List.app_assoc; reflexivity). rewrite E in IH'. assert (E2 : ((pre ++ d :: nil) ++ cs)%list = (pre ++ d :: cs)%list) by (rewrite <- List.app_assoc; reflexivity). rewrite E2 in IH'.
      refine (IH' _ H2 _ _ Hs).
      * injection Hl; auto.
      * intros c' Hc'. destruct (Hc c' (or_intror Hc')) as [A [B C]].
        split; [|split; auto].
        -- intro Hin. apply List.in_app_or in Hin. destruct Hin as [Hin|Hin]; [tauto|].
           simpl in Hin. destruct Hin as [Hin|Hin]; [apply C; left; auto | auto].
        -- intro; apply C; right; auto.
      * intros a Ha Hin. apply (He a Ha). right. auto.
    + intros a Ha Heq. apply (He a Ha). left. auto.
Qed.

Lemma in_fresh_nodup : forall L n xs, fresh L n xs -> List.NoDup xs.
Proof.
  intros L n xs. revert L n. induction xs as [|x xs IH]; intros L n H; simpl in H.
  - constructor.
  - destruct n; try tauto. destruct H as [H1 H2]. constructor.
    + intro Hin. apply in_from_list_iff in Hin.
      assert (Hn : x \notin from_list xs) by (apply fresh_single_notin with (n := n); eapply fresh_union_r2; eauto). apply Hn; exact Hin.
    + eapply IH. eauto.
Qed.

Lemma in_fresh_notin : forall L n xs, fresh L n xs -> forall c, List.In c xs -> c \notin L.
Proof.
  intros L n xs. revert L n. induction xs as [|x xs IH]; intros L n H c Hc; simpl in H.
  - inversion Hc.
  - destruct n; try tauto. destruct H as [H1 H2]. destruct Hc as [Hc|Hc].
    + subst; auto.
    + apply IH with (c := c) in H2; auto.
Qed.

Lemma in_len_eq : forall (A : Type) (l1 : list A), LibList.length l1 = List.length l1.
Proof. intros. induction l1.
 - rewrite LibList.length_nil. reflexivity.
 - rewrite LibList.length_cons. simpl. auto. Qed.

Lemma has_effs_con_inst : forall L Ts (ds : defs) (t : trm),
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
                  has_effs (open_vars (x :: ys) t) (def_eff x ds)) ->
    forall x' ys', length ys' = length_s Ts -> x' \notin from_list ys' ->
                   has_effs (open_vars (x' :: ys') t) (def_eff x' ds).
Proof.
  intros L Ts ds t H x' ys' Hl Hx'.
  destruct (var_freshes (L \u \{x'} \u from_list ys' \u fvt_trm t) (S (length ys'))) as [xs Hf].
  destruct xs as [|x'' ys'']; [simpl in Hf; tauto|].
  assert (Hlen : length ys'' = length ys').
  { apply fresh_length in Hf. rewrite in_len_eq in Hf. simpl in Hf. congruence. }
  assert (Hf1 : fresh L (S (length ys'')) (x'' :: ys'')).
  { apply fresh_resize with (n := S (length ys')); [|congruence].
    eapply fresh_union_r1. eapply fresh_union_r1. eapply fresh_union_r1. eauto. }
  destruct (H x'' ys'' ltac:(rewrite Hlen; exact Hl) Hf1) as [e [He1 He2]].
  pose proof (@in_fresh_nodup _ _ _ Hf) as Hnd. inversion Hnd; subst.
  destruct (@in_fresh_notin_ys _ _ _ _ Hf) as [Hn1 [Hn2 Hn3]].
  notin_split.
  assert (Hmem : forall a, List.In a e -> a = (x'', snd a) /\ List.In (def_trm (snd a)) ds).
  { intros a Ha. assert (Hm : a \in from_list (def_eff x'' ds)).
    { rewrite He2. apply in_from_list_iff. auto. }
    apply in_from_list_iff in Hm. apply in_def_eff_iff in Hm. destruct Hm as [l [Hl1 Hl2]].
    subst. simpl. auto. }
  pose proof (@in_ren_step nil x'' x' ys'' t 0 e) as Hs.
  assert (Hfn : forall c, List.In c ys'' -> c \notin (L \u \{ x'} \u from_list ys' \u fvt_trm t)).
  { apply in_fresh_notin with (n := length ys'); auto. }
  assert (Hcc : forall c, List.In c ys'' -> c <> x' /\ c \notin from_list ys' /\ c \notin fvt_trm t).
  { intros c Hc. pose proof (Hfn c Hc) as Hq.
    destruct (notin_union_r Hq) as [Hq1 Hq']. destruct (notin_union_r Hq') as [Hq2 Hq''].
    destruct (notin_union_r Hq'') as [Hq3 Hq4]. apply notin_singleton in Hq2. auto. }
  assert (Hs' : ⊢e open_rec_vars 0 (x' :: ys'') t ∶ List.map (in_sbe x'' x') e).
  { apply (Hs (fun f => f) H2 H5). exact He1. }
  assert (Hit := @in_ren_iter ys'' ys' (x' :: nil)%list 0 t (List.map (in_sbe x'' x') e) 
                   ltac:(congruence) H3).
  exists (List.map (in_sbe x'' x') e). split.
  - apply Hit.
    + intros c Hc. destruct (Hcc c Hc) as [A [B C]]. split; [|split; auto].
      * intro Hin. destruct Hin as [Hin|Hin]; [|auto]. apply A. auto.
      * intro Hin. apply B. apply in_from_list_iff. auto.
    + intros a Ha Hin. apply List.in_map_iff in Ha. destruct Ha as [b [Hb1 Hb2]].
      subst a. destruct (Hmem b Hb2) as [Hb3 Hb4]. unfold in_sbe in Hin. 
      rewrite Hb3 in Hin. simpl in Hin. rewrite sv_eq in Hin.
      destruct (Hcc x' Hin) as [A _]. apply A. auto.
    + exact Hs'.
  - apply in_from_list_ext. intros a. split.
    + intro Ha. apply in_def_eff_iff in Ha. destruct Ha as [l [Hl1 Hl2]]. subst a.
      apply List.in_map_iff. exists (x'', l). split.
      * unfold in_sbe. simpl. rewrite sv_eq. auto.
      * apply in_from_list_iff. rewrite <- He2. apply in_from_list_iff.
        apply in_def_eff_iff. exists l. auto.
    + intro Ha. apply List.in_map_iff in Ha. destruct Ha as [b [Hb1 Hb2]]. subst a.
      destruct (Hmem b Hb2) as [Hb3 Hb4]. apply in_def_eff_iff. exists (snd b). split; auto.
      unfold in_sbe. rewrite Hb3 at 1. simpl. rewrite sv_eq. auto.
Qed.


Definition dfresh (D2 D : init_ctx) : Prop := forall x, x \in dom D2 -> x # D.

Scheme in_wc_ind := Induction for well_committed Sort Prop
  with in_wca_ind := Induction for well_committed_avars Sort Prop
  with in_wcl_ind := Induction for well_committed_lit Sort Prop
  with in_wi_ind := Induction for well_init Sort Prop
  with in_wis_ind := Induction for well_inits Sort Prop.
Combined Scheme in_mutind from in_wc_ind, in_wca_ind, in_wcl_ind, in_wi_ind, in_wis_ind.

Lemma in_binds_weakD : forall (D1 D2 D3 : init_ctx) x v,
    binds x v (D1 & D3) -> dfresh D2 (D1 & D3) -> binds x v (D1 & D2 & D3).
Proof.
  intros. pose proof H as H00. apply binds_concat_inv in H. destruct H as [H | [H1 H2]].
  - apply binds_concat_right. auto.
  - apply binds_concat_left; auto.
    assert (x # D2).
    { intro Hx. apply H0 in Hx. exact (binds_fresh_inv H00 Hx). }
    apply binds_concat_left; auto.
Qed.

Lemma in_dfresh_ext : forall (D2 D E : init_ctx),
    dfresh D2 D -> (forall w, w \in dom D2 -> w # E) -> dfresh D2 (D & E).
Proof.
  intros. intros w Hw. rewrite dom_concat. apply notin_union_l; auto.
Qed.

Lemma in_dfresh_push : forall (D2 D : init_ctx) x i,
    dfresh D2 D -> x # D2 -> dfresh D2 (D & x ~ i).
Proof.
  intros. apply in_dfresh_ext; auto. intros w Hw. rewrite dom_single. rewrite notin_singleton.
  intro; subst. auto.
Qed.

Lemma in_dfresh_ys : forall (D2 D : init_ctx) x ys is',
    dfresh D2 D -> x # D2 -> (forall y, y \in from_list ys -> y # D2) -> length ys = length is' ->
    dfresh D2 (D & ys ~** is' & x ~ free).
Proof.
  intros. apply in_dfresh_push; auto. apply in_dfresh_ext; auto.
  intros w Hw. rewrite in_dom_ys by auto. intro Hin. apply (H1 w Hin). auto.
Qed.

Ltac in_assoc := rewrite ?concat_assoc in *.

Lemma in_weaken_all :
  (forall G D (t : trm), G ⸴ D ⊢c t ->
    forall G1 G3 D1 D3 G2 D2, G = G1 & G3 -> D = D1 & D3 -> ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⊢c t) /\
  (forall G D (avs : avars), G ⸴ D ⊢c avs ->
    forall G1 G3 D1 D3 G2 D2, G = G1 & G3 -> D = D1 & D3 -> ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⊢c avs) /\
  (forall G D (l : lit), G ⸴ D ⊢c l ->
    forall G1 G3 D1 D3 G2 D2, G = G1 & G3 -> D = D1 & D3 -> ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⊢c l) /\
  (forall G D vs (t : trm) i, G ⸴ D ⸴ vs ⊢i t ∶ i ->
    forall G1 G3 D1 D3 G2 D2 vs', G = G1 & G3 -> D = D1 & D3 -> ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) -> vs \c vs' ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⸴ vs' ⊢i t ∶ i) /\
  (forall G D vs (avs : avars) is', G ⸴ D ⸴ vs ⊢i avs :: is' ->
    forall G1 G3 D1 D3 G2 D2 vs', G = G1 & G3 -> D = D1 & D3 -> ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) -> vs \c vs' ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⸴ vs' ⊢i avs :: is').
Proof.
  apply in_mutind; intros.
  - (* commit_var *)
    subst. apply commit_var. apply in_binds_weakD; auto.
  - subst. eapply commit_all_elim; eauto.
  - subst. eapply commit_new; [eapply H; eauto | apply weaken_trm; eauto | eauto | eapply H0; eauto].
  - subst. eapply commit_rcd_elim; eauto.
  - subst. eapply commit_fld_asn; eauto.
  - (* let *)
    subst. apply commit_let with (L := L \u dom (G1 & G2 & G3) \u dom D2).
    + eapply H; eauto.
    + intros x Hx. notin_split.
      assert (Hxd : x # D2) by auto.
      assert (Hxg : x # (G1 & G2 & G3)) by auto.
      specialize (H0 x ltac:(auto) G1 (G3 & x ~ T) D1 (D3 & x ~ committed) G2 D2).
      in_assoc. apply H0; auto using ok_push, in_dfresh_push, in_incl_union.
  - (* llit *)
    subst. apply commit_llit with (L := L \u dom (G1 & G2 & G3) \u dom D2).
    + eapply H; eauto.
    + intros x Hx. notin_split.
      assert (Hxd : x # D2) by auto.
      assert (Hxg : x # (G1 & G2 & G3)) by auto.
      specialize (H0 x ltac:(auto) G1 (G3 & x ~ T) D1 (D3 & x ~ committed) G2 D2).
      in_assoc. apply H0; auto using ok_push, in_dfresh_push, in_incl_union.
  - apply committed_nil.
  - subst. apply committed_cons; eauto.
  - (* fun *)
    subst. apply commit_all_intro with (L := L \u dom (G1 & G2 & G3) \u dom D2).
    intros x Hx. notin_split.
    assert (Hxd : x # D2) by auto.
    assert (Hxg : x # (G1 & G2 & G3)) by auto.
    specialize (H x ltac:(auto) G1 (G3 & x ~ T) D1 (D3 & x ~ committed) G2 D2).
    in_assoc. apply H; auto using ok_push, in_dfresh_push.
  - (* con *)
    subst. apply commit_con_intro with (L := L \u (dom (G1 & G2 & G3) \u dom D2)) (i := i); [exact e | | ].
    + intros x ys Hl Hf. exact (h x ys Hl (fresh_union_r1 Hf)).
    + intros x ys Hl Hf.
      assert (Hf1 : fresh (dom (G1 & G2 & G3)) (S (length ys)) (x :: ys))
        by (eapply fresh_union_r1; eapply fresh_union_r2; eauto).
      assert (Hf2 : fresh (dom D2) (S (length ys)) (x :: ys))
        by (eapply fresh_union_r2; eapply fresh_union_r2; eauto).
      assert (Hf0 : fresh L (S (length ys)) (x :: ys)) by (eapply fresh_union_r1; eauto).
      destruct (in_fresh_notin_ys Hf2) as [Hd1 [Hd2 Hd3]].
      pose proof (H x ys Hl Hf0 G1 (G3 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)
                    D1 (D3 & ys ~** is' & x ~ free) G2 D2 (from_list ys \u \{ x})) as H1.
      in_assoc. refine (H1 eq_refl eq_refl _ _ _).
      * in_assoc. apply in_ok_ys_x with (n := length ys); auto.
      * apply in_dfresh_ys; auto.
        -- intros y Hy. apply in_from_list_iff in Hy. 
           exact (@in_fresh_notin _ _ _ Hd3 y Hy).
        -- rewrite Hl. symmetry. exact e.
      * intros w Hw. exact Hw.
  - (* init var *)
    subst. apply init_var_binds. refine (in_iv_map i0 _ _); [intros j Hj _; apply in_binds_weakD; auto | intros Hx; eapply in_incl_elim; eauto].
  - subst. apply init_commit. eapply H; eauto.
  - subst. eapply init_new_free; [eapply H | apply weaken_trm | eapply H0]; eauto.
  - subst. eapply init_fld_asn_ac; eauto.
  - subst. eapply init_fld_asn_ff; eauto.
  - (* init let *)
    subst. apply init_let with (L := L \u dom (G1 & G2 & G3) \u dom D2) (i := i).
    + eapply H; eauto.
    + intros x Hx. notin_split.
      assert (Hxd : x # D2) by auto.
      assert (Hxg : x # (G1 & G2 & G3)) by auto.
      specialize (H0 x ltac:(auto) G1 (G3 & x ~ T) D1 (D3 & x ~ i) G2 D2 (vs' \u \{ x})).
      in_assoc. apply H0; auto using ok_push, in_dfresh_push, in_incl_union.
  - subst. apply init_llit with (L := L \u dom (G1 & G2 & G3) \u dom D2).
    + eapply H; eauto.
    + intros x Hx. notin_split.
      assert (Hxd : x # D2) by auto.
      assert (Hxg : x # (G1 & G2 & G3)) by auto.
      specialize (H0 x ltac:(auto) G1 (G3 & x ~ T) D1 (D3 & x ~ committed) G2 D2 vs').
      in_assoc. apply H0; auto using ok_push, in_dfresh_push, in_incl_union.
  - apply well_inits_nil.
  - subst. eapply well_inits_cons; eauto.
Qed.

(** ===== Monotonicity ===== *)
Definition delta_mono (vs : vars) (D D' : init_ctx) : Prop :=
  (forall x, binds x committed D -> binds x committed D') /\
  (forall x i, x \in vs -> binds x i D -> binds x i D').

Lemma in_comm_ext : forall (D D' E : init_ctx),
    (forall x, binds x committed D -> binds x committed D') ->
    (forall x, binds x committed (D & E) -> binds x committed (D' & E)).
Proof.
  intros. apply binds_concat_inv in H0. destruct H0 as [H0 | [H1 H2]].
  - apply binds_concat_right; auto.
  - apply binds_concat_left; auto.
Qed.

Lemma in_dm_ext : forall vs0 vs W (D D' E : init_ctx),
    (forall x, binds x committed D -> binds x committed D') ->
    (forall x i, x \in vs -> binds x i D -> binds x i D') ->
    (forall w, w \in W -> w \in dom E) ->
    vs0 \c (vs \u W) ->
    delta_mono vs0 (D & E) (D' & E).
Proof.
  intros. split.
  - apply in_comm_ext; auto.
  - intros x i Hx Hb. apply H2 in Hx. rewrite in_union in Hx.
    apply binds_concat_inv in Hb. destruct Hb as [Hb | [Hn Hb]].
    + apply binds_concat_right; auto.
    + destruct Hx as [Hx | Hx].
      * apply binds_concat_left; auto.
      * apply H1 in Hx. exfalso. apply Hn. exact Hx.
Qed.

Lemma in_mono_all :
  (forall G D (t : trm), G ⸴ D ⊢c t ->
    forall D', (forall x, binds x committed D -> binds x committed D') -> G ⸴ D' ⊢c t) /\
  (forall G D (avs : avars), G ⸴ D ⊢c avs ->
    forall D', (forall x, binds x committed D -> binds x committed D') -> G ⸴ D' ⊢c avs) /\
  (forall G D (l : lit), G ⸴ D ⊢c l ->
    forall D', (forall x, binds x committed D -> binds x committed D') -> G ⸴ D' ⊢c l) /\
  (forall G D vs (t : trm) i, G ⸴ D ⸴ vs ⊢i t ∶ i ->
    forall D', delta_mono vs D D' -> G ⸴ D' ⸴ vs ⊢i t ∶ i) /\
  (forall G D vs (avs : avars) is', G ⸴ D ⸴ vs ⊢i avs :: is' ->
    forall D', delta_mono vs D D' -> G ⸴ D' ⸴ vs ⊢i avs :: is').
Proof.
  apply in_mutind; intros.
  - apply commit_var. auto.
  - eapply commit_all_elim; eauto.
  - eapply commit_new; eauto.
  - eapply commit_rcd_elim; eauto.
  - eapply commit_fld_asn; eauto.
  - apply commit_let with (L := L); [eapply H; eauto |].
    intros x Hx. apply H0; auto. apply (in_comm_ext (E := x ~ committed)); auto.
  - apply commit_llit with (L := L); [eapply H; eauto |].
    intros x Hx. apply H0; auto. apply (in_comm_ext (E := x ~ committed)); auto.
  - apply committed_nil.
  - apply committed_cons; eauto.
  - apply commit_all_intro with (L := L).
    intros x Hx. apply H; auto. apply (in_comm_ext (E := x ~ committed)); auto.
  - apply commit_con_intro with (L := L) (i := i); [exact e | exact h | ].
    intros x ys Hl Hf. apply (H x ys Hl Hf (D' & ys ~** is' & x ~ free)).
    rewrite <- (concat_assoc Delta), <- (concat_assoc D'). eapply in_dm_ext with (vs := \{}) (W := from_list ys \u \{ x}) (D := Delta) (D' := D') (E := ys ~** is' & x ~ free); [auto | | |].
    + intros x0 j0 Hin. rewrite in_empty in Hin. contradiction.
    + intros w Hw. rewrite dom_concat, dom_single, in_union, in_singleton, in_dom_ys by (rewrite Hl; symmetry; exact e).
      rewrite in_union, in_singleton in Hw. exact Hw.
    + intros w Hw. rewrite in_union. right. exact Hw.
  - apply init_var_binds. destruct H as [H1 H2]. eapply in_iv_map; [eassumption | | intros; assumption]. intros j Hj Hc. destruct Hc as [Hc|Hc]; [subst; apply H1; auto | apply H2; auto].
  - apply init_commit. eapply H; eauto. destruct H0. auto.
  - eapply init_new_free; eauto. destruct H1. eapply H; eauto.
  - eapply init_fld_asn_ac; eauto.
  - eapply init_fld_asn_ff; eauto.
  - destruct H1 as [Ha Hb].
    apply init_let with (L := L) (i := i); [eapply H; split; eauto |].
    intros x Hx. apply H0; auto.
    eapply in_dm_ext with (vs := vs) (W := \{ x}) (E := x ~ i);
      [exact Ha | exact Hb | intros w Hw; rewrite dom_single; exact Hw | intros w Hw; exact Hw].
  - destruct H1 as [Ha Hb].
    apply init_llit with (L := L); [eapply H; eauto |].
    intros x Hx. apply H0; auto.
    eapply in_dm_ext with (vs := vs) (W := \{ x}) (E := x ~ committed);
      [exact Ha | exact Hb | intros w Hw; rewrite dom_single; exact Hw | intros w Hw; rewrite in_union; left; exact Hw].
  - apply well_inits_nil.
  - eapply well_inits_cons; eauto.
Qed.


(** ===== Substitution machinery ===== *)
Definition in_HC (y z : var) (i0 : init_typ) (D1 D2 : init_ctx) : Prop :=
  forall w, binds w committed (D1 & y ~ i0 & D2) -> binds (sv y z w) committed (D1 & D2).

Definition in_SIM (y z : var) (i0 : init_typ) (D1 D2 : init_ctx) (vs vs' : vars) : Prop :=
  forall j, init_var (D1 & y ~ i0 & D2) vs y j -> init_var (D1 & D2) vs' z j.

Lemma in_binds_remove : forall (D1 D2 : init_ctx) y i0 w v,
    binds w v (D1 & y ~ i0 & D2) -> w <> y -> binds w v (D1 & D2).
Proof.
  intros. apply binds_concat_inv in H. destruct H as [H | [H1 H2]].
  - apply binds_concat_right; auto.
  - apply binds_push_inv in H2. destruct H2 as [[? ?] | [? ?]]; [congruence|].
    apply binds_concat_left; auto.
Qed.

Lemma in_hc_ext : forall y z i0 (D1 D2 E : init_ctx),
    in_HC y z i0 D1 D2 -> y # E -> z # E -> in_HC y z i0 D1 (D2 & E).
Proof.
  intros. intros w Hw. rewrite concat_assoc in Hw. rewrite concat_assoc.
  apply binds_concat_inv in Hw. destruct Hw as [Hw | [Hw1 Hw2]].
  - assert (w <> y).
    { intro; subst. apply binds_fresh_inv in Hw; auto. }
    rewrite sv_neq by auto. apply binds_concat_right; auto.
  - apply H in Hw2. apply binds_concat_left; [exact Hw2 |].
    unfold sv. case_if; auto.
Qed.

Lemma in_iv_pop : forall (D E : init_ctx) vs W y j,
    init_var (D & E) (vs \u W) y j -> y # E -> y \notin W -> init_var D vs y j.
Proof.
  intros. remember (D & E) as DE. remember (vs \u W) as VS.
  induction H; subst.
  - apply init_var_commit. eapply binds_concat_left_inv; eauto.
  - apply init_var_free.
    + rewrite in_union in H. destruct H; auto. contradiction.
    + eapply binds_concat_left_inv; eauto.
  - apply init_var_unspec.
    + rewrite in_union in H. destruct H; auto. contradiction.
    + eapply binds_concat_left_inv; eauto.
  - eapply init_var_sub; eauto.
Qed.

Lemma in_iv_push : forall (D E : init_ctx) vs W z j,
    init_var D vs z j -> z # E -> init_var (D & E) (vs \u W) z j.
Proof.
  intros. eapply in_iv_map; [exact H | intros j0 Hb _; apply binds_concat_left; auto | intros Hz; rewrite in_union; auto].
Qed.

Lemma in_sim_ext : forall y z i0 (D1 D2 E : init_ctx) vs vs' W,
    in_SIM y z i0 D1 D2 vs vs' -> y # E -> z # E -> y \notin W ->
    in_SIM y z i0 D1 (D2 & E) (vs \u W) (vs' \u W).
Proof.
  intros. intros j Hj. rewrite concat_assoc in Hj. rewrite concat_assoc.
  apply in_iv_pop in Hj; auto.
  apply H in Hj. apply in_iv_push; auto.
Qed.

Lemma in_sim_gen : forall y z i0 (D1 D2 : init_ctx) vs vs' w j,
    in_SIM y z i0 D1 D2 vs vs' -> vs \c (vs' \u \{ y}) ->
    init_var (D1 & y ~ i0 & D2) vs w j -> init_var (D1 & D2) vs' (sv y z w) j.
Proof.
  intros. destruct (classic (w = y)).
  - subst. rewrite sv_eq. apply H; auto.
  - rewrite sv_neq by auto. eapply in_iv_map; eauto.
    + intros. eapply in_binds_remove; eauto.
    + intros Hw. apply H0 in Hw. rewrite in_union in Hw. destruct Hw; auto.
      rewrite in_singleton in H3. contradiction.
Qed.

Lemma in_iv_comm : forall (D : init_ctx) vs z, init_var D vs z committed -> binds z committed D.
Proof.
  intros. remember committed as c. induction H; try discriminate; auto.
  inversion H0; subst; try discriminate; auto.
Qed.

Lemma in_hc_of_sim : forall y z i0 (D1 D2 : init_ctx) vs vs',
    in_SIM y z i0 D1 D2 vs vs' -> vs \c (vs' \u \{ y}) -> in_HC y z i0 D1 D2.
Proof.
  intros. intros w Hw.
  eapply in_iv_comm. eapply in_sim_gen with (vs := vs) (vs' := vs'); [eauto | eauto | apply init_var_commit; auto].
Qed.

Lemma in_iv_notin : forall (D : init_ctx) vs y j,
    init_var D vs y j -> y \notin vs -> binds y committed D /\ (j = committed \/ j = unspecified).
Proof.
  intros. induction H.
  - split; auto.
  - exfalso. auto.
  - exfalso. auto.
  - destruct IHinit_var as [A B]; auto. split; auto.
    inversion H1; subst; auto.
Qed.

Lemma in_sim_of_hc : forall y z i0 (D1 D2 : init_ctx) vs,
    in_HC y z i0 D1 D2 -> y \notin vs -> in_SIM y z i0 D1 D2 vs vs.
Proof.
  intros. intros j Hj. apply in_iv_notin in Hj; auto. destruct Hj as [Hj1 Hj2].
  apply H in Hj1. rewrite sv_eq in Hj1.
  destruct Hj2; subst.
  - apply init_var_commit; auto.
  - eapply init_var_sub; [apply init_var_commit; eauto | apply init_sub_comm_unspec].
Qed.

Lemma in_sb_ctx_ys : forall y z (ys : list var) (Ts : list typ),
    length ys = length Ts -> sb_ctx y z (ys ~** Ts) = ys ~** (List.map (sb_typ y z) Ts).
Proof.
  intros y z ys. induction ys as [|a ys IH]; intros [|T Ts] H; simpl in H; try discriminate.
  - simpl. rewrite singles_nil. unfold sb_ctx. rewrite map_empty. reflexivity.
  - simpl List.map. rewrite !in_sing_cons by (rewrite ?List.length_map; congruence).
    rewrite sb_ctx_concat. unfold sb_ctx at 1. rewrite map_single. fold (sb_ctx y z (ys ~** Ts)). rewrite IH by congruence. reflexivity.
Qed.

Lemma in_to_list_sb : forall y z Ts, List.map (sb_typ y z) (to_list Ts) = to_list (sb_typs y z Ts).
Proof.
  intros. induction Ts; simpl; auto. f_equal. exact IHTs.
Qed.

Lemma in_def_eff_sb : forall y z x ds, def_eff x (sb_defs y z ds) = def_eff x ds.
Proof.
  intros. induction ds as [|d ds IH]; simpl; auto.
  unfold sb_defs in *. simpl. destruct d; simpl; auto. rewrite IH. reflexivity.
Qed.

Lemma in_dom_y : forall (G1 : ctx) y S G2, y \in dom (G1 & y ~ S & G2).
Proof.
  intros. rewrite dom_concat, dom_concat, dom_single, !in_union, in_singleton. auto.
Qed.

Lemma in_fresh_binder : forall (G1 : ctx) y S G2 z x,
    x # (G1 & y ~ S & G2) -> x \notin \{ z} -> x <> y /\ x <> z.
Proof.
  intros. split.
  - intro; subst. apply H. apply in_dom_y.
  - intro; subst. apply H0. apply in_in_single.
Qed.

Lemma in_notin_single : forall (x y : var) (A : Type) (v : A), x <> y -> x # (y ~ v).
Proof. intros. rewrite dom_single. rewrite notin_singleton. auto. Qed.

Lemma in_has_effs_sb : forall y z x ys (t : trm) ds,
    ~ List.In y (x :: ys) ->
    has_effs (open_vars (x :: ys) t) (def_eff x ds) ->
    has_effs (open_vars (x :: ys) (sb_trm y z t)) (def_eff x (sb_defs y z ds)).
Proof.
  intros. destruct H0 as [e [He1 He2]].
  pose proof (in_eff_sb He1 y z) as Hs.
  rewrite sb_open_vars_trm, in_map_sv in Hs by auto.
  exists (List.map (in_sbe y z) e). split; auto.
  rewrite in_def_eff_sb. rewrite in_map_sbe_fresh.
  - exact He2.
  - intros a Ha Heq. assert (Hm : a \in from_list (def_eff x ds)).
    { rewrite He2. apply in_from_list_iff. auto. }
    apply in_from_list_iff in Hm. apply in_def_eff_iff in Hm. destruct Hm as [l [Hl1 Hl2]].
    subst a. simpl in Heq. subst. apply H. left. reflexivity.
Qed.

Lemma in_sim_ext0 : forall y z i0 (D1 D2 E : init_ctx) vs vs',
    in_SIM y z i0 D1 D2 vs vs' -> y # E -> z # E ->
    in_SIM y z i0 D1 (D2 & E) vs vs'.
Proof.
  intros. pose proof (@in_sim_ext y z i0 D1 D2 E vs vs' \{} H H0 H1 (notin_empty (x := y))) as H2.
  rewrite !union_empty_r in H2. auto.
Qed.


Lemma in_L3 : forall (L A B : vars) x, x \notin L \u (A \u B) -> x \notin L /\ x \notin A /\ x \notin B.
Proof.
  intros. destruct (notin_union_r H) as [H1 H2]. destruct (notin_union_r H2) as [H3 H4]. auto.
Qed.

Ltac in_hc_tac :=
  match goal with H : in_HC _ _ _ _ _ |- _ => apply H end.

Lemma in_notinE : forall (ys : list var) (is' : inits) x y,
    length ys = length is' -> ~ List.In y (x :: ys) ->
    y # (ys ~** is' & x ~ free) /\ y \notin (from_list ys \u \{ x}).
Proof.
  intros. assert (Hyx : y <> x /\ y \notin from_list ys).
  { split; [intro; apply H0; left; auto | intro Hin; apply H0; right; apply in_from_list_iff; auto]. }
  destruct Hyx as [A B].
  assert (C : y \notin (from_list ys \u \{ x})).
  { apply notin_union_l; [exact B | apply notin_singleton; exact A]. }
  split; [| exact C].
  rewrite dom_concat, dom_single, in_dom_ys by auto.
  exact C.
Qed.

Lemma in_incl_union2 : forall (vs vs' : vars) x y,
    vs \c (vs' \u \{ y}) -> (vs \u \{ x}) \c ((vs' \u \{ x}) \u \{ y}).
Proof.
  intros. intros w Hw. rewrite in_union in Hw. destruct Hw as [Hw | Hw].
  - apply H in Hw. rewrite in_union in Hw. destruct Hw as [Hw | Hw]; rewrite !in_union; auto.
  - rewrite !in_union. auto.
Qed.

Ltac in_bind_hc := apply in_hc_ext; [assumption | apply in_notin_single; congruence | apply in_notin_single; congruence].

Lemma in_subst_all : forall (G1 : ctx) y S i0 (D1 : init_ctx) z,
  (forall G2 (t : trm) T, G1 & y ~ S & G2 ⊢ t ∶ T -> ok (G1 & y ~ S & G2) ->
        G1 & sb_ctx y z G2 ⊢ sb_trm y z t ∶ sb_typ y z T) ->
  (forall G D (t : trm), G ⸴ D ⊢c t ->
    forall G2 D2, G = G1 & y ~ S & G2 -> D = D1 & y ~ i0 & D2 -> ok G -> in_HC y z i0 D1 D2 ->
    G1 & sb_ctx y z G2 ⸴ D1 & D2 ⊢c sb_trm y z t) /\
  (forall G D (avs : avars), G ⸴ D ⊢c avs ->
    forall G2 D2, G = G1 & y ~ S & G2 -> D = D1 & y ~ i0 & D2 -> ok G -> in_HC y z i0 D1 D2 ->
    G1 & sb_ctx y z G2 ⸴ D1 & D2 ⊢c sb_avars y z avs) /\
  (forall G D (l : lit), G ⸴ D ⊢c l ->
    forall G2 D2, G = G1 & y ~ S & G2 -> D = D1 & y ~ i0 & D2 -> ok G -> in_HC y z i0 D1 D2 ->
    G1 & sb_ctx y z G2 ⸴ D1 & D2 ⊢c sb_lit y z l) /\
  (forall G D vs (t : trm) i, G ⸴ D ⸴ vs ⊢i t ∶ i ->
    forall G2 D2 vs', G = G1 & y ~ S & G2 -> D = D1 & y ~ i0 & D2 -> ok G ->
    vs \c vs' \u \{ y} -> in_SIM y z i0 D1 D2 vs vs' ->
    G1 & sb_ctx y z G2 ⸴ D1 & D2 ⸴ vs' ⊢i sb_trm y z t ∶ i) /\
  (forall G D vs (avs : avars) is', G ⸴ D ⸴ vs ⊢i avs :: is' ->
    forall G2 D2 vs', G = G1 & y ~ S & G2 -> D = D1 & y ~ i0 & D2 -> ok G ->
    vs \c vs' \u \{ y} -> in_SIM y z i0 D1 D2 vs vs' ->
    G1 & sb_ctx y z G2 ⸴ D1 & D2 ⸴ vs' ⊢i sb_avars y z avs :: is').
Proof.
  intros G1 y S i0 D1 z HT.
  apply in_mutind; intros.
  - (* commit_var *)
    subst. simpl. apply commit_var. in_hc_tac. assumption.
  - subst. simpl. eapply commit_all_elim; eauto.
  - subst. simpl. eapply commit_new; [eapply H; eauto | exact (HT _ _ _ t ltac:(assumption)) | exact a | eapply H0; eauto].
  - subst. simpl. eapply commit_rcd_elim; eauto.
  - subst. simpl. eapply commit_fld_asn; eauto.
  - (* let *)
    subst. simpl. apply commit_let with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    + eapply H; eauto.
    + intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
      destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
      specialize (H0 x Hx1 (G2 & x ~ T) (D2 & x ~ committed)).
      rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sv_neq in H0 by auto.
      apply H0; auto using ok_push. in_bind_hc.
  - (* llit *)
    subst. simpl. apply commit_llit with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    + eapply H; eauto.
    + intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
      destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
      specialize (H0 x Hx1 (G2 & x ~ T) (D2 & x ~ committed)).
      rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sv_neq in H0 by auto.
      apply H0; auto using ok_push. in_bind_hc.
  - subst. simpl. apply committed_nil.
  - subst. simpl. apply committed_cons; eauto.
  - (* fun *)
    subst. simpl. apply commit_all_intro with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
    destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
    specialize (H x Hx1 (G2 & x ~ T) (D2 & x ~ committed)).
    rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sv_neq in H by auto.
    apply H; auto using ok_push. in_bind_hc.
  - (* con *)
    subst. simpl.
    apply commit_con_intro with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})) (i := i).
    + rewrite sb_length_typs. exact e.
    + intros x ys Hl Hf. rewrite sb_length_typs in Hl.
      assert (Hy : ~ List.In y (x :: ys)).
      { intro Hin. pose proof (@in_fresh_notin _ _ _ (fresh_union_r1 (fresh_union_r2 Hf)) y Hin) as Hq.
        apply Hq. apply in_dom_y. }
      eapply in_has_effs_sb; [exact Hy |]. exact (h x ys Hl (fresh_union_r1 Hf)).
    + intros x ys Hl Hf. rewrite sb_length_typs in Hl.
      assert (Hfg : fresh (dom (G1 & y ~ S & G2)) (Datatypes.S (length ys)) (x :: ys)) by exact (fresh_union_r1 (fresh_union_r2 Hf)).
      assert (Hfz : fresh \{ z} (Datatypes.S (length ys)) (x :: ys)) by exact (fresh_union_r2 (fresh_union_r2 Hf)).
      assert (Hyx : forall c, List.In c (x :: ys) -> c <> y /\ c <> z).
      { intros c Hc. split.
        - intro; subst. exact (@in_fresh_notin _ _ _ Hfg y Hc (in_dom_y _ _ _ _)).
        - intro; subst. exact (@in_fresh_notin _ _ _ Hfz z Hc (in_in_single _)). }
      assert (Hy : ~ List.In y (x :: ys)) by (intro Hin; exact (proj1 (Hyx y Hin) eq_refl)).
      assert (Hz : ~ List.In z (x :: ys)) by (intro Hin; exact (proj2 (Hyx z Hin) eq_refl)).
      assert (Hl2 : length ys = length is').
      { rewrite Hl. symmetry. exact e. }
      destruct (@in_notinE ys is' x y Hl2 Hy) as [Hyn Hyw].
      destruct (@in_notinE ys is' x z Hl2 Hz) as [Hzn Hzw].
      assert (Hl3 : length ys = length (to_list Ts)) by exact Hl.
      assert (Hok : ok (G1 & y ~ S & G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)).
      { eapply in_ok_ys_x with (n := length ys); eauto. }
      specialize (H x ys Hl (fresh_union_r1 Hf)
        (G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T) (D2 & (ys ~** is' & x ~ free)) (from_list ys \u \{ x})).
      rewrite sb_ctx_push, sb_ctx_concat, (@in_sb_ctx_ys y z ys (to_list Ts) Hl3), in_to_list_sb,
        sb_open_vars_typ, sb_open_vars_trm, (in_map_sv y z (x :: ys) Hy) in H.
      rewrite !concat_assoc in H.
      refine (H eq_refl eq_refl Hok _ _).
      * intros w Hw. rewrite in_union. auto.
      * apply in_sim_of_hc; auto.
        rewrite <- concat_assoc. apply in_hc_ext; auto.
  - (* init var *)
    subst. simpl. apply init_var_binds. eapply in_sim_gen; eauto.
  - subst. simpl. apply init_commit. eapply H; [eauto | eauto | eauto | eapply in_hc_of_sim; eauto].
  - subst. simpl. eapply init_new_free;
      [eapply H; [eauto | eauto | eauto | eapply in_hc_of_sim; eauto]
      | exact (HT _ _ _ t ltac:(assumption)) | eapply H0; eauto].
  - subst. simpl. eapply init_fld_asn_ac; eauto.
  - subst. simpl. eapply init_fld_asn_ff; eauto.
  - (* init let *)
    subst. simpl. apply init_let with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})) (i := i).
    + eapply H; eauto.
    + intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
      destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
      specialize (H0 x Hx1 (G2 & x ~ T) (D2 & x ~ i) (vs' \u \{ x})).
      rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sv_neq in H0 by auto.
      refine (H0 eq_refl eq_refl _ _ _).
      * apply ok_push; auto.
      * apply in_incl_union2; auto.
      * apply in_sim_ext; auto; apply in_notin_single; auto.
  - (* init llit *)
    subst. simpl. apply init_llit with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    + eapply H; eauto. eapply in_hc_of_sim; eauto.
    + intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
      destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
      specialize (H0 x Hx1 (G2 & x ~ T) (D2 & x ~ committed) vs').
      rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sv_neq in H0 by auto.
      refine (H0 eq_refl eq_refl _ _ _).
      * apply ok_push; auto.
      * auto.
      * apply in_sim_ext0; auto; apply in_notin_single; auto.
  - subst. simpl. apply well_inits_nil.
  - subst. simpl. eapply well_inits_cons; eauto.
Qed.


Lemma in_sb_hasnt : forall y z (ds : defs) l,
    labels_hasnt ds l -> labels_hasnt (sb_defs y z ds) l.
Proof.
  intros y z ds l. unfold labels_hasnt. induction ds as [|d ds IH]; simpl; auto.
  unfold sb_defs in *. simpl. 
  assert (Hl : label_of (sb_def y z d) = label_of d) by (destruct d; reflexivity).
  rewrite Hl. case_if; [discriminate | auto].
Qed.

Ltac in_def_tac z0 := first [apply ty_def_typ | apply (ty_def_trm _ _ (trm_var (avar_f z0)))].

Lemma in_sb_defs_typ : forall G (ds : defs) T, G ⊢ ds ∶ T ->
    forall y z G', G' ⊢ sb_defs y z ds ∶ sb_typ y z T.
Proof.
  intros G ds T H. induction H; intros y0 z0 G'.
  - inversion H; subst; unfold sb_defs; simpl; apply ty_defs_one; in_def_tac z0.
  - unfold sb_defs in *. simpl. 
    inversion H0; subst; simpl; eapply ty_defs_cons; first [exact (IHty_defs y0 z0 G') | in_def_tac z0 | (apply in_sb_hasnt; assumption)].
Qed.

Scheme in_ty_trm_ind := Induction for ty_trm Sort Prop
  with in_ty_lit_ind := Induction for ty_lit Sort Prop
  with in_subtyp_ind := Induction for subtyp Sort Prop
  with in_ty_avars_ind := Induction for ty_avars Sort Prop.
Combined Scheme in_ty_mutind from in_ty_trm_ind, in_ty_lit_ind, in_subtyp_ind, in_ty_avars_ind.

Lemma in_ok_remove_sb : forall (G1 : ctx) y S G2 z,
    ok (G1 & y ~ S & G2) -> ok (G1 & sb_ctx y z G2).
Proof.
  intros. apply ok_remove in H. apply ok_concat_map. exact H.
Qed.

Lemma in_vars_of_avars_sb : forall y z xs avs,
    vars_of_avars xs avs -> vars_of_avars (List.map (sv y z) xs) (sb_avars y z avs).
Proof.
  intros. induction H; simpl.
  - unfold sb_avars. simpl. constructor.
  - unfold sb_avars in *. simpl. constructor. auto.
Qed.

Lemma in_subst_gen : forall (G1 : ctx) y S z,
  y \notin fv_in_values fv G1 -> G1 ⊢ trm_var (avar_f z) ∶ sb_typ y z S ->
  (forall G (t : trm) T, G ⊢ t ∶ T -> forall G2, G = G1 & y ~ S & G2 -> ok G ->
      G1 & sb_ctx y z G2 ⊢ sb_trm y z t ∶ sb_typ y z T) /\
  (forall G (l : lit) T, G ⊢ l ∶ T -> forall G2, G = G1 & y ~ S & G2 -> ok G ->
      G1 & sb_ctx y z G2 ⊢ sb_lit y z l ∶ sb_typ y z T) /\
  (forall G T U, G ⊢ T <: U -> forall G2, G = G1 & y ~ S & G2 -> ok G ->
      G1 & sb_ctx y z G2 ⊢ sb_typ y z T <: sb_typ y z U) /\
  (forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall G2, G = G1 & y ~ S & G2 -> ok G ->
      G1 & sb_ctx y z G2 ⊢ sb_avars y z avs :: sb_typs y z Ts).
Proof.
  intros G1 y S z Hy Hz.
  apply in_ty_mutind; intros.
  - (* var *)
    subst. simpl.
    match goal with Hk : ok (G1 & y ~ S & G2) |- _ => destruct (ok_middle_inv Hk) as [Hy1 Hy2]; pose proof Hk as Hok0 end.
    apply binds_concat_inv in b. destruct b as [b | [Hx b]].
    + assert (x <> y) by (intro; subst; exact (binds_fresh_inv b Hy2)).
      rewrite sv_neq by auto. apply ty_var. apply binds_concat_right.
      unfold sb_ctx. apply binds_map. exact b.
    + apply binds_push_inv in b. destruct b as [[? ?] | [? b]].
      * subst. rewrite sv_eq.
        pose proof (@weaken_trm G1 empty (trm_var (avar_f z)) (sb_typ y z S)) as W.
        rewrite !concat_empty_r in W. specialize (W Hz (sb_ctx y z G2)).
        rewrite !concat_empty_r in W. apply W. eapply in_ok_remove_sb; exact Hok0.
      * rewrite sv_neq by auto.
        rewrite sb_fresh_typ by (eapply fv_in_values_binds; eauto).
        apply ty_var. apply binds_concat_left; auto. rewrite dom_sb_ctx. exact Hx.
  - subst. simpl. rewrite sb_open_typ. eapply ty_all_elim; eauto.
  - subst. simpl. rewrite sb_open_vars_typ. eapply ty_new; [eapply H; eauto | eapply H0; eauto | apply in_vars_of_avars_sb; auto].
  - subst. simpl. eapply ty_rcd_elim; eapply H; eauto.
  - subst. simpl. eapply ty_fld_asn; [eapply H; eauto | eapply H0; eauto].
  - (* let *)
    subst. simpl. apply ty_let with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    + eapply H; eauto.
    + intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
      destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
      specialize (H0 x Hx1 (G2 & x ~ T)).
      rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sv_neq in H0 by auto.
      apply H0; auto using ok_push.
  - (* llit *)
    subst. simpl. apply ty_llit with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    + eapply H; eauto.
    + intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
      destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
      specialize (H0 x Hx1 (G2 & x ~ T)).
      rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sv_neq in H0 by auto.
      apply H0; auto using ok_push.
  - subst. simpl. apply ty_rec_intro. 
    pose proof (H G2 eq_refl H1) as H2. simpl in H2. rewrite sb_open_typ in H2. exact H2.
  - subst. simpl. rewrite sb_open_typ. apply ty_rec_elim. eapply H; eauto.
  - subst. simpl. apply ty_and_intro; [eapply H | eapply H0]; eauto.
  - subst. eapply ty_sub; [eapply H | eapply H0]; eauto.
  - (* all intro *)
    subst. simpl. apply ty_all_intro with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
    destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
    specialize (H x Hx1 (G2 & x ~ T)).
    rewrite sb_ctx_push, !concat_assoc, sb_open_trm, sb_open_typ, sv_neq in H by auto.
    apply H; auto using ok_push.
  - subst. simpl.
    assert (Hcon : forall x ys, length ys = length_s Ts ->
        fresh (L \u (dom (G1 & y ~ S & G2) \u \{ z})) (Datatypes.S (length ys)) (x :: ys) ->
        ~ List.In y (x :: ys) /\
        ok (G1 & y ~ S & G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)).
    { intros x ys Hl Hf.
      assert (Hfg : fresh (dom (G1 & y ~ S & G2)) (Datatypes.S (length ys)) (x :: ys)) by exact (fresh_union_r1 (fresh_union_r2 Hf)).
      split.
      - intro Hin. exact (@in_fresh_notin _ _ _ Hfg y Hin (in_dom_y _ _ _ _)).
      - apply in_ok_ys_x with (n := length ys); auto. }
    eapply ty_con_intro with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})) (T' := sb_typ y z T').
    + intros x ys Hl Hf. rewrite sb_length_typs in Hl.
      destruct (Hcon x ys Hl Hf) as [Hy' Hok'].
      pose proof (in_sb_defs_typ (t0 x ys Hl (fresh_union_r1 Hf)) y z (G1 & sb_ctx y z G2 & ys ~** to_list (sb_typs y z Ts) & x ~ open_vars (x :: ys) (sb_typ y z T))) as Hd.
      rewrite sb_open_vars_defs, sb_open_vars_typ, (in_map_sv y z (x :: ys) Hy') in Hd. exact Hd.
    + intros x ys Hl Hf. rewrite sb_length_typs in Hl.
      destruct (Hcon x ys Hl Hf) as [Hy' Hok'].
      specialize (H x ys Hl (fresh_union_r1 Hf) (G2 & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)).
      assert (Hl3 : length ys = length (to_list Ts)) by exact Hl.
      rewrite sb_ctx_push, sb_ctx_concat, (@in_sb_ctx_ys y z ys (to_list Ts) Hl3), in_to_list_sb,
        sb_open_vars_typ, sb_open_vars_typ, sb_open_vars_trm, (in_map_sv y z (x :: ys) Hy') in H.
      rewrite !concat_assoc in H.
      refine (H eq_refl Hok').
  - subst. apply subtyp_top.
  - subst. apply subtyp_bot.
  - subst. apply subtyp_refl.
  - subst. eapply subtyp_trans; [eapply H | eapply H0]; eauto.
  - subst. simpl. apply subtyp_and11.
  - subst. simpl. apply subtyp_and12.
  - subst. simpl. apply subtyp_and2; [eapply H | eapply H0]; eauto.
  - subst. simpl. apply subtyp_fld; [eapply H | eapply H0]; eauto.
  - subst. simpl. apply subtyp_typ; [eapply H | eapply H0]; eauto.
  - subst. simpl. eapply subtyp_sel2; eapply H; eauto.
  - subst. simpl. eapply subtyp_sel1; eapply H; eauto.
  - (* all *)
    subst. simpl. apply subtyp_all with (L := L \u (dom (G1 & y ~ S & G2) \u \{ z})).
    + eapply H; eauto.
    + intros x Hx. destruct (in_L3 Hx) as [Hx1 [Hx2 Hx3]].
      destruct (in_fresh_binder Hx2 Hx3) as [Hxy Hxz].
      specialize (H0 x Hx1 (G2 & x ~ S2)).
      rewrite sb_ctx_push, !concat_assoc, sb_open_typ, sb_open_typ, sv_neq in H0 by auto.
      apply H0; auto using ok_push.
  - subst. simpl. unfold sb_avars. simpl. apply typ_avars_nil.
  - subst. simpl. unfold sb_avars in *. simpl. apply typ_avars_cons; [eapply H | eapply H0]; eauto.
Qed.

Lemma in_subst_rec_trm : forall G1 y V G2 (t : trm) T z,
    G1 & y ~ open y V & G2 ⊢ t ∶ T -> ok (G1 & y ~ open y V & G2) ->
    y \notin fv_in_values fv G1 -> y \notin fv V ->
    G1 ⊢ trm_var (avar_f z) ∶ open z V ->
    G1 & sb_ctx y z G2 ⊢ sb_trm y z t ∶ sb_typ y z T.
Proof.
  intros. 
  assert (Hz : G1 ⊢ trm_var (avar_f z) ∶ sb_typ y z (open y V)).
  { rewrite sb_open_typ, sv_eq, sb_fresh_typ by auto. exact H3. }
  exact (proj1 (@in_subst_gen G1 y (open y V) z H1 Hz) _ _ _ H G2 eq_refl H0).
Qed.


Lemma in_HT : forall (G : ctx) y S z,
    y \notin fv_in_values fv G -> y \notin fv S -> G ⊢ trm_var (avar_f z) ∶ S ->
    forall G2 (t : trm) T, G & y ~ S & G2 ⊢ t ∶ T -> ok (G & y ~ S & G2) ->
      G & sb_ctx y z G2 ⊢ sb_trm y z t ∶ sb_typ y z T.
Proof.
  intros. eapply subst_trm; eauto.
Qed.

Lemma in_iv_here : forall (D : init_ctx) W y i0 j,
    init_var (D & y ~ i0) W y j -> i0 = j \/ init_sub i0 j.
Proof.
  intros. remember (D & y ~ i0) as DD. induction H; subst.
  - apply binds_push_eq_inv in H. subst. auto.
  - apply binds_push_eq_inv in H0. subst. auto.
  - apply binds_push_eq_inv in H0. subst. auto.
  - destruct (IHinit_var eq_refl) as [A | A]; inversion H0; subst; auto;
      try (right; constructor);
      inversion A; subst; auto; try (right; constructor).
Qed.

Lemma in_sim_here : forall (D : init_ctx) vs z y i0 W,
    init_var D vs z i0 -> in_SIM y z i0 D empty W vs.
Proof.
  intros. intros j Hj. rewrite concat_empty_r in Hj.
  apply in_iv_here in Hj. rewrite concat_empty_r.
  destruct Hj as [Hj | Hj]; subst; auto.
  eapply init_var_sub; eauto.
Qed.

Lemma in_hc_here : forall (D : init_ctx) z y,
    binds z committed D -> in_HC y z committed D empty.
Proof.
  intros. intros w Hw. rewrite concat_empty_r in Hw. rewrite concat_empty_r.
  apply binds_push_inv in Hw. destruct Hw as [[A B] | [A B]].
  - subst. rewrite sv_eq. auto.
  - rewrite sv_neq by auto. auto.
Qed.

Lemma commit_inst : forall L G D z S (t : trm),
    ok G -> G ⊢ trm_var (avar_f z) ∶ S -> binds z committed D ->
    (forall y, y \notin L -> G & y ~ S ⸴ D & y ~ committed ⊢c open y t) ->
    G ⸴ D ⊢c open z t.
Proof.
  intros L G D z S t Hok Hz Hb H.
  destruct (var_fresh (L \u dom G \u fv_in_values fv G \u fv S \u fvt_trm t)) as [y Hy].
  destruct (notin_union_r Hy) as [Hy1 Hy']. destruct (notin_union_r Hy') as [Hy2 Hy'']. 
  destruct (notin_union_r Hy'') as [Hy3 Hy''']. destruct (notin_union_r Hy''') as [Hy4 Hy5].
  pose proof (proj1 (@in_subst_all G y S committed D z (@in_HT G y S z Hy3 Hy4 Hz))) as Hs.
  specialize (Hs _ _ _ (H y Hy1) empty empty).
  rewrite sb_ctx_empty in Hs. repeat rewrite concat_empty_r in Hs.
  rewrite <- sb_intro_trm in Hs by auto.
  refine (Hs eq_refl eq_refl (ok_push _ Hok Hy2) (@in_hc_here D z y Hb)).
Qed.

Lemma init_inst_let : forall L G D vs z S i0 (t : trm) i',
    ok G -> G ⊢ trm_var (avar_f z) ∶ S -> init_var D vs z i0 ->
    (forall y, y \notin L -> G & y ~ S ⸴ D & y ~ i0 ⸴ vs \u \{ y} ⊢i open y t ∶ i') ->
    G ⸴ D ⸴ vs ⊢i open z t ∶ i'.
Proof.
  intros L G D vs z S i0 t i' Hok Hz Hv H.
  destruct (var_fresh (L \u dom G \u fv_in_values fv G \u fv S \u fvt_trm t)) as [y Hy].
  destruct (notin_union_r Hy) as [Hy1 Hy']. destruct (notin_union_r Hy') as [Hy2 Hy'']. 
  destruct (notin_union_r Hy'') as [Hy3 Hy''']. destruct (notin_union_r Hy''') as [Hy4 Hy5].
  pose proof (proj1 (proj2 (proj2 (proj2 (@in_subst_all G y S i0 D z (@in_HT G y S z Hy3 Hy4 Hz)))))) as Hs.
  specialize (Hs _ _ _ _ _ (H y Hy1) empty empty vs).
  rewrite sb_ctx_empty in Hs. repeat rewrite concat_empty_r in Hs.
  rewrite <- sb_intro_trm in Hs by auto.
  refine (Hs eq_refl eq_refl (ok_push _ Hok Hy2) _ (in_sim_here (y := y) (W := vs \u \{ y}) Hv)).
  intros w Hw. exact Hw.
Qed.

Lemma init_inst_llit : forall L G D vs x S (t : trm) i',
    ok G -> x # G -> x # D ->
    (forall y, y \notin L -> G & y ~ S ⸴ D & y ~ committed ⸴ vs ⊢i open y t ∶ i') ->
    G & x ~ S ⸴ D & x ~ committed ⸴ vs ⊢i open x t ∶ i'.
Proof.
  intros L G D vs x S t i' Hok Hxg Hxd H.
  destruct (var_fresh (L \u dom G \u \{ x} \u fv_in_values fv G \u fv S \u fvt_trm t)) as [y Hy].
  destruct (notin_union_r Hy) as [Hy1 Hy']. destruct (notin_union_r Hy') as [Hy2 Hy'']. 
  destruct (notin_union_r Hy'') as [Hyx Hy''']. destruct (notin_union_r Hy''') as [Hy3 Hy4'].
  destruct (notin_union_r Hy4') as [Hy4 Hy5].
  apply notin_singleton in Hyx.
  assert (Hok1 : ok (G & x ~ S)) by (apply ok_push; auto).
  assert (Hok2 : ok (G & x ~ S & y ~ S)) by (apply ok_push; [exact Hok1 | rewrite dom_concat, dom_single; apply notin_union_l; [exact Hy2 | apply notin_singleton; exact Hyx]]).
  pose proof (proj1 (proj2 (proj2 (proj2 in_weaken_all))) _ _ _ _ _ (H y Hy1)
     G (y ~ S) D (y ~ committed) (x ~ S) (x ~ committed) vs eq_refl eq_refl) as Hw.
  specialize (Hw Hok2).
  assert (Hdf : dfresh (x ~ committed) (D & y ~ committed)).
  { intros w Hw'. rewrite dom_single, in_singleton in Hw'. subst w.
    rewrite dom_concat, dom_single. apply notin_union_l; [exact Hxd | apply notin_singleton; congruence]. }
  specialize (Hw Hdf (fun w Hw' => Hw')).
  assert (HTy : y \notin fv_in_values fv (G & x ~ S)).
  { rewrite in_fvv_push. apply notin_union_l; auto. }
  assert (Hxs : G & x ~ S ⊢ trm_var (avar_f x) ∶ S) by (apply ty_var; apply binds_push_eq).
  pose proof (proj1 (proj2 (proj2 (proj2 (@in_subst_all (G & x ~ S) y S committed (D & x ~ committed) x (@in_HT (G & x ~ S) y S x HTy Hy4 Hxs)))))) as Hs.
  specialize (Hs _ _ _ _ _ Hw empty empty vs).
  rewrite sb_ctx_empty in Hs. repeat rewrite concat_empty_r in Hs.
  rewrite <- sb_intro_trm in Hs by auto.
  refine (Hs eq_refl eq_refl Hok2 _ _).
  - intros w Hw'. rewrite in_union. auto.
  - apply in_sim_here with (D := D & x ~ committed) (vs := vs) (z := x).
    apply init_var_commit. apply binds_push_eq.
Qed.


Lemma in_length_open_typs : forall Ts k u, length_s (open_rec k u Ts) = length_s Ts.
Proof.
  induction Ts; intros; simpl; auto.
  unfold length_s in *; simpl in *. rewrite IHTs. auto.
Qed.

Lemma in_open_comm_aux :
  (forall (T : typ) i j u v, i <> j -> open_rec i u (open_rec j v T) = open_rec j v (open_rec i u T)) /\
  (forall (Ts : typs) i j u v, i <> j -> open_rec i u (open_rec j v Ts) = open_rec j v (open_rec i u Ts)) /\
  (forall (D : dec) i j u v, i <> j -> open_rec_dec i u (open_rec_dec j v D) = open_rec_dec j v (open_rec_dec i u D)).
Proof.
  apply typ_mutind; intros; simpl in *; auto.
  - rewrite H by auto; auto.
  - rewrite H by auto. rewrite H0 by auto. auto.
  - f_equal. destruct a; simpl; auto. repeat (simpl; case_if); simpl; auto; try congruence.
  - rewrite H by lia; auto.
  - rewrite H by auto. rewrite H0 by lia. auto.
  - rewrite !in_length_open_typs. rewrite H by auto. rewrite H0 by lia. auto.
  - rewrite H by auto. rewrite H0 by auto. auto.
  - rewrite H by auto. rewrite H0 by auto. auto.
  - rewrite H by auto. rewrite H0 by auto. auto.
Qed.

Lemma in_open_comm_vars : forall ys k (T : typ) x,
    k <> 0 -> open_rec_vars k ys (open_rec 0 x T) = open_rec 0 x (open_rec_vars k ys T).
Proof.
  induction ys as [|y ys IH]; intros; simpl; auto.
  rewrite (proj1 in_open_comm_aux T k 0 y x H). apply IH. lia.
Qed.

Lemma in_fv_open_aux :
  (forall (T : typ) k u c, c \notin fv T -> c <> u -> c \notin fv (open_rec k u T)) /\
  (forall (Ts : typs) k u c, c \notin fv_typs Ts -> c <> u -> c \notin fv_typs (open_rec k u Ts)) /\
  (forall (D : dec) k u c, c \notin fv_dec D -> c <> u -> c \notin fv_dec (open_rec_dec k u D)).
Proof.
  apply typ_mutind; intros; simpl in *; auto;
    try (destruct (notin_union_r H1) as [A B]; apply notin_union_l; [apply H | apply H0]; auto; fail).
  - destruct a; simpl in *; auto. case_if; simpl; auto.
Qed.

Lemma in_fv_open_vars : forall ys k (T : typ) c,
    c \notin fv T -> c \notin from_list ys -> c \notin fv (open_rec_vars k ys T).
Proof.
  induction ys as [|y ys IH]; intros; simpl; auto.
  rewrite from_list_cons in H0. destruct (notin_union_r H0) as [A B].
  apply IH; auto. apply (proj1 in_fv_open_aux); [exact H | apply notin_singleton; exact A].
Qed.

Lemma in_fv_typs_in : forall c (Ts : typs) T0,
    c \notin fv_typs Ts -> List.In T0 (to_list Ts) -> c \notin fv T0.
Proof.
  intros c Ts. induction Ts as [|T Ts IH]; intros T0 H Hin; simpl in *.
  - contradiction.
  - destruct (notin_union_r H) as [A B]. destruct Hin as [Hin | Hin]; [subst; auto | eapply IH; eauto].
Qed.

Lemma in_map_sb_fresh : forall c q (TL : list typ),
    (forall T0, List.In T0 TL -> c \notin fv T0) -> List.map (sb_typ c q) TL = TL.
Proof.
  intros. induction TL as [|T0 TL IH]; simpl; auto.
  rewrite sb_fresh_typ by (apply H; simpl; auto).
  rewrite IH; auto. intros. apply H. simpl. auto.
Qed.

Lemma in_fresh_tail : forall L k x c (r : list var),
    fresh L (Datatypes.S (Datatypes.S k)) (x :: c :: r) -> fresh L (Datatypes.S k) (x :: r).
Proof.
  intros. simpl in H. destruct H as [H1 [H2 H3]]. simpl. refine (conj H1 _). eapply fresh_union_r1. eauto.
Qed.

Lemma in_iv_pop' : forall (D E : init_ctx) V V0 y j,
    init_var (D & E) V y j -> y # E -> (y \in V -> y \in V0) -> init_var D V0 y j.
Proof.
  intros. remember (D & E) as DE. induction H; subst.
  - apply init_var_commit. eapply binds_concat_left_inv; eauto.
  - apply init_var_free; auto. eapply binds_concat_left_inv; eauto.
  - apply init_var_unspec; auto. eapply binds_concat_left_inv; eauto.
  - eapply init_var_sub; eauto.
Qed.

Lemma in_iv_push' : forall (D E : init_ctx) V V0 z j,
    init_var D V0 z j -> z # E -> (z \in V0 -> z \in V) -> init_var (D & E) V z j.
Proof.
  intros. eapply in_iv_map; [exact H | intros j0 Hb _; apply binds_concat_left; auto | auto].
Qed.

(** ===== Iterated substitution for init_con_inst ===== *)
Definition in_LL (G : ctx) (T : typ) (t : trm) (Ts : typs) (ys' : list var) (x' : var) : vars :=
  (dom G \u \{ x'}) \u (fv_in_values fv G \u (fv T \u (fvt_trm t \u (fv_typs Ts \u from_list ys')))).

Lemma in_LL_facts : forall G T t Ts ys' x' c,
    c \notin in_LL G T t Ts ys' x' ->
    c \notin dom G /\ c <> x' /\ c \notin fv_in_values fv G /\ c \notin fv T /\
    c \notin fvt_trm t /\ c \notin fv_typs Ts /\ c \notin from_list ys'.
Proof.
  intros. unfold in_LL in H.
  destruct (notin_union_r H) as [H1 H2]. destruct (notin_union_r H1) as [H3 H4].
  destruct (notin_union_r H2) as [H5 H6]. destruct (notin_union_r H6) as [H7 H8].
  destruct (notin_union_r H8) as [H9 H10]. destruct (notin_union_r H10) as [H11 H12].
  apply notin_singleton in H4. repeat split; auto.
Qed.

Definition in_state (G : ctx) (D : init_ctx) x' ys' (T : typ) (t : trm) i0 (vs' : vars) x
    (p r : list var) (TLr : list typ) (ILr : inits) : Prop :=
  G & x' ~ typ_bnd (open_rec_vars 1 ys' T) & r ~** TLr & x ~ open_vars (x :: (p ++ r)%list) T
  ⸴ D & x' ~ free & r ~** ILr & x ~ free ⸴ vs' \u (from_list r \u \{ x})
  ⊢i open_vars (x :: (p ++ r)%list) t ∶ i0.

Lemma in_iter_step : forall G D x' ys' Ts T t i0 vs' x c r0 p q qs0 T1 TL0 i1 IL0,
  ok G -> x' # G -> x' \notin from_list ys' ->
  (p ++ q :: qs0)%list = ys' ->
  fresh (in_LL G T t Ts ys' x') (Datatypes.S (Datatypes.S (length r0))) (x :: c :: r0) ->
  length r0 = length TL0 -> length r0 = length IL0 ->
  (forall T0, List.In T0 (T1 :: TL0) -> List.In T0 (to_list Ts)) ->
  G ⊢ trm_var (avar_f q) ∶ T1 -> init_var D vs' q i1 ->
  in_state G D x' ys' T t i0 vs' x p (c :: r0) (T1 :: TL0) (i1 :: IL0) ->
  in_state G D x' ys' T t i0 vs' x (p ++ q :: nil)%list r0 TL0 IL0.
Proof.
  intros G D x' ys' Ts T t i0 vs' x c r0 p q qs0 T1 TL0 i1 IL0 Hok Hx'G Hx'ys Hys Hf Hl1 Hl2 HTL Hq Hiq Hst.
  unfold in_state in *.
  assert (Hfa := @in_fresh_notin _ _ _ Hf).
  destruct (in_LL_facts (Hfa c (or_intror (or_introl eq_refl)))) as [Fc1 [Fc2 [Fc3 [Fc4 [Fc5 [Fc6 Fc7]]]]]].
  destruct (in_LL_facts (Hfa x (or_introl eq_refl))) as [Fx1 [Fx2 [Fx3 [Fx4 [Fx5 [Fx6 Fx7]]]]]].
  pose proof (@in_fresh_nodup _ _ _ Hf) as Hnd.
  rewrite List.NoDup_cons_iff in Hnd. destruct Hnd as [Hn1 Hnd1]. rewrite List.NoDup_cons_iff in Hnd1. destruct Hnd1 as [Hn2 Hnd2].
  assert (Hqin : List.In q ys') by (rewrite <- Hys; apply List.in_or_app; right; left; reflexivity).
  assert (Hpin : forall w, List.In w p -> List.In w ys') by (intros; rewrite <- Hys; apply List.in_or_app; left; auto).
  assert (Hcq : c <> q) by (intro; subst; apply Fc7; apply in_from_list_iff; auto).
  assert (Hxq : x <> q) by (intro; subst; apply Fx7; apply in_from_list_iff; auto).
  assert (Hx'q : x' <> q) by (intro; subst; apply Hx'ys; apply in_from_list_iff; auto).
  assert (Hr0q : forall w, List.In w r0 -> w <> q).
  { intros w Hw Heq. subst w. destruct (in_LL_facts (Hfa q (or_intror (or_intror Hw)))) as [_ [_ [_ [_ [_ [_ A]]]]]].
    apply A. apply in_from_list_iff. auto. }
  assert (Hcp : ~ List.In c p) by (intro Hin; apply Fc7; apply in_from_list_iff; auto).
  assert (Hcx : c <> x) by (intro; apply Hn1; left; auto).
  assert (Hcr0 : ~ List.In c r0) by auto.
  assert (Hxr0 : ~ List.In x r0) by (intro; apply Hn1; right; auto).
  assert (Hxp : ~ List.In x p) by (intro Hin; apply Fx7; apply in_from_list_iff; auto).
  set (B := typ_bnd (open_rec_vars 1 ys' T)) in *.
  assert (HokGG : ok (G & x' ~ B)) by (apply ok_push; auto).
  assert (HlenC : length (c :: r0) = length (T1 :: TL0)) by (simpl; congruence).
  assert (HlenI : length (c :: r0) = length (i1 :: IL0)) by (simpl; congruence).
  assert (Hfd : fresh (dom (G & x' ~ B)) (Datatypes.S (length (c :: r0))) (x :: c :: r0)).
  { rewrite dom_concat, dom_single. unfold in_LL in Hf. exact (fresh_union_r1 Hf). }
  assert (Hokst : ok (G & x' ~ B & (c :: r0) ~** (T1 :: TL0) & x ~ open_vars (x :: (p ++ c :: r0)%list) T)).
  { apply in_ok_ys_x with (n := length (c :: r0)); auto. }
  assert (HTL1 : forall T0, List.In T0 TL0 -> List.In T0 (to_list Ts)) by (intros; apply HTL; right; auto).
  assert (Hc_fvv : c \notin fv_in_values fv (G & x' ~ B)).
  { rewrite in_fvv_push. apply notin_union_l; auto.
    change (c \notin fv (open_rec_vars 1 ys' T)). apply in_fv_open_vars; auto. }
  assert (Hc_T1 : c \notin fv T1) by (eapply in_fv_typs_in; [exact Fc6 | apply HTL; left; reflexivity]).
  assert (Hqty : G & x' ~ B ⊢ trm_var (avar_f q) ∶ T1).
  { pose proof (@weaken_trm G empty (trm_var (avar_f q)) T1) as W.
    rewrite !concat_empty_r in W. specialize (W Hq (x' ~ B)).
    rewrite !concat_empty_r in W. apply W; auto. }
  pose proof (proj1 (proj2 (proj2 (proj2 (@in_subst_all (G & x' ~ B) c T1 i1 (D & x' ~ free) q
                (@in_HT (G & x' ~ B) c T1 q Hc_fvv Hc_T1 Hqty)))))) as Hs.
  assert (E1 : G & x' ~ B & (c :: r0) ~** (T1 :: TL0) & x ~ open_vars (x :: (p ++ c :: r0)%list) T
               = G & x' ~ B & c ~ T1 & (r0 ~** TL0 & x ~ open_vars (x :: (p ++ c :: r0)%list) T)).
  { rewrite in_sing_cons by (simpl in HlenC; congruence). rewrite !concat_assoc. reflexivity. }
  assert (E2 : D & x' ~ free & (c :: r0) ~** (i1 :: IL0) & x ~ free
               = D & x' ~ free & c ~ i1 & (r0 ~** IL0 & x ~ free)).
  { rewrite in_sing_cons by (simpl in HlenI; congruence). rewrite !concat_assoc. reflexivity. }
  specialize (Hs _ _ _ _ _ Hst (r0 ~** TL0 & x ~ open_vars (x :: (p ++ c :: r0)%list) T)
                (r0 ~** IL0 & x ~ free) (vs' \u (from_list r0 \u \{ x})) E1 E2).
  specialize (Hs Hokst).
  assert (Hincl : vs' \u (from_list (c :: r0) \u \{ x}) \c ((vs' \u (from_list r0 \u \{ x})) \u \{ c})).
  { intros w Hw. rewrite from_list_cons in Hw. rewrite !in_union, !in_singleton in Hw |- *. tauto. }
  specialize (Hs Hincl).
  assert (Hsim : in_SIM c q i1 (D & x' ~ free) (r0 ~** IL0 & x ~ free)
                   (vs' \u (from_list (c :: r0) \u \{ x})) (vs' \u (from_list r0 \u \{ x}))).
  { intros j Hj.
    assert (HcE : c # (r0 ~** IL0 & x ~ free)).
    { rewrite dom_concat, dom_single, in_dom_ys by (simpl in HlenI; congruence).
      apply notin_union_l; [intro Hin; apply Hcr0; apply in_from_list_iff; exact Hin | apply notin_singleton; auto]. }
    assert (Hj1 := in_iv_pop' Hj HcE (fun h => h)).
    apply in_iv_here in Hj1.
    assert (HqE : q # (x' ~ free & (r0 ~** IL0 & x ~ free))).
    { rewrite dom_concat, dom_single, dom_concat, dom_single, in_dom_ys by (simpl in HlenI; congruence).
      apply notin_union_l; [apply notin_singleton; auto |].
      apply notin_union_l; [| apply notin_singleton; auto].
      intro Hin. apply in_from_list_iff in Hin. exact (Hr0q q Hin eq_refl). }
    assert (Hq1 : init_var (D & (x' ~ free & (r0 ~** IL0 & x ~ free))) (vs' \u (from_list r0 \u \{ x})) q i1).
    { eapply in_iv_push'; [exact Hiq | exact HqE | intro; rewrite in_union; auto]. }
    rewrite concat_assoc in Hq1.
    destruct Hj1 as [Hj1 | Hj1]; subst; auto.
    eapply init_var_sub; eauto. }
  specialize (Hs Hsim).
  assert (Hmap : List.map (sv c q) (x :: (p ++ c :: r0))%list = (x :: ((p ++ q :: nil) ++ r0))%list).
  { simpl List.map. rewrite List.map_app. simpl List.map. rewrite sv_eq. rewrite sv_neq by auto.
    rewrite (in_map_sv c q p Hcp), (in_map_sv c q r0 Hcr0).
    rewrite <- List.app_assoc. simpl. reflexivity. }
  assert (HU : sb_typ c q (open_vars (x :: (p ++ c :: r0)%list) T) = open_vars (x :: ((p ++ q :: nil) ++ r0)%list) T).
  { rewrite sb_open_vars_typ, Hmap, sb_fresh_typ by auto. reflexivity. }
  assert (Ht : sb_trm c q (open_vars (x :: (p ++ c :: r0)%list) t) = open_vars (x :: ((p ++ q :: nil) ++ r0)%list) t).
  { rewrite sb_open_vars_trm, Hmap, sb_fresh_trm by auto. reflexivity. }
  assert (Hg : sb_ctx c q (r0 ~** TL0 & x ~ open_vars (x :: (p ++ c :: r0)%list) T)
               = r0 ~** TL0 & x ~ open_vars (x :: ((p ++ q :: nil) ++ r0)%list) T).
  { rewrite sb_ctx_push, HU. rewrite (@in_sb_ctx_ys c q r0 TL0 ltac:(simpl in HlenC; congruence)).
    rewrite in_map_sb_fresh; auto. intros T0 Hin. eapply in_fv_typs_in; [exact Fc6 | apply HTL1; auto]. }
  rewrite Hg, Ht in Hs.
  rewrite ?concat_assoc in Hs.
  exact Hs.
Qed.

Lemma in_iter : forall G D x' ys' Ts T t i0 vs' x,
  ok G -> x' # G -> x' \notin from_list ys' ->
  forall r p qs TLr ILr,
  (p ++ qs)%list = ys' ->
  fresh (in_LL G T t Ts ys' x') (Datatypes.S (length r)) (x :: r) ->
  length r = length TLr -> length r = length ILr -> length r = length qs ->
  (forall T0, List.In T0 TLr -> List.In T0 (to_list Ts)) ->
  List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) qs TLr ->
  List.Forall2 (fun y i => init_var D vs' y i) qs ILr ->
  in_state G D x' ys' T t i0 vs' x p r TLr ILr ->
  G & x' ~ typ_bnd (open_rec_vars 1 ys' T) & x ~ open_vars (x :: ys') T
  ⸴ D & x' ~ free & x ~ free ⸴ vs' \u \{ x} ⊢i open_vars (x :: ys') t ∶ i0.
Proof.
  intros G D x' ys' Ts T t i0 vs' x Hok Hx'G Hx'ys r.
  induction r as [|c r0 IH]; intros p qs TLr ILr Hys Hf Hl1 Hl2 Hl3 HTL HF1 HF2 Hst.
  - destruct qs; [|simpl in Hl3; discriminate]. destruct TLr; [|simpl in Hl1; discriminate].
    destruct ILr; [|simpl in Hl2; discriminate].
    rewrite List.app_nil_r in Hys. subst p.
    unfold in_state in Hst. simpl in Hst.
    rewrite List.app_nil_r in Hst. repeat rewrite singles_nil in Hst. repeat rewrite concat_empty_r in Hst. rewrite from_list_nil in Hst.
    rewrite union_empty_l in Hst. exact Hst.
  - destruct qs as [|q qs0]; [simpl in Hl3; discriminate|].
    destruct TLr as [|T1 TL0]; [simpl in Hl1; discriminate|].
    destruct ILr as [|i1 IL0]; [simpl in Hl2; discriminate|].
    inversion HF1 as [|? ? ? ? Hq HF1t]. inversion HF2 as [|? ? ? ? Hiq HF2t].
    simpl in Hl1, Hl2, Hl3.
    assert (Hys2 : ((p ++ q :: nil) ++ qs0)%list = ys').
    { rewrite <- Hys. rewrite <- List.app_assoc. reflexivity. }
    refine (IH (p ++ q :: nil)%list qs0 TL0 IL0 Hys2 _ _ _ _ _ _ _ _).
    + exact (in_fresh_tail Hf).
    + congruence.
    + congruence.
    + congruence.
    + intros T0 Hin. apply HTL. right; auto.
    + assumption.
    + assumption.
    + eapply in_iter_step with (qs0 := qs0) (T1 := T1); try eassumption; try congruence.
Qed.


Lemma init_con_inst : forall L G D Ts is' T (t : trm) i0 ys' vs',
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
         (G & (ys ~** (to_list Ts)) & (x ~ open_vars (x :: ys) T)
           ⸴ D & (ys ~** is') & (x ~ free) ⸴ (from_list ys) \u \{ x}
             ⊢i (open_vars (x :: ys) t) ∶ i0)) ->
    forall x',
    ok G -> x' # G -> x' # D ->
    length ys' = length_s Ts ->
    x' \notin from_list ys' ->
    List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) ys' (to_list Ts) ->
    List.Forall2 (fun y i => init_var D vs' y i) ys' is' ->
    x' \in vs' ->
    (G & x' ~ typ_bnd (open_rec_vars 1 ys' T)) ⸴ (D & x' ~ free) ⸴ vs' ⊢i open_vars (x' :: ys') t ∶ i0.
Proof.
  intros L G D Ts is' T t i0 ys' vs' H x' Hok Hx'G Hx'D Hl Hx'ys HF1 HF2 Hx'vs.
  assert (HlI : length ys' = length is') by (apply (List.Forall2_length HF2)).
  destruct (var_freshes (L \u in_LL G T t Ts ys' x') (Datatypes.S (length ys'))) as [xs Hfr].
  destruct xs as [|x ys]; [simpl in Hfr; tauto|].
  assert (Hlen : length ys = length ys').
  { apply fresh_length in Hfr. rewrite in_len_eq in Hfr. simpl in Hfr. congruence. }
  assert (HfL : fresh L (Datatypes.S (length ys)) (x :: ys)).
  { apply fresh_resize with (n := Datatypes.S (length ys')); [|congruence]. exact (fresh_union_r1 Hfr). }
  assert (HfI : fresh (in_LL G T t Ts ys' x') (Datatypes.S (length ys)) (x :: ys)).
  { apply fresh_resize with (n := Datatypes.S (length ys')); [|congruence]. exact (fresh_union_r2 Hfr). }
  assert (HlT : length ys = length_s Ts) by (rewrite Hlen; exact Hl).
  assert (HlTL : length ys = length (to_list Ts)) by exact HlT.
  assert (HlI' : length ys = length is') by (rewrite Hlen; exact HlI).
  pose proof (H x ys HlT HfL) as Hj.
  set (B := typ_bnd (open_rec_vars 1 ys' T)).
  set (U := open_vars (x :: ys) T).
  assert (Hfa := @in_fresh_notin _ _ _ HfI).
  destruct (in_LL_facts (Hfa x (or_introl eq_refl))) as [Fx1 [Fx2 [Fx3 [Fx4 [Fx5 [Fx6 Fx7]]]]]].
  assert (Hx'ysl : ~ List.In x' ys).
  { intro Hin. destruct (in_LL_facts (Hfa x' (or_intror Hin))) as [_ [A _]]. apply A. reflexivity. }
  assert (Hx'x : x' <> x) by (intro; apply Fx2; auto).
  assert (HokGG : ok (G & x' ~ B)) by (apply ok_push; auto).
  assert (HfdG : fresh (dom (G & x' ~ B)) (Datatypes.S (length ys)) (x :: ys)).
  { rewrite dom_concat, dom_single. unfold in_LL in HfI. exact (fresh_union_r1 HfI). }
  assert (Hok2 : ok (G & x' ~ B & (ys ~** to_list Ts & x ~ U))).
  { rewrite concat_assoc.
    apply in_ok_ys_x with (n := length ys); auto. }
  assert (Hdf : dfresh (x' ~ free) (D & (ys ~** is' & x ~ free))).
  { intros w Hw. rewrite dom_single, in_singleton in Hw. subst w.
    rewrite dom_concat, dom_concat, dom_single, in_dom_ys by auto.
    apply notin_union_l; [exact Hx'D | apply notin_union_l; [intro Hin; apply Hx'ysl; apply in_from_list_iff; exact Hin | apply notin_singleton; exact Hx'x]]. }
  pose proof (proj1 (proj2 (proj2 (proj2 in_weaken_all))) _ _ _ _ _ Hj
     G (ys ~** to_list Ts & x ~ U) D (ys ~** is' & x ~ free) (x' ~ B) (x' ~ free)
     (vs' \u (from_list ys \u \{ x}))
     (eq_sym (concat_assoc _ _ _)) (eq_sym (concat_assoc _ _ _)) Hok2 Hdf) as Hw.
  specialize (Hw ltac:(intros w Hw1; rewrite in_union; auto)).
  rewrite !concat_assoc in Hw.
  assert (Hst : in_state G D x' ys' T t i0 vs' x nil ys (to_list Ts) is') by exact Hw.
  pose proof (@in_iter G D x' ys' Ts T t i0 vs' x Hok Hx'G Hx'ys ys nil ys' (to_list Ts) is'
     eq_refl HfI HlTL HlI' Hlen ltac:(auto) HF1 HF2 Hst) as HR.
  set (V := open_rec_vars 1 ys' T).
  assert (HV : open_vars (x :: ys') T = open x V).
  { simpl open_rec_vars. unfold V. apply in_open_comm_vars. lia. }
  rewrite HV in HR.
  assert (HxV : x \notin fv V) by (unfold V; apply in_fv_open_vars; auto).
  assert (HxB : x \notin fv_in_values fv (G & x' ~ B)).
  { rewrite in_fvv_push. apply notin_union_l; auto. }
  assert (Hty : G & x' ~ B ⊢ trm_var (avar_f x') ∶ open x' V).
  { apply ty_rec_elim. apply ty_var. apply binds_push_eq. }
  assert (HT : forall G2 (t0 : trm) T0, G & x' ~ B & x ~ open x V & G2 ⊢ t0 ∶ T0 ->
               ok (G & x' ~ B & x ~ open x V & G2) ->
               G & x' ~ B & sb_ctx x x' G2 ⊢ sb_trm x x' t0 ∶ sb_typ x x' T0).
  { intros. eapply in_subst_rec_trm; eauto. }
  pose proof (proj1 (proj2 (proj2 (proj2 (@in_subst_all (G & x' ~ B) x (open x V) free (D & x' ~ free) x' HT))))) as Hs.
  specialize (Hs _ _ _ _ _ HR empty empty vs' (eq_sym (concat_empty_r _)) (eq_sym (concat_empty_r _))).
  assert (HokF : ok (G & x' ~ B & x ~ open x V)) by (apply ok_push; auto; rewrite dom_concat, dom_single; apply notin_union_l; auto; apply notin_singleton; auto).
  specialize (Hs HokF (fun w h => h)).
  assert (Hxvs : init_var (D & x' ~ free) vs' x' free).
  { apply init_var_free; [exact Hx'vs | apply binds_push_eq]. }
  specialize (Hs (in_sim_here (y := x) (W := vs' \u \{ x}) Hxvs)).
  rewrite sb_ctx_empty in Hs. repeat rewrite concat_empty_r in Hs.
  rewrite sb_open_vars_trm in Hs.
  assert (Hxys : ~ List.In x ys') by (intro Hin; apply Fx7; apply in_from_list_iff; exact Hin).
  simpl List.map in Hs. rewrite sv_eq, (in_map_sv x x' ys' Hxys), sb_fresh_trm in Hs by auto.
  exact Hs.
Qed.


Ltac in_inv_commit := match goal with Hc : commit_typing _ _ _ |- _ => inversion Hc; subst end.

Lemma in_commit_var_inv : forall G D x, G ⸴ D ⊢c trm_var (avar_f x) -> binds x committed D.
Proof.
  intros. inversion H. auto.
Qed.

Lemma init_var_of_init_typ : forall G D vs x i, G ⸴ D ⸴ vs ⊢i trm_var (avar_f x) ∶ i -> init_var D vs x i.
Proof.
  intros. inversion H; subst.
  - auto.
  - apply init_var_commit. eapply in_commit_var_inv; eauto.
Qed.

Lemma init_let_inv : forall G D vs T (s u : trm) i0, G ⸴ D ⸴ vs ⊢i trm_let T s u ∶ i0 ->
    exists i_s L, G ⸴ D ⸴ vs ⊢i s ∶ i_s /\
      (forall x, x \notin L -> G & x ~ T ⸴ D & x ~ i_s ⸴ vs \u \{ x} ⊢i open x u ∶ i0).
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. exists committed. exists L. split.
    + apply init_commit. auto.
    + intros x Hx. apply init_commit. auto.
  - do 2 eexists. split; [eassumption | intros x Hx; eauto].
Qed.

Lemma init_llit_inv : forall G D vs T (l : lit) (u : trm) i0, G ⸴ D ⸴ vs ⊢i trm_lit T l u ∶ i0 ->
    exists L, G ⸴ D ⊢c l /\
      (forall x, x \notin L -> G & x ~ T ⸴ D & x ~ committed ⸴ vs ⊢i open x u ∶ i0).
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. eexists. split; [eassumption | intros x Hx; apply init_commit; eauto].
  - eexists. split; [eassumption | intros x Hx; eauto].
Qed.

Lemma init_sel_inv : forall G D vs x a i, G ⸴ D ⸴ vs ⊢i trm_sel (avar_f x) a ∶ i ->
    i = committed /\ binds x committed D.
Proof.
  intros. inversion H; subst. in_inv_commit.
  split; auto. eapply in_commit_var_inv; eauto.
Qed.

Lemma init_app_inv : forall G D vs f z i, G ⸴ D ⸴ vs ⊢i trm_app (avar_f f) (avar_f z) ∶ i ->
    i = committed /\ binds f committed D /\ binds z committed D.
Proof.
  intros. inversion H; subst. in_inv_commit.
  split; auto. split; eapply in_commit_var_inv; eauto.
Qed.

Lemma init_asn_inv : forall G D vs x a y i, G ⸴ D ⸴ vs ⊢i trm_asn (avar_f x) a (avar_f y) ∶ i ->
    (i = committed /\ binds x committed D /\ binds y committed D) \/
    (exists ix, init_var D vs x ix /\ i = committed /\ init_var D vs y committed) \/
    (i = free /\ init_var D vs x free /\ init_var D vs y free).
Proof.
  intros. inversion H; subst.
  - in_inv_commit. left. split; auto. split; eapply in_commit_var_inv; eauto.
  - right. left. exists i0. split; [|split; auto].
    + eapply init_var_of_init_typ; eauto.
    + eapply init_var_of_init_typ; eauto.
  - right. right. split; auto. split; eapply init_var_of_init_typ; eauto.
Qed.

Lemma init_new_inv : forall G D vs c avs i, G ⸴ D ⸴ vs ⊢i trm_new (avar_f c) avs ∶ i ->
    exists Ts is' T, binds c committed D /\ G ⊢ trm_var (avar_f c) ∶ typ_con Ts is' T /\
      ((i = free /\ G ⸴ D ⸴ vs ⊢i avs :: is') \/
       (i = committed /\ all_comm_unspec is' /\ G ⸴ D ⊢c avs)).
Proof.
  intros. inversion H; subst.
  - in_inv_commit. do 3 eexists. split; [eapply in_commit_var_inv; eauto | split; [eassumption | right; eauto]].
  - do 3 eexists. split; [eapply in_commit_var_inv; eauto | split; [eassumption | left; eauto]].
Qed.

Lemma commit_lit_con_inv : forall G D Ts is' T ds (t : trm), G ⸴ D ⊢c lit_con Ts is' T ds t ->
    exists L i, length is' = length_s Ts /\
      (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
             has_effs (open_vars (x :: ys) t) (def_eff x ds)) /\
      (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
         (G & (ys ~** (to_list Ts)) & (x ~ open_vars (x :: ys) T)
           ⸴ D & (ys ~** is') & (x ~ free) ⸴ (from_list ys) \u \{ x}
             ⊢i (open_vars (x :: ys) t) ∶ i)).
Proof.
  intros. inversion H; subst. eauto.
Qed.

Lemma commit_lit_fun_inv : forall G D T (t : trm), G ⸴ D ⊢c lit_fun T t ->
    exists L, forall x, x \notin L -> G & x ~ T ⸴ D & x ~ committed ⊢c open x t.
Proof.
  intros. inversion H; subst. eauto.
Qed.

Lemma commit_avars_inv : forall G D (avs : avars) (y : var) , G ⸴ D ⊢c avs -> 
    List.In (avar_f y) avs -> binds y committed D.
Proof.
  intros G D avs y. induction avs as [|a avs IH]; intros H Hin; simpl in Hin.
  - contradiction.
  - inversion H; subst. destruct Hin as [Hin | Hin].
    + inversion Hin; subst. eapply in_commit_var_inv; eauto.
    + eapply IH; eauto.
Qed.

Lemma commit_weaken_trm : forall G1 G3 D1 D3 (t : trm),
    G1 & G3 ⸴ D1 & D3 ⊢c t ->
    forall G2 D2, ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⊢c t.
Proof. intros. eapply (proj1 in_weaken_all); eauto. Qed.
Lemma commit_weaken_lit : forall G1 G3 D1 D3 (l : lit),
    G1 & G3 ⸴ D1 & D3 ⊢c l ->
    forall G2 D2, ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⊢c l.
Proof. intros. eapply (proj1 (proj2 (proj2 in_weaken_all))); eauto. Qed.
Lemma commit_weaken_avars : forall G1 G3 D1 D3 (avs : avars),
    G1 & G3 ⸴ D1 & D3 ⊢c avs ->
    forall G2 D2, ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⊢c avs.
Proof. intros. eapply (proj1 (proj2 in_weaken_all)); eauto. Qed.
Lemma init_weaken_trm : forall G1 G3 D1 D3 vs (t : trm) i,
    G1 & G3 ⸴ D1 & D3 ⸴ vs ⊢i t ∶ i ->
    forall G2 D2 vs', ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) -> vs \c vs' ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⸴ vs' ⊢i t ∶ i.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 in_weaken_all)))); eauto. Qed.
Lemma init_weaken_avars : forall G1 G3 D1 D3 vs (avs : avars) is',
    G1 & G3 ⸴ D1 & D3 ⸴ vs ⊢i avs :: is' ->
    forall G2 D2 vs', ok (G1 & G2 & G3) -> dfresh D2 (D1 & D3) -> vs \c vs' ->
    G1 & G2 & G3 ⸴ D1 & D2 & D3 ⸴ vs' ⊢i avs :: is'.
Proof. intros. eapply (proj2 (proj2 (proj2 (proj2 in_weaken_all)))); eauto. Qed.

Lemma commit_mono_trm : forall G D (t : trm), G ⸴ D ⊢c t ->
    forall D', (forall x, binds x committed D -> binds x committed D') -> G ⸴ D' ⊢c t.
Proof. intros. eapply (proj1 in_mono_all); eauto. Qed.
Lemma commit_mono_lit : forall G D (l : lit), G ⸴ D ⊢c l ->
    forall D', (forall x, binds x committed D -> binds x committed D') -> G ⸴ D' ⊢c l.
Proof. intros. eapply (proj1 (proj2 (proj2 in_mono_all))); eauto. Qed.
Lemma commit_mono_avars : forall G D (avs : avars), G ⸴ D ⊢c avs ->
    forall D', (forall x, binds x committed D -> binds x committed D') -> G ⸴ D' ⊢c avs.
Proof. intros. eapply (proj1 (proj2 in_mono_all)); eauto. Qed.
Lemma init_mono_trm : forall G D vs (t : trm) i, G ⸴ D ⸴ vs ⊢i t ∶ i ->
    forall D', delta_mono vs D D' -> G ⸴ D' ⸴ vs ⊢i t ∶ i.
Proof. intros. eapply (proj1 (proj2 (proj2 (proj2 in_mono_all)))); eauto. Qed.
Lemma init_mono_avars : forall G D vs (avs : avars) is', G ⸴ D ⸴ vs ⊢i avs :: is' ->
    forall D', delta_mono vs D D' -> G ⸴ D' ⸴ vs ⊢i avs :: is'.
Proof. intros. eapply (proj2 (proj2 (proj2 (proj2 in_mono_all)))); eauto. Qed.


(* ===== Prog0 ===== *)

Lemma pg_binds_dom : forall (A : Type) x (v : A) E, binds x v E -> x \in dom E.
Proof. intros. destruct (classicT (x \in dom E)) as [h|h]; auto. exfalso. apply (binds_fresh_inv H h). Qed.

Lemma pg_binds_split : forall (A : Type) x (v : A) E, binds x v E ->
  exists E1 E2, E = E1 & x ~ v & E2 /\ x # E2.
Proof.
  intros A x v E. induction E using env_ind; intros H.
  - exfalso. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in H. destruct H as [[? ?]|[? ?]]; subst.
    + exists E (empty : env A). rewrite concat_empty_r. split; auto.
    + destruct (IHE H0) as [E1 [E2 [? ?]]]. subst. exists E1 (E2 & x0 ~ v0).
      rewrite concat_assoc. split; auto.
Qed.

Lemma pg_free_committed : forall G D S Es, free_sub_heaps G D S Es -> well_committed_heap G D S.
Proof. intros. induction H; auto. Qed.

Lemma pg_hds_lookup : forall G (hds : heap_defs) R, ty_defs G hds R ->
  forall a T0, rec_has R (dec_trm a T0 T0) ->
  exists o, labels_has hds (heap_def_trm a o) /\ (forall y, o = Some y -> G ⊢ trm_var (avar_f y) ∶ T0).
Proof.
  intros G hds R H. induction H; intros a T0 Hr.
  - inversion Hr; subst. 
    inversion H; subst.
    + exists (@None var). split. unfold labels_has. simpl. case_if; auto; try congruence. intros; discriminate.
    + exists (Some x). split. unfold labels_has. simpl. case_if; auto; try congruence. intros y Hy. inversion Hy; subst; auto.
  - inversion Hr; subst.
    + match goal with Hh : rec_has _ _ |- _ => destruct (IHty_defs _ _ Hh) as [o [Ho Hy]] end. exists o. split; auto.
      unfold labels_has in *. simpl in *. case_if; auto.
    + inversion H0; subst.
      * exists (@None var). split. unfold labels_has. simpl. case_if; auto; try congruence. intros; discriminate.
      * exists (Some x). split. unfold labels_has. simpl. case_if; auto; try congruence. intros y Hy. inversion Hy; subst; auto.
Qed.

Lemma pg_ty_item : forall G Sigma x T, heap_correspond G Sigma -> binds x T G -> ty_item_s G Sigma x.
Proof. intros. destruct H as [Hd Hi]. apply Hi. eapply pg_binds_dom; eauto. Qed.

Lemma pg_item_cases : forall G Sigma x, ty_item_s G Sigma x ->
  (exists l T, binds x T G /\ binds x (item_lit l) Sigma /\ G ⊢ l ∶ T) \/
  (exists U hds, binds x (typ_bnd U) G /\ binds x (item_obj U hds) Sigma /\ G ⊢ hds ∶ open x U).
Proof. intros. inversion H; subst; [left|right]; eauto 10. Qed.

Lemma pg_canon_all : forall G Sigma x S T, inert G -> heap_correspond G Sigma ->
    G ⊢ trm_var (avar_f x) ∶ typ_all S T ->
    exists S0 t0 U0 L, binds x (item_lit (lit_fun S0 t0)) Sigma /\ binds x (typ_all S0 U0) G /\ G ⊢ S <: S0 /\
      (forall y, y \notin L -> G & y ~ S ⊢ open y U0 <: open y T) /\
      (forall y, y \notin L -> G & y ~ S0 ⊢ open y t0 ∶ open y U0).
Proof.
  intros G Sigma x S T Hi Hc Ht. destruct (var_all_inv Hi Ht) as [S0 [U0 [Hb [Hs [L Hl]]]]].
  destruct (pg_item_cases (pg_ty_item Hc Hb)) as [[l [T' [Hb1 [Hb2 Hlit]]]] | [U [hds [Hb1 [Hb2 Hd]]]]].
  - assert (T' = typ_all S0 U0) by (eapply binds_functional; eauto). subst T'.
    destruct l.
    + destruct (inv_lit_fun Hlit) as [U1 [L1 [Heq Hb3]]]. inversion Heq; subst.
      eexists _, _, _, (L \u L1). repeat split; eauto.
    + destruct (inv_lit_con Hlit) as [Heq _]. discriminate.
  - assert (typ_bnd U = typ_all S0 U0) by (eapply binds_functional; eauto). discriminate.
Qed.

Lemma pg_canon_con : forall G Sigma x Ts is' T, inert G -> heap_correspond G Sigma ->
    G ⊢ trm_var (avar_f x) ∶ typ_con Ts is' T ->
    exists ds t, binds x (item_lit (lit_con Ts is' T ds t)) Sigma /\ G ⊢ lit_con Ts is' T ds t ∶ typ_con Ts is' T.
Proof.
  intros G Sigma x Ts is' T Hi Hc Ht. pose proof (var_con_inv Hi Ht) as Hb.
  destruct (pg_item_cases (pg_ty_item Hc Hb)) as [[l [T' [Hb1 [Hb2 Hlit]]]] | [U [hds [Hb1 [Hb2 Hd]]]]].
  - assert (T' = typ_con Ts is' T) by (eapply binds_functional; eauto). subst T'.
    destruct l.
    + destruct (inv_lit_fun Hlit) as [U1 [L1 [Heq Hb3]]]. discriminate.
    + destruct (inv_lit_con Hlit) as [Heq _]. inversion Heq; subst. eexists _, _; eauto.
  - assert (typ_bnd U = typ_con Ts is' T) by (eapply binds_functional; eauto). discriminate.
Qed.

Lemma pg_canon_rcd : forall G Sigma x a S T, inert G -> heap_correspond G Sigma ->
    G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm a S T) ->
    exists U hds T0, binds x (typ_bnd U) G /\ binds x (item_obj U hds) Sigma /\ G ⊢ hds ∶ open x U /\
       rec_has (open x U) (dec_trm a T0 T0) /\ G ⊢ S <: T0 /\ G ⊢ T0 <: T.
Proof.
  intros G Sigma x a S T Hi Hc Ht. destruct (var_rcd_trm_inv Hi Ht) as [U [T0 [Hb [Hr [H1 H2]]]]].
  destruct (pg_item_cases (pg_ty_item Hc Hb)) as [[l [T' [Hb1 [Hb2 Hlit]]]] | [U' [hds [Hb1 [Hb2 Hd]]]]].
  - assert (T' = typ_bnd U) by (eapply binds_functional; eauto). subst T'.
    destruct l.
    + destruct (inv_lit_fun Hlit) as [U1 [L1 [Heq Hb3]]]. discriminate.
    + destruct (inv_lit_con Hlit) as [Heq _]. discriminate.
  - assert (typ_bnd U' = typ_bnd U) by (eapply binds_functional; eauto). inversion H; subst.
    eexists _, _, _; eauto 12.
Qed.

(* ===== Prog1 ===== *)

Lemma pg_defs_update : forall hds a o y, labels_has hds (heap_def_trm a o) ->
  exists hds', defs_update hds a y hds'.
Proof.
  induction hds; intros; unfold labels_has in H; simpl in H.
  - discriminate.
  - case_if.
    + inversion H; subst. eexists. constructor.
    + destruct (IHhds a0 o y) as [h' ?]. 
      * unfold labels_has. auto.
      * exists (a :: h')%list. constructor; auto.
Qed.

Lemma pg_avars_len : forall avs G Ts xs, G ⊢ avs :: Ts -> vars_of_avars xs avs -> length xs = length_s Ts.
Proof.
  induction avs; intros G Ts xs H Hv.
  - inversion Hv; subst. inversion H; subst. reflexivity.
  - inversion Hv; subst. inversion H; subst.
    unfold length_s in *. simpl in *. f_equal. apply IHavs with G; auto.
Qed.

Lemma pg_committed_label : forall D hds a o, committed_heap_defs D hds -> labels_has hds (heap_def_trm a o) ->
  exists y, o = Some y /\ binds y committed D.
Proof.
  induction hds; intros a0 o Hc Hl; unfold labels_has in Hl; simpl in Hl.
  - discriminate.
  - inversion Hc; subst. case_if.
    + inversion Hl; subst. match goal with Hq : committed_heap_def _ _ |- _ => inversion Hq; subst end. eauto.
    + eapply IHhds; eauto.
Qed.

Lemma pg_core : forall G D Sg vs i t T fs,
    inert G -> heap_correspond G Sg -> well_committed_heap G D Sg ->
    G ⊢ t ∶ T -> G ⸴ D ⸴ vs ⊢i t ∶ i ->
    (forall a, t <> trm_var a) ->
    exists s' Sg' t', (t, fs, Sg) ↦ (t', s', Sg').
Proof.
  intros G D Sg vs i t T fs Hi Hc Hw Ht Hit Hnv.
  pose proof (ty_trm_lf Ht) as Hlf.
  destruct t; simpl in Hlf.
  - exfalso. eapply Hnv; eauto.
  - (* sel *)
    destruct Hlf as [x ?]; subst.
    destruct (inv_sel Ht) as [S [T' [Hx _]]].
    destruct (pg_canon_rcd Hi Hc Hx) as [U [hds [T0 [Hb1 [Hb2 [Hd [Hr _]]]]]]].
    destruct (init_sel_inv Hit) as [_ Hcm].
    destruct Hw as [Hdd [Hds Hitem]].
    pose proof (Hitem _ _ Hcm Hb2) as Hci. inversion Hci; subst.
    destruct (pg_hds_lookup Hd Hr) as [o [Hl Hty]].
    match goal with Hh : committed_heap_defs _ _ |- _ => destruct (pg_committed_label Hh Hl) as [y [? ?]]; subst end.
    eexists _, _, _. eapply red_sel; eauto.
  - (* app *)
    destruct Hlf as [[f ?] [z ?]]; subst.
    destruct (inv_app Ht) as [S [T' [Hf _]]].
    destruct (pg_canon_all Hi Hc Hf) as [S0 [t0 [U0 [L [Hb _]]]]].
    eexists _, _, _. eapply red_app; eauto.
  - eexists _, _, _. constructor.
  - destruct (var_fresh (dom Sg)) as [x Hx]. eexists _, _, _. eapply red_let_lit with (x := x). auto.
  - (* asn *)
    destruct Hlf as [[x ?] [y ?]]; subst.
    destruct (inv_asn Ht) as [S [T' [Hx _]]].
    destruct (pg_canon_rcd Hi Hc Hx) as [U [hds [T0 [Hb1 [Hb2 [Hd [Hr _]]]]]]].
    destruct (pg_hds_lookup Hd Hr) as [o [Hl Hty]].
    destruct (pg_defs_update y Hl) as [hds' Hu].
    destruct (pg_binds_split Hb2) as [S1 [S2 [Heq Hn]]].
    eexists _, _, _. apply red_asn. 
    unfold heap_update. eexists _, _, hds', S1, S2. repeat split; eauto.
  - (* new *)
    destruct Hlf as [[c ?] [xs Hxs]]; subst.
    destruct (inv_new Ht) as [xs' [Ts [is' [T' [Hc' [Hav [Hxs' _]]]]]]].
    destruct (pg_canon_con Hi Hc Hc') as [ds [t0 [Hb Hlit]]].
    destruct (var_fresh (dom Sg \u fv (open_rec_vars 1 xs' ds))) as [x Hx].
    apply notin_union in Hx. destruct Hx as [Hx1 Hx2].
    eexists _, _, _. eapply red_new with (x := x) (ys := xs'); try exact Hb; try exact Hxs'; auto.
    eapply pg_avars_len; eauto.
Qed.

(* ===== Pres0 ===== *)

Lemma pv_inv : forall G D Es effss t Fs Sg U,
  ty_config G D Es effss (t, Fs, Sg) U ->
  exists ℰ ℰs effs' effs effss' T i,
    Es = (ℰ :: ℰs)%list /\ effss = ((effs' ++ effs) :: effss')%list /\
    inert G /\ inert_inits D /\ heap_correspond G Sg /\ free_sub_heaps G D Sg (ℰ :: ℰs) /\
    ty_stack G D (ℰ :: ℰs) Fs T i (effs :: effss')%list U /\
    G ⊢ t ∶ T /\ ⊢e t ∶ effs' /\ G ⸴ D ⸴ (dom ℰ) ⊢i t ∶ i /\
    eff_ctx_corr (ℰ :: ℰs) ((effs' ++ effs) :: effss')%list.
Proof.
  intros. inversion H; subst. do 7 eexists. refine (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))); eassumption.
Qed.

Lemma pv_eff_ignore_sel : forall x a effs', ⊢e trm_sel x a ∶ effs' -> effs' = nil.
Proof. intros. inversion H; auto. Qed.
Lemma pv_eff_ignore_app : forall x a effs', ⊢e trm_app x a ∶ effs' -> effs' = nil.
Proof. intros. inversion H; auto. Qed.
Lemma pv_eff_ignore_var : forall x effs', ⊢e trm_var x ∶ effs' -> effs' = nil.
Proof. intros. inversion H; auto. Qed.
Lemma pv_eff_ignore_new : forall x a effs', ⊢e trm_new x a ∶ effs' -> effs' = nil.
Proof. intros. inversion H; auto. Qed.

Lemma pv_sel : forall G D Es effss Fs Sg U x a y T0 hds,
  ty_config G D Es effss (trm_sel (avar_f x) a, Fs, Sg) U ->
  binds x (item_obj T0 hds) Sg -> labels_has hds (heap_def_trm a (Some y)) ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' (trm_var (avar_f y), Fs, Sg) U.
Proof.
  intros G D Es effss Fs Sg U x a y T0 hds H Hb Hl.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [T [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst. pose proof (pv_eff_ignore_sel He); subst effs'.
  destruct (inv_sel Ht) as [S [T' [Hx Hsub]]].
  destruct (pg_canon_rcd Hi Hc Hx) as [U1 [hds1 [T1 [Hb1 [Hb2 [Hd [Hr [H1 H2]]]]]]]].
  assert (Heq: item_obj U1 hds1 = item_obj T0 hds) by (eapply binds_functional; eauto).
  inversion Heq; subst.
  destruct (pg_hds_lookup Hd Hr) as [o [Hl' Hty]].
  assert (Hz : Some (heap_def_trm a (Some y)) = Some (heap_def_trm a o)) by (unfold labels_has in Hl, Hl'; rewrite <- Hl, <- Hl'; reflexivity). inversion Hz; subst.
  assert (Hty' := Hty y eq_refl).
  destruct (init_sel_inv Hit) as [Hi_eq Hcm]; subst.
  pose proof (pg_free_committed Hf) as Hw. destruct Hw as [Hw1 [Hw2 Hw3]].
  pose proof (Hw3 _ _ Hcm Hb2) as Hci. inversion Hci; subst.
  match goal with Hh : committed_heap_defs _ _ |- _ => destruct (pg_committed_label Hh Hl) as [y' [Hy' Hy'c]] end.
  inversion Hy'; subst.
  exists (empty : ctx), D, (ℰ :: ℰs)%list, ((nil ++ effs) :: effss')%list.
  rewrite concat_empty_r.
  econstructor; try eassumption.
  - eapply ty_sub; [eapply ty_sub; eauto | eauto].
  - constructor.
  - constructor. apply init_var_commit. auto.
Qed.

(* ===== Pres1 ===== *)

Lemma pv_app : forall G D Es effss Fs Sg U f z T0 t0,
  ty_config G D Es effss (trm_app (avar_f f) (avar_f z), Fs, Sg) U ->
  binds f (item_lit (lit_fun T0 t0)) Sg ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' (open z t0, Fs, Sg) U.
Proof.
  intros G D Es effss Fs Sg U f z T0 t0 H Hb.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [T [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst. pose proof (pv_eff_ignore_app He); subst effs'.
  destruct (inv_app Ht) as [S [T' [Hf' [Hz Hsub]]]].
  destruct (pg_canon_all Hi Hc Hf') as [S0 [t1 [U0 [L [Hb1 [Hb2 [Hs0 [Hu Hbody]]]]]]]].
  assert (Heq: item_lit (lit_fun S0 t1) = item_lit (lit_fun T0 t0)) by (eapply binds_functional; eauto).
  inversion Heq; subst.
  assert (Hok := inert_ok Hi).
  assert (Hz0 : G ⊢ trm_var (avar_f z) ∶ T0) by (eapply ty_sub; eauto).
  destruct (init_app_inv Hit) as [Hic [Hbf Hbz]]; subst.
  pose proof (pg_free_committed Hf) as Hw. destruct Hw as [Hw1 [Hw2 Hw3]].
  pose proof (Hw3 _ _ Hbf Hb) as Hci. inversion Hci; subst.
  match goal with Hh : _ ⸴ _ ⊢c lit_fun _ _ |- _ => destruct (commit_lit_fun_inv Hh) as [Lc Hcb] end.
  exists (empty : ctx), D, (ℰ :: ℰs)%list, ((nil ++ effs) :: effss')%list.
  rewrite concat_empty_r.
  econstructor; try eassumption.
  - eapply ty_sub.
    + eapply inst_trm_dep with (L := L) (S := T0); eauto.
    + eapply subtyp_trans with (T := open z T'); [eapply inst_sub with (L := L) (S := S); eauto | exact Hsub].
  - constructor.
  - apply init_commit. eapply commit_inst; eauto.
Qed.

(* ===== Pres2 ===== *)

(** Weakening by one binding at the end *)
Lemma pv_weak_sub : forall G x S T U, ok G -> x # G -> G ⊢ T <: U -> G & x ~ S ⊢ T <: U.
Proof.
  intros. assert (G & empty = G) by apply concat_empty_r.
  pose proof (@weaken_sub G empty T U) as Hw. rewrite concat_empty_r in Hw.
  specialize (Hw H1 (x ~ S)). rewrite concat_empty_r in Hw. apply Hw. 
  apply ok_push; auto.
Qed.

Lemma pv_eff_let : forall T s u effs', ⊢e trm_let T s u ∶ effs' ->
  exists e1 e2 L, ⊢e s ∶ e1 /\ (forall x, x \notin L -> ⊢e open x u ∶ e2) /\ effs' = (e1 ++ e2)%list.
Proof.
  intros. inversion H; subst.
  - exists (@nil effect), (@nil effect), (\{} : vars). repeat split; try constructor. 
  - eauto 10.
Qed.

Lemma pv_let_sta : forall G D Es effss Fs Sg U T s u,
  ty_config G D Es effss (trm_let T s u, Fs, Sg) U ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' (s, (frame_let u :: Fs)%list, Sg) U.
Proof.
  intros G D Es effss Fs Sg U T s u H.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [Tc [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst.
  destruct (inv_let Ht) as [U' [L [Hts [Hbody Hsub]]]].
  destruct (init_let_inv Hit) as [i_s [L2 [His Hibody]]].
  destruct (pv_eff_let He) as [e1 [e2 [L3 [He1 [He2 Hee]]]]]. subst effs'.
  assert (Hok := inert_ok Hi).
  exists (empty : ctx), D, (ℰ :: ℰs)%list, ((e1 ++ (e2 ++ effs)) :: effss')%list.
  rewrite concat_empty_r.
  econstructor.
  - exact Hi.
  - exact HD.
  - exact Hc.
  - exact Hf.
  - eapply ty_stack_let with (L := L \u L2 \u L3 \u dom G) (i' := i); try exact Hs.
    + intros x Hx. eapply ty_sub; [apply Hbody; notin_solve | apply pv_weak_sub; auto; notin_solve].
    + intros x Hx. apply Hibody. notin_solve.
    + intros x Hx. apply He2. notin_solve.
  - exact Hts.
  - exact He1.
  - exact His.
  - rewrite <- List.app_assoc in Hcor. exact Hcor.
Qed.

(* ===== Pres3 ===== *)

Lemma pv_stack_let_inv : forall G D Es u Fs S i effss U,
  ty_stack G D Es (frame_let u :: Fs)%list S i effss U ->
  exists L ℰ ℰs T i' effs effss' effs'',
    Es = (ℰ :: ℰs)%list /\ effss = ((effs'' ++ effs) :: effss')%list /\
    ty_stack G D (ℰ :: ℰs) Fs T i' (effs :: effss')%list U /\
    (forall x, x \notin L -> G & x ~ S ⊢ open x u ∶ T) /\
    (forall x, x \notin L -> G & x ~ S ⸴ D & x ~ i ⸴ dom ℰ \u \{ x} ⊢i open x u ∶ i') /\
    (forall x, x \notin L -> ⊢e open x u ∶ effs'').
Proof.
  intros. inversion H; subst. do 8 eexists.
  refine (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ _))))); eassumption.
Qed.

Lemma pv_let_var : forall G D Es effss Fs Sg U x u,
  ty_config G D Es effss (trm_var (avar_f x), (frame_let u :: Fs)%list, Sg) U ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' (open x u, Fs, Sg) U.
Proof.
  intros G D Es effss Fs Sg U x u H.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [Tc [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst. pose proof (pv_eff_ignore_var He); subst effs'.
  destruct (pv_stack_let_inv Hs) as [L [ℰ' [ℰs' [T [i' [effs0 [effss0 [effs'' [E1 [E2 [Hs' [Hty [Hini Hef]]]]]]]]]]]]].
  inversion E1; subst. inversion E2; subst.
  assert (Hok := inert_ok Hi).
  pose proof (init_var_of_init_typ Hit) as Hiv.
  exists (empty : ctx), D, (ℰ' :: ℰs')%list, ((effs'' ++ effs0) :: effss0)%list.
  rewrite concat_empty_r.
  econstructor; try eassumption.
  - eapply inst_trm; eauto.
  - eapply eff_inst; eauto.
  - eapply init_inst_let; eauto.
Qed.

(* ===== Pres4 ===== *)

Lemma pv_dom_binds : forall (A : Type) (E : env A) y, y \in dom E -> exists v, binds y v E.
Proof.
  intros A E. induction E using env_ind; intros y Hy.
  - rewrite dom_empty in Hy. exfalso. eapply in_empty_inv; eauto.
  - rewrite dom_push in Hy. rewrite in_union in Hy. destruct Hy as [Hy|Hy].
    + rewrite in_singleton in Hy. subst. eexists. apply binds_push_eq.
    + destruct (IHE _ Hy) as [w Hw]. destruct (classicT (y = x)).
      * subst. eexists. apply binds_push_eq.
      * exists w. apply binds_push_neq; auto.
Qed.

Lemma pv_binds_map_inv : forall (A B : Type) (f : A -> B) (E : env A) y zz,
  binds y zz (map f E) -> exists w, binds y w E /\ zz = f w.
Proof.
  intros A B f E. induction E using env_ind; intros y zz H.
  - rewrite map_empty in H. exfalso. eapply binds_empty_inv; eauto.
  - rewrite map_concat, map_single in H. apply binds_push_inv in H. destruct H as [[? ?]|[? ?]].
    + subst. eexists. split; [apply binds_push_eq | auto].
    + destruct (IHE _ _ H0) as [w [Hw ?]]. subst. exists w. split; auto.
Qed.

Definition commit_ctx (ℰ : eff_ctx) (D : init_ctx) : init_ctx := D & map (fun _ : effects => committed) ℰ.

Lemma pv_cc_in : forall ℰ D x, x \in dom ℰ -> binds x committed (commit_ctx ℰ D).
Proof.
  intros. destruct (pv_dom_binds H) as [w Hw]. unfold commit_ctx. apply binds_concat_right.
  exact (binds_map (fun _ : effects => committed) Hw).
Qed.

Lemma pv_cc_notin : forall ℰ D x i, x \notin dom ℰ -> binds x i D -> binds x i (commit_ctx ℰ D).
Proof.
  intros. unfold commit_ctx. apply binds_concat_left; [auto | rewrite dom_map; auto].
Qed.

Lemma pv_cc_inv : forall ℰ D x i, binds x i (commit_ctx ℰ D) ->
  (x \in dom ℰ /\ i = committed) \/ (x \notin dom ℰ /\ binds x i D).
Proof.
  intros. unfold commit_ctx in H. apply binds_concat_inv' in H. destruct H as [[Hn Hb]|Hb].
  - right. split; [rewrite dom_map in Hn; auto | auto].
  - apply pv_binds_map_inv in Hb. destruct Hb as [w [Hw ?]]. subst. left. split; auto. 
    eapply pg_binds_dom; eauto.
Qed.

Lemma pv_cc_inert : forall ℰ D, inert_inits D -> inert_inits (commit_ctx ℰ D).
Proof.
  intros. intros x i Hb. apply pv_cc_inv in Hb. destruct Hb as [[? ?]|[? ?]]; [right; assumption | eapply H; eassumption].
Qed.

Lemma pv_cc_mono : forall ℰ D vs, (forall x, x \in vs -> x \notin dom ℰ) -> delta_mono vs D (commit_ctx ℰ D).
Proof.
  intros. split.
  - intros x Hb. destruct (classicT (x \in dom ℰ)) as [h|h]; [apply pv_cc_in; auto | apply pv_cc_notin; auto].
  - intros x i Hx Hb. apply pv_cc_notin; auto.
Qed.

Lemma pv_corr_empty : forall ℰ ℰs effss, eff_ctx_corr (ℰ :: ℰs) (nil :: effss)%list ->
  eff_ctx_corr ℰs effss /\ (forall x effs0, binds x effs0 ℰ -> effs0 = nil).
Proof.
  intros. inversion H; subst. split; auto.
  intros x effs0 Hb. destruct effs0 as [|e es]; auto. exfalso.
  unfold eff_ctx_corr_one in *.
  match goal with Hh : forall x effs', binds x effs' ℰ -> _ |- _ => 
    assert (Hin : e \in from_list (e :: es)%list) by (rewrite from_list_cons; rewrite in_union; left; rewrite in_singleton; auto);
    pose proof (Hh _ _ Hb e Hin) as Hq end.
  rewrite from_list_nil in Hq. eapply in_empty_inv; eauto.
Qed.

(* ===== Pres5 ===== *)

Lemma pv_cc_committed_mono : forall ℰ D x, binds x committed D -> binds x committed (commit_ctx ℰ D).
Proof.
  intros. destruct (classicT (x \in dom ℰ)) as [h|h]; [apply pv_cc_in; auto | apply pv_cc_notin; auto].
Qed.

Lemma pv_chd_mono : forall ℰ D hds, committed_heap_defs D hds -> committed_heap_defs (commit_ctx ℰ D) hds.
Proof.
  intros. induction H; constructor; auto.
  inversion H0; subst; constructor. apply pv_cc_committed_mono; auto.
Qed.

Lemma pv_chi_mono : forall ℰ G D itm, committed_heap_item G D itm -> committed_heap_item G (commit_ctx ℰ D) itm.
Proof.
  intros. inversion H; subst.
  - constructor. eapply commit_mono_lit; eauto. intros. apply pv_cc_committed_mono; auto.
  - constructor. apply pv_chd_mono; auto.
Qed.

Lemma pv_nil_effs_committed : forall ℰ D x hds,
  heap_defs_effs x hds = nil ->
  (forall y, y \in heap_defs_points_to hds -> binds y committed (commit_ctx ℰ D)) ->
  committed_heap_defs (commit_ctx ℰ D) hds.
Proof.
  induction hds; intros.
  - constructor.
  - destruct a; simpl in *.
    + constructor; [apply IHhds; auto | constructor].
    + destruct o as [y|]; simpl in *.
      * constructor; [apply IHhds; auto | constructor; apply H0; rewrite in_union; left; rewrite in_singleton; auto].
        intros. apply H0. rewrite in_union. right. auto.
      * discriminate.
Qed.

Lemma pv_fsh_single_dom : forall ℰ Sg D, free_sub_heap ℰ Sg D -> forall x, x \in dom ℰ -> x \in dom D.
Proof.
  intros. destruct (pv_dom_binds H0) as [effs Hb].
  destruct (H _ _ Hb) as [_ [itm [Hb2 Hfi]]]. inversion Hfi; subst.
  match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree _] end. eapply pg_binds_dom; eauto.
Qed.

Lemma pv_wch_commit : forall G D Sg ℰ, well_committed_heap G D Sg -> free_sub_heap ℰ Sg D ->
  (forall x effs0, binds x effs0 ℰ -> effs0 = nil) -> well_committed_heap G (commit_ctx ℰ D) Sg.
Proof.
  intros G D Sg ℰ [Hd1 [Hd2 Hc]] Hf Hnil.
  assert (Hdom : dom (commit_ctx ℰ D) = dom D).
  { unfold commit_ctx. rewrite dom_concat, dom_map.
    apply fset_extens; intros x Hx.
    - rewrite in_union in Hx. destruct Hx as [Hx|Hx]; auto. eapply pv_fsh_single_dom; eauto.
    - rewrite in_union. left; auto. }
  refine (conj _ (conj _ _)).
  - rewrite Hdom; auto.
  - rewrite Hdom; auto.
  - intros x itm Hb1 Hb2. apply pv_cc_inv in Hb1. destruct Hb1 as [[Hin ?]|[Hnin Hb1]].
    + destruct (pv_dom_binds Hin) as [effs Hbe].
      destruct (Hf _ _ Hbe) as [_ [itm' [Hb3 Hfi]]].
      assert (itm' = itm) by (eapply binds_functional; eauto). subst itm'.
      inversion Hfi; subst. match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree [Hbeff Hwp]] end.
      assert (effs = heap_defs_effs x hds) by (eapply binds_functional; eauto).
      pose proof (Hnil _ _ Hbe) as Hn. subst effs.
      constructor. eapply pv_nil_effs_committed; eauto.
      intros y Hy. destruct (Hwp y Hy) as [Hy1|[Hy1 Hy2]].
      * apply pv_cc_committed_mono; auto.
      * apply pv_cc_in; auto.
    + apply pv_chi_mono. eapply Hc; eauto.
Qed.

Lemma pv_fsh_single_commit : forall ℰ ℰ' Sg D, free_sub_heap ℰ' Sg D ->
  all_notin (dom ℰ) (dom ℰ') -> free_sub_heap ℰ' Sg (commit_ctx ℰ D).
Proof.
  intros ℰ ℰ' Sg D Hf Han x effs Hb. destruct (Hf _ _ Hb) as [H1 [itm [Hb2 Hfi]]].
  split; auto. exists itm. split; auto.
  assert (Hxn : x \notin dom ℰ).
  { intro Hx. apply (Han _ Hx). eapply pg_binds_dom; eauto. }
  inversion Hfi; subst. match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree [Hbeff Hwp]] end.
  constructor. refine (conj _ (conj _ _)).
  - apply pv_cc_notin; auto.
  - auto.
  - intros y Hy. destruct (Hwp y Hy) as [Hy1|[Hy1 Hy2]].
    + left. apply pv_cc_committed_mono; auto.
    + right. split; auto. apply pv_cc_notin; auto.
      intro Hq. apply (Han _ Hq). auto.
Qed.

Lemma pv_fsh_commit_aux : forall G D Sg ℰs ℰ, free_sub_heaps G D Sg ℰs ->
  free_sub_heap ℰ Sg D -> all_notin (dom ℰ) (list_dom_union ℰs) ->
  (forall x effs0, binds x effs0 ℰ -> effs0 = nil) ->
  free_sub_heaps G (commit_ctx ℰ D) Sg ℰs.
Proof.
  intros G D Sg ℰs ℰ H. induction H; intros Hf1 Han Hnil.
  - constructor. eapply pv_wch_commit; eauto.
  - simpl in Han. constructor; auto.
    + eapply pv_fsh_single_commit; eauto. intros x Hx Hq. apply (Han x Hx). rewrite in_union. left; auto.
    + apply IHfree_sub_heaps; auto. intros x Hx Hq. apply (Han x Hx). rewrite in_union. right; auto.
Qed.

Lemma pv_fsh_commit : forall G D Sg ℰ ℰs, free_sub_heaps G D Sg (ℰ :: ℰs) ->
  (forall x effs0, binds x effs0 ℰ -> effs0 = nil) -> free_sub_heaps G (commit_ctx ℰ D) Sg ℰs.
Proof.
  intros. inversion H; subst. eapply pv_fsh_commit_aux; eauto.
Qed.

Lemma pv_mono_push : forall vs D D' x i, delta_mono vs D D' -> delta_mono (vs \u \{ x}) (D & x ~ i) (D' & x ~ i).
Proof.
  intros vs D D' x i [H1 H2]. split.
  - intros y Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[? ?]]; subst.
    + apply binds_push_eq.
    + apply binds_push_neq; auto.
  - intros y j Hy Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[? ?]]; subst.
    + apply binds_push_eq.
    + apply binds_push_neq; auto. apply H2; auto.
      rewrite in_union in Hy. destruct Hy as [Hy|Hy]; auto. rewrite in_singleton in Hy. subst. exfalso; auto.
Qed.

Lemma pv_stack_commit : forall G D Es Fs T i effss U, ty_stack G D Es Fs T i effss U ->
  forall ℰ, (forall x, x \in dom ℰ -> x \notin list_dom_union Es) ->
  ty_stack G (commit_ctx ℰ D) Es Fs T i effss U.
Proof.
  intros G D Es Fs T i effss U H. induction H; intros ℰ' Hd.
  - constructor; auto.
  - eapply ty_stack_let with (L := L).
    + apply IHty_stack; auto.
    + exact H0.
    + intros x Hx. eapply init_mono_trm; [apply H1; auto|].
      apply pv_mono_push. apply pv_cc_mono. intros y Hy Hq. apply (Hd _ Hq). simpl. rewrite in_union. left; auto.
    + exact H2.
  - eapply ty_stack_ret_free.
    + apply IHty_stack; auto.
    + exact H0.
    + eapply init_mono_trm; eauto. apply pv_cc_mono. intros y Hy Hq. apply (Hd _ Hq). simpl. rewrite in_union. left; auto.
  - eapply ty_stack_ret_committed.
    + apply IHty_stack. intros y Hy Hq. apply (Hd _ Hy). simpl. rewrite in_union. right; auto.
    + exact H0.
    + eapply init_mono_trm; eauto. apply pv_cc_mono. intros y Hy Hq. apply (Hd _ Hq). simpl. rewrite in_union. left; auto.
Qed.

(* ===== Pres6 ===== *)

Lemma pv_init_var_free : forall D vs x i, init_var D vs x i -> i = free -> x \in vs /\ binds x free D.
Proof.
  intros D vs x i H. induction H; intros Hi.
  - discriminate.
  - split; auto.
  - discriminate.
  - subst. inversion H0; subst. apply IHinit_var; auto.
Qed.

Lemma pv_init_var_committed : forall D vs x i, init_var D vs x i -> i = committed -> binds x committed D.
Proof.
  intros D vs x i H. induction H; intros Hi.
  - auto.
  - discriminate.
  - discriminate.
  - subst. inversion H0; subst. apply IHinit_var; auto.
Qed.

Lemma pv_stack_nonempty : forall G D Es Fs T i effss U, ty_stack G D Es Fs T i effss U ->
  exists ℰ ℰs effs effss', Es = (ℰ :: ℰs)%list /\ effss = (effs :: effss')%list.
Proof. intros. inversion H; subst; eauto 10. Qed.

Lemma pv_stack_ret_inv : forall G D Es x Fs S i effss U,
  ty_stack G D Es (frame_ret x :: Fs)%list S i effss U ->
  (exists ℰ ℰs T effs effss', Es = (ℰ :: ℰs)%list /\ effss = (effs :: effss')%list /\
     ty_stack G D (ℰ :: ℰs) Fs T free (effs :: effss')%list U /\ G ⊢ trm_var (avar_f x) ∶ T /\
     G ⸴ D ⸴ (dom ℰ) ⊢i trm_var (avar_f x) ∶ free) \/
  (exists ℰ ℰs T effss', Es = (ℰ :: ℰs)%list /\ effss = (nil :: effss')%list /\
     ty_stack G D ℰs Fs T committed effss' U /\ G ⊢ trm_var (avar_f x) ∶ T /\
     G ⸴ D ⸴ (dom ℰ) ⊢i trm_var (avar_f x) ∶ free).
Proof.
  intros. inversion H; subst.
  - left. do 5 eexists. refine (conj eq_refl (conj eq_refl (conj _ (conj _ _)))); eassumption.
  - right. do 4 eexists. refine (conj eq_refl (conj eq_refl (conj _ (conj _ _)))); eassumption.
Qed.

Lemma pv_return : forall G D Es effss Fs Sg U x y,
  ty_config G D Es effss (trm_var (avar_f y), (frame_ret x :: Fs)%list, Sg) U ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' (trm_var (avar_f x), Fs, Sg) U.
Proof.
  intros G D Es effss Fs Sg U x y H.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [Tc [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst. pose proof (pv_eff_ignore_var He); subst effs'.
  destruct (pv_stack_ret_inv Hs) as [[ℰ1 [ℰs1 [T [effs1 [effss1 [E1 [E2 [Hs1 [Hx Hix]]]]]]]]] | [ℰ1 [ℰs1 [T [effss1 [E1 [E2 [Hs1 [Hx Hix]]]]]]]]].
  - inversion E1; subst. inversion E2; subst.
    exists (empty : ctx), D, (ℰ1 :: ℰs1)%list, ((nil ++ effs1) :: effss1)%list.
    rewrite concat_empty_r.
    econstructor; try eassumption. constructor.
  - inversion E1; subst. inversion E2; subst.
    destruct (pv_corr_empty Hcor) as [Hcor' Hnil].
    destruct (pv_stack_nonempty Hs1) as [ℰ2 [ℰs2 [effs2 [effss2 [E3 E4]]]]]. subst.
    pose proof (init_var_of_init_typ Hix) as Hv.
    destruct (pv_init_var_free Hv eq_refl) as [Hxin Hxfree].
    assert (Hdis : forall z, z \in dom ℰ1 -> z \notin list_dom_union (ℰ2 :: ℰs2)).
    { inversion Hf; subst. intros z Hz. match goal with Hq : all_notin _ _ |- _ => apply Hq; auto end. }
    exists (empty : ctx), (commit_ctx ℰ1 D), (ℰ2 :: ℰs2)%list, ((nil ++ effs2) :: effss2)%list.
    rewrite concat_empty_r.
    econstructor.
    + exact Hi.
    + apply pv_cc_inert; auto.
    + exact Hc.
    + apply pv_fsh_commit; auto.
    + apply pv_stack_commit; [exact Hs1 | exact Hdis].
    + exact Hx.
    + constructor.
    + constructor. apply init_var_commit. apply pv_cc_in; auto.
    + exact Hcor'.
Qed.

(* ===== Pres7 ===== *)

(** Wrappers: weakening of one binding at the end / below one binding *)
Lemma pv_wk_trm : forall G x0 T0 (t : trm) T, G ⊢ t ∶ T -> ok G -> x0 # G -> G & x0 ~ T0 ⊢ t ∶ T.
Proof.
  intros. pose proof (@weaken_trm G empty t T) as H2. rewrite concat_empty_r in H2.
  specialize (H2 H (x0 ~ T0)). rewrite concat_empty_r in H2. apply H2. apply ok_push; auto.
Qed.

Lemma pv_wk_trm_mid : forall G x0 T0 y S (t : trm) T, G & y ~ S ⊢ t ∶ T -> ok G -> x0 # G -> y # G -> y <> x0 ->
  G & x0 ~ T0 & y ~ S ⊢ t ∶ T.
Proof.
  intros. pose proof (@weaken_trm G (y ~ S) t T H) as Hw. apply Hw.
  apply ok_push; [apply ok_push; auto |]. rewrite dom_push. notin_simpl; auto.
Qed.

Lemma pv_wk_sub : forall G x0 T0 T U, G ⊢ T <: U -> ok G -> x0 # G -> G & x0 ~ T0 ⊢ T <: U.
Proof.
  intros. pose proof (@weaken_sub G empty T U) as H2. rewrite concat_empty_r in H2.
  specialize (H2 H (x0 ~ T0)). rewrite concat_empty_r in H2. apply H2. apply ok_push; auto.
Qed.

Lemma pv_wk_init : forall G D x0 T0 i0 vs vs' (t : trm) i, G ⸴ D ⸴ vs ⊢i t ∶ i -> ok G -> x0 # G -> x0 # D -> vs \c vs' ->
  G & x0 ~ T0 ⸴ D & x0 ~ i0 ⸴ vs' ⊢i t ∶ i.
Proof.
  intros. pose proof (@init_weaken_trm G empty D empty vs t i) as Hw.
  rewrite !concat_empty_r in Hw. specialize (Hw H (x0 ~ T0) (x0 ~ i0) vs'). rewrite !concat_empty_r in Hw.
  apply Hw.
  - apply ok_push; auto.
  - intros z Hz. rewrite dom_single in Hz. rewrite in_singleton in Hz. subst. auto.
  - auto.
Qed.

Lemma pv_wk_init_mid : forall G D x0 T0 i0 vs vs' y S j (t : trm) i, G & y ~ S ⸴ D & y ~ j ⸴ vs ⊢i t ∶ i -> ok G -> x0 # G -> x0 # D -> y # G -> y <> x0 -> vs \c vs' ->
  G & x0 ~ T0 & y ~ S ⸴ D & x0 ~ i0 & y ~ j ⸴ vs' ⊢i t ∶ i.
Proof.
  intros. apply (@init_weaken_trm G (y ~ S) D (y ~ j) vs t i H (x0 ~ T0) (x0 ~ i0) vs').
  - apply ok_push; [apply ok_push; auto | rewrite dom_push; apply notin_union; split; [rewrite notin_singleton; auto | auto]].
  - intros z Hz. rewrite dom_single in Hz. rewrite in_singleton in Hz. subst.
    rewrite dom_concat, dom_single. notin_simpl; auto.
  - auto.
Qed.

Lemma pv_sub_union_r : forall (vs vs' : vars) x, vs \c vs' -> vs \u \{ x} \c vs' \u \{ x}.
Proof.
  intros vs vs' x H z Hz. rewrite in_union in *. destruct Hz as [Hz|Hz]; auto.
Qed.

Lemma pv_stack_weak : forall G D Es Fs T i effss U, ty_stack G D Es Fs T i effss U ->
  forall x0 T0 i0 ℰ' ℰ ℰs, ok G -> x0 # G -> x0 # D -> Es = (ℰ :: ℰs)%list -> dom ℰ \c dom ℰ' ->
  ty_stack (G & x0 ~ T0) (D & x0 ~ i0) (ℰ' :: ℰs) Fs T i effss U.
Proof.
  intros G D Es Fs T i effss U H. induction H; intros x0 T0 i0 ℰ'' ℰ0 ℰs0 Hok Hx0G Hx0D E Hsub; inversion E; subst.
  - constructor. apply pv_wk_sub; auto.
  - eapply ty_stack_let with (L := L \u dom Gamma \u \{ x0}).
    + eapply IHty_stack; eauto.
    + intros x Hx. apply pv_wk_trm_mid; auto; notin_solve.
    + intros x Hx. assert (Hxn : x \notin L) by notin_solve. eapply pv_wk_init_mid; [exact (H1 x Hxn) | auto | auto | auto | notin_solve | notin_solve | apply pv_sub_union_r; auto].
    + intros x Hx. apply H2. notin_solve.
  - eapply ty_stack_ret_free.
    + eapply IHty_stack; eauto.
    + apply pv_wk_trm; auto.
    + eapply pv_wk_init; [eassumption | auto | auto | auto | first [exact Hsub | intros z Hz; auto]].
  - destruct (pv_stack_nonempty H) as [ℰ1 [ℰs1 [e1 [es1 [E1 E2]]]]]. subst.
    eapply ty_stack_ret_committed.
    + eapply IHty_stack; eauto. intros z Hz; auto.
    + apply pv_wk_trm; auto.
    + eapply pv_wk_init; [eassumption | auto | auto | auto | first [exact Hsub | intros z Hz; auto]].
Qed.

(* ===== Pres8 ===== *)

Lemma pv_fhi_push : forall D ℰ y itm x j,
  free_heap_item D ℰ y itm -> x # D -> free_heap_item (D & x ~ j) ℰ y itm.
Proof.
  intros. inversion H; subst.
  match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree [Hbeff Hwp]] end.
  constructor. refine (conj _ (conj _ _)).
  - apply binds_push_neq; auto. intro Hq. subst. apply (binds_fresh_inv Hfree H0).
  - auto.
  - intros z Hz. destruct (Hwp z Hz) as [Hz1|[Hz1 Hz2]].
    + left. apply binds_push_neq; auto. intro Hq. subst. apply (binds_fresh_inv Hz1 H0).
    + right. split; auto. apply binds_push_neq; auto. intro Hq. subst. apply (binds_fresh_inv Hz2 H0).
Qed.

Lemma pv_fsh_push_single : forall ℰ Sg D x itm j, free_sub_heap ℰ Sg D -> x # D ->
  free_sub_heap ℰ (Sg & x ~ itm) (D & x ~ j).
Proof.
  intros ℰ Sg D x itm j Hf Hx y effs Hb. destruct (Hf _ _ Hb) as [H1 [itm' [Hb2 Hfi]]].
  split; auto. exists itm'. split.
  - apply binds_push_neq; auto. intro Hq. subst. apply Hx. eapply pv_fsh_single_dom; eauto. eapply pg_binds_dom; eauto.
  - apply pv_fhi_push; auto.
Qed.

Lemma pv_cch_push : forall D hds x j, x # D -> committed_heap_defs D hds -> committed_heap_defs (D & x ~ j) hds.
Proof.
  intros D hds x j Hx H. induction H; constructor; auto.
  inversion H0; subst; constructor. 
  apply binds_push_neq; auto. intro Hq. subst. apply (binds_fresh_inv H1 Hx).
Qed.

Lemma pv_chi_push : forall G D itm x T0, committed_heap_item G D itm -> ok G -> x # G -> x # D ->
  committed_heap_item (G & x ~ T0) (D & x ~ committed) itm.
Proof.
  intros. inversion H; subst.
  - constructor. pose proof (@commit_weaken_lit G empty D empty l) as Hw. rewrite !concat_empty_r in Hw.
    specialize (Hw H3 (x ~ T0) (x ~ committed)). rewrite !concat_empty_r in Hw. apply Hw.
    + apply ok_push; auto.
    + intros z Hz. rewrite dom_single in Hz. rewrite in_singleton in Hz. subst. auto.
  - constructor. apply pv_cch_push; auto.
Qed.

Lemma pv_wch_push : forall G D Sg x T0 l, well_committed_heap G D Sg -> ok G -> x # G -> x # D -> x # Sg ->
  G ⸴ D ⊢c l ->
  well_committed_heap (G & x ~ T0) (D & x ~ committed) (Sg & x ~ item_lit l).
Proof.
  intros G D Sg x T0 l [H1 [H2 H3]] Hok HxG HxD HxS Hl.
  refine (conj _ (conj _ _)).
  - rewrite !dom_push. rewrite H1. auto.
  - rewrite !dom_push. rewrite H2. auto.
  - intros y itm Hb1 Hb2. apply binds_push_inv in Hb1. destruct Hb1 as [[? ?]|[? ?]].
    + subst. apply binds_push_eq_inv in Hb2. subst. apply pv_chi_push; auto. constructor; auto.
    + apply binds_push_neq_inv in Hb2; auto. apply pv_chi_push; auto. eapply H3; eauto.
Qed.

Lemma pv_fsh_push : forall G D Sg ℰs x T0 l, free_sub_heaps G D Sg ℰs -> ok G -> x # G -> x # D -> x # Sg ->
  G ⸴ D ⊢c l ->
  free_sub_heaps (G & x ~ T0) (D & x ~ committed) (Sg & x ~ item_lit l) ℰs.
Proof.
  intros G D Sg ℰs x T0 l H. induction H; intros Hok HxG HxD HxS Hl.
  - constructor. apply pv_wch_push; auto.
  - constructor; auto. apply pv_fsh_push_single; auto.
Qed.

Lemma pv_inits_push : forall D x i, inert_inits D -> (i = free \/ i = committed) -> inert_inits (D & x ~ i).
Proof.
  intros D x i H Hi y j Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[? ?]]; [subst; auto | eapply H; eassumption].
Qed.

Lemma pv_hc_push : forall G Sg x T0 l, heap_correspond G Sg -> ok G -> x # G -> binds x T0 (G & x ~ T0) ->
  G & x ~ T0 ⊢ l ∶ T0 -> 
  heap_correspond (G & x ~ T0) (Sg & x ~ item_lit l).
Proof.
  intros G Sg x T0 l [H1 H2] Hok HxG Hb Hl.
  split.
  - rewrite !dom_push. rewrite H1. auto.
  - intros y Hy. rewrite dom_push in Hy. rewrite in_union in Hy. destruct Hy as [Hy|Hy].
    + rewrite in_singleton in Hy. subst. eapply ty_item_lit_s; eauto.
    + assert (Hyx : y <> x) by (intro Hq; subst; auto).
      destruct (pg_item_cases (H2 _ Hy)) as [[l' [T' [Hb1 [Hb2 Hlit]]]] | [U [hds [Hb1 [Hb2 Hd]]]]].
      * eapply ty_item_lit_s.
        -- apply binds_push_neq; eauto.
        -- apply binds_push_neq; eauto.
        -- pose proof (@weaken_lit G empty l' T') as Hw. rewrite concat_empty_r in Hw.
           specialize (Hw Hlit (x ~ T0)). rewrite concat_empty_r in Hw. apply Hw. apply ok_push; auto.
      * eapply ty_item_obj_s.
        -- apply binds_push_neq; eauto.
        -- apply binds_push_neq; eauto.
        -- pose proof (@weaken_hdefs G empty hds (open y U)) as Hw. rewrite concat_empty_r in Hw.
           specialize (Hw Hd (x ~ T0)). rewrite concat_empty_r in Hw. apply Hw. apply ok_push; auto.
Qed.

Lemma pv_wk_lit : forall G x0 T0 (l : lit) T, G ⊢ l ∶ T -> ok G -> x0 # G -> G & x0 ~ T0 ⊢ l ∶ T.
Proof.
  intros. pose proof (@weaken_lit G empty l T) as Hw. rewrite concat_empty_r in Hw.
  specialize (Hw H (x0 ~ T0)). rewrite concat_empty_r in Hw. apply Hw. apply ok_push; auto.
Qed.

(* ===== Pres9 ===== *)

Lemma pv_eff_llit : forall T l u effs', ⊢e trm_lit T l u ∶ effs' ->
  exists L, forall x, x \notin L -> ⊢e open x u ∶ effs'.
Proof.
  intros. inversion H; subst.
  - exists (\{} : vars). intros. constructor.
  - eauto.
Qed.

Lemma pv_let_lit : forall G D Es effss Fs Sg U T l u x,
  ty_config G D Es effss (trm_lit T l u, Fs, Sg) U -> x # Sg ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' (open x u, Fs, Sg & x ~ item_lit l) U.
Proof.
  intros G D Es effss Fs Sg U T l u x H Hx.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [Tc [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst.
  destruct (inv_llit Ht) as [U' [L [Hl [Hbody Hsub]]]].
  destruct (init_llit_inv Hit) as [L2 [Hcl Hibody]].
  destruct (pv_eff_llit He) as [L3 He3].
  assert (Hok := inert_ok Hi).
  pose proof (pg_free_committed Hf) as Hw. 
  assert (HxG : x # G) by (destruct Hc as [Hc1 _]; rewrite Hc1; auto).
  assert (HxD : x # D) by (destruct Hw as [_ [Hw2 _]]; rewrite Hw2; auto).
  assert (HTi : inert_typ T) by (eapply lit_inert; eauto).
  exists (x ~ T), (D & x ~ committed), (ℰ :: ℰs)%list, ((effs' ++ effs) :: effss')%list.
  econstructor.
  - apply inert_all; auto.
  - apply pv_inits_push; auto.
  - apply pv_hc_push; auto. 
    + apply pv_wk_lit; auto.
  - apply pv_fsh_push; auto.
  - eapply pv_stack_weak; eauto. intros z Hz; auto.
  - eapply ty_sub.
    + eapply inst_trm_fresh with (L := L); eauto.
    + apply pv_wk_sub; auto.
  - eapply eff_inst with (L := L3); eauto.
  - eapply init_inst_llit with (L := L2); eauto.
  - exact Hcor.
Qed.

(* ===== Pres10 ===== *)

Lemma pv_hu_x : forall Sg x a y Sg', heap_update Sg x a y Sg' ->
  exists U hds hds', binds x (item_obj U hds) Sg /\ binds x (item_obj U hds') Sg' /\ defs_update hds a y hds'.
Proof.
  intros. destruct H as [U [hds [hds' [S1 [S2 [E1 [E2 [E3 E4]]]]]]]]. subst.
  exists U, hds, hds'. refine (conj _ (conj _ E3)); apply binds_middle_eq; auto.
Qed.

Lemma pv_binds_mid_neq : forall (A : Type) (E1 E2 : env A) x z (v w i : A), z <> x ->
  binds z i (E1 & x ~ v & E2) -> binds z i (E1 & x ~ w & E2).
Proof.
  intros A E1 E2 x z v w i Hne Hb. apply binds_middle_inv in Hb.
  destruct Hb as [Hb|[[Hb1 [Hb2 Hb3]]|[Hb1 [Hb2 Hb3]]]].
  - apply binds_concat_right; auto.
  - exfalso; auto.
  - apply binds_concat_left; [|exact Hb1]. apply binds_concat_left; [exact Hb3 |].
    rewrite dom_single. rewrite notin_singleton. auto.
Qed.

Lemma pv_hu_other : forall Sg x a y Sg' z i, heap_update Sg x a y Sg' -> z <> x ->
  (binds z i Sg <-> binds z i Sg').
Proof.
  intros. destruct H as [U [hds [hds' [S1 [S2 [E1 [E2 [E3 E4]]]]]]]]. subst.
  split; intros Hb; eapply pv_binds_mid_neq; eauto.
Qed.

Lemma pv_hu_dom : forall Sg x a y Sg', heap_update Sg x a y Sg' -> dom Sg' = dom Sg.
Proof.
  intros. destruct H as [U [hds [hds' [S1 [S2 [E1 [E2 [E3 E4]]]]]]]]. subst.
  rewrite !dom_concat, !dom_single. auto.
Qed.

(** labels and updates *)
Lemma pv_du_label : forall hds a y hds', defs_update hds a y hds' ->
  exists o, labels_has hds (heap_def_trm a o).
Proof.
  intros. induction H.
  - exists o. unfold labels_has. simpl. case_if; auto; try congruence.
  - destruct d as [A T|b o].
    + destruct IHdefs_update as [o Ho]. exists o. unfold labels_has in *. simpl in *.
      case_if; auto.
    + destruct (classicT (b = a)).
      * subst. exists o. unfold labels_has. simpl. case_if; auto; try congruence.
      * destruct IHdefs_update as [o' Ho]. exists o'. unfold labels_has in *. simpl in *.
        case_if; auto.
Qed.

Lemma pv_du_pts : forall hds a y hds', defs_update hds a y hds' -> forall z,
  z \in heap_defs_points_to hds' -> z \in heap_defs_points_to hds \/ z = y.
Proof.
  intros hds a y hds' H. induction H; intros z Hz; simpl in *.
  - rewrite in_union in Hz. destruct Hz as [Hz|Hz].
    + rewrite in_singleton in Hz. right; auto.
    + left. destruct o; simpl; auto. rewrite in_union. right; auto.
  - destruct d; simpl in *; auto.
    destruct o; simpl in *; auto. rewrite in_union in Hz. destruct Hz as [Hz|Hz].
    + left. rewrite in_union. left; auto.
    + destruct (IHdefs_update z Hz) as [H1|H1]; auto. left. rewrite in_union. right; auto.
Qed.

Lemma pv_du_cch : forall D hds a y hds', defs_update hds a y hds' -> committed_heap_defs D hds ->
  binds y committed D -> committed_heap_defs D hds'.
Proof.
  intros D hds a y hds' H. induction H; intros Hc Hy.
  - inversion Hc; subst. constructor; auto. constructor; auto.
  - inversion Hc; subst. constructor; auto.
Qed.

Lemma pv_du_hasnt : forall hds a y hds' l, defs_update hds a y hds' -> labels_hasnt hds l -> labels_hasnt hds' l.
Proof.
  intros hds a y hds' l H. induction H; intros Hl; unfold labels_hasnt in *; simpl in *.
  - case_if; auto.
  - case_if; auto.
Qed.

Lemma pv_du_ty : forall G (hds : heap_defs) R, ty_defs G hds R ->
  forall a y hds', defs_update hds a y hds' -> forall T0, rec_has R (dec_trm a T0 T0) ->
  G ⊢ trm_var (avar_f y) ∶ T0 -> ty_defs G hds' R.
Proof.
  intros G hds R H. induction H; intros a0 y hds' Hu T0 Hr Hy.
  - inversion Hu; subst.
    + inversion Hr; subst. inversion H; subst; (apply ty_defs_one; constructor; exact Hy).
    + match goal with Hq : defs_update nil _ _ _ |- _ => inversion Hq end.
  - inversion Hu; subst.
    + (* var *)
      inversion Hr; subst.
      * match goal with Hh : rec_has _ _ |- _ => destruct (pg_hds_lookup H Hh) as [o' [Hl _]] end.
        unfold labels_hasnt in H1. 
        assert (Hz : get_labeld (label_of (heap_def_trm a0 o)) ds = Some (heap_def_trm a0 o')) by exact Hl.
        rewrite Hz in H1. discriminate.
      * inversion H0; subst; (eapply ty_defs_cons; [eassumption | constructor; exact Hy | exact H1]).
    + (* push *)
      inversion Hr; subst.
      * econstructor.
        -- eapply IHty_defs; eauto.
        -- auto.
        -- match goal with Hh : defs_update ds _ _ _ |- _ => eapply pv_du_hasnt; [exact Hh | exact H1] end.
      * exfalso. match goal with Hh : defs_update ds _ _ _ |- _ => destruct (pv_du_label Hh) as [o' Hl] end.
        inversion H0; subst;
        (unfold labels_hasnt, labels_has in *; simpl in *; congruence).
Qed.

Lemma pv_effs_label : forall hds x x' l, (x', l) \in from_list (heap_defs_effs x hds) ->
  x' = x /\ get_labeld (label_trm l) hds <> None.
Proof.
  induction hds; intros; simpl in *.
  - rewrite from_list_nil in H. exfalso. eapply in_empty_inv; eauto.
  - destruct a as [A T|b o]; simpl in *.
    + destruct (IHhds _ _ _ H) as [H1 H2]. split; [exact H1|]. simpl. case_if; first [congruence | assumption].
    + destruct o as [z|]; simpl in *.
      * destruct (IHhds _ _ _ H) as [H1 H2]. split; [exact H1|]. simpl. case_if; first [congruence | assumption].
      * rewrite from_list_cons in H. rewrite in_union in H. destruct H as [H|H].
        -- rewrite in_singleton in H. inversion H; subst. split; [reflexivity|]. simpl. case_if; first [congruence | assumption].
        -- destruct (IHhds _ _ _ H) as [H1 H2]. split; [exact H1|]. simpl. case_if; first [congruence | assumption].
Qed.

Lemma pv_du_effs : forall G (hds : heap_defs) R, ty_defs G hds R ->
  forall a y hds', defs_update hds a y hds' -> forall x e,
  e \in from_list (heap_defs_effs x hds') -> e \in from_list (heap_defs_effs x hds) /\ e <> (x, a).
Proof.
  intros G hds R H. induction H; intros a0 y hds' Hu x e He.
  - inversion Hu; subst.
    + simpl in He. rewrite from_list_nil in He. exfalso. eapply in_empty_inv; eauto.
    + match goal with Hq : defs_update nil _ _ _ |- _ => inversion Hq end.
  - inversion Hu; subst.
    + (* var *)
      simpl in He. split.
      * simpl. destruct o; simpl; auto. rewrite from_list_cons, in_union. right; auto.
      * intro Hq; subst. destruct (pv_effs_label _ _ He) as [_ Hn]. apply Hn.
        unfold labels_hasnt in H1. simpl in H1. auto.
    + (* push *)
      match goal with Hh : defs_update ds _ _ _ |- _ => rename Hh into Hdu end.
      destruct (pv_du_label Hdu) as [o' Hl].
      assert (Hne : forall l, get_labeld (label_trm l) ds = None -> l <> a0).
      { intros l Hl0 Hq. subst. unfold labels_has in Hl. simpl in Hl. rewrite Hl in Hl0. discriminate. }
      destruct d as [A T1|b o]; simpl in *.
      * eapply IHty_defs; eauto.
      * destruct o as [z|]; simpl in *.
        -- eapply IHty_defs; eauto.
        -- rewrite from_list_cons, in_union in He. destruct He as [He|He].
           ++ rewrite in_singleton in He. subst. split.
              ** rewrite from_list_cons, in_union. left. rewrite in_singleton. auto.
              ** intro Hq. inversion Hq; subst. apply (Hne _ H1). auto.
           ++ destruct (IHty_defs _ _ _ Hdu _ _ He) as [H3 H4]. split; auto.
              rewrite from_list_cons, in_union. right; auto.
Qed.

(* ===== Pres11 ===== *)

Lemma pv_hc_update : forall G Sg x a y Sg' U hds T0, heap_correspond G Sg -> heap_update Sg x a y Sg' ->
  binds x (typ_bnd U) G -> binds x (item_obj U hds) Sg -> G ⊢ hds ∶ open x U ->
  rec_has (open x U) (dec_trm a T0 T0) -> G ⊢ trm_var (avar_f y) ∶ T0 ->
  heap_correspond G Sg'.
Proof.
  intros G Sg x a y Sg' U hds T0 [H1 H2] Hu Hb Hb2 Hd Hr Hy.
  destruct (pv_hu_x Hu) as [U1 [hds1 [hds' [Hb3 [Hb4 Hdu]]]]].
  assert (Heq : item_obj U1 hds1 = item_obj U hds) by (eapply binds_functional; eauto). inversion Heq; subst.
  split.
  - rewrite (pv_hu_dom Hu). auto.
  - intros z Hz. destruct (classicT (z = x)).
    + subst. eapply ty_item_obj_s; eauto. eapply pv_du_ty; eauto.
    + destruct (pg_item_cases (H2 _ Hz)) as [[l' [T' [Hb5 [Hb6 Hlit]]]] | [U' [hds0 [Hb5 [Hb6 Hd0]]]]].
      * eapply ty_item_lit_s; [exact Hb5 | apply (proj1 (@pv_hu_other _ _ _ _ _ _ (item_lit l') Hu n)); exact Hb6 | exact Hlit].
      * eapply ty_item_obj_s; [exact Hb5 | apply (proj1 (@pv_hu_other _ _ _ _ _ _ (item_obj U' hds0) Hu n)); exact Hb6 | exact Hd0].
Qed.

Lemma pv_wp_mono : forall D (ℰ ℰ' : eff_ctx) z, dom ℰ \c dom ℰ' -> well_pointed D ℰ z -> well_pointed D ℰ' z.
Proof.
  intros. destruct H0 as [H0|[H0 H1]]; [left; auto | right; split; auto].
Qed.

Lemma pv_fsh_tail : forall G D Sg Es x a y Sg', free_sub_heaps G D Sg Es -> heap_update Sg x a y Sg' ->
  x \notin list_dom_union Es -> (well_committed_heap G D Sg -> well_committed_heap G D Sg') ->
  free_sub_heaps G D Sg' Es.
Proof.
  intros G D Sg Es x a y Sg' H Hu. induction H; intros Hx Hwc.
  - constructor. apply Hwc; auto.
  - simpl in Hx. apply notin_union in Hx. destruct Hx as [Hx1 Hx2].
    constructor; auto.
    intros z effs Hb. destruct (H0 _ _ Hb) as [H3 [itm [Hb2 Hfi]]]. split; auto. exists itm. split; auto.
    assert (Hzx : z <> x) by (intro Hq; subst; apply Hx1; eapply pg_binds_dom; eauto).
    apply (proj1 (@pv_hu_other _ _ _ _ _ _ itm Hu Hzx)). auto.
Qed.

Definition upd_ctx (ℰ : eff_ctx) (x : var) (hds : heap_defs) : eff_ctx := ℰ & x ~ heap_defs_effs x hds.

Lemma pv_upd_dom : forall ℰ x hds, x \in dom ℰ -> dom (upd_ctx ℰ x hds) = dom ℰ.
Proof.
  intros. unfold upd_ctx. rewrite dom_push. apply fset_extens; intros z Hz; rewrite in_union in *.
  - destruct Hz as [Hz|Hz]; auto. rewrite in_singleton in Hz. subst. auto.
  - right; auto.
Qed.

Lemma pv_wch_upd_free : forall G D Sg x a y Sg', well_committed_heap G D Sg -> heap_update Sg x a y Sg' ->
  binds x free D -> well_committed_heap G D Sg'.
Proof.
  intros G D Sg x a y Sg' [H1 [H2 H3]] Hu Hf. refine (conj H1 (conj _ _)).
  - rewrite (pv_hu_dom Hu). auto.
  - intros z itm Hb1 Hb2. assert (Hzx : z <> x) by (intro Hq; subst; pose proof (binds_functional Hb1 Hf); discriminate).
    eapply H3; eauto. apply (proj2 (@pv_hu_other _ _ _ _ _ _ itm Hu Hzx)); auto.
Qed.

Lemma pv_wch_upd_committed : forall G D Sg x a y Sg' U hds, well_committed_heap G D Sg -> heap_update Sg x a y Sg' ->
  binds x committed D -> binds y committed D -> binds x (item_obj U hds) Sg ->
  well_committed_heap G D Sg'.
Proof.
  intros G D Sg x a y Sg' U hds [H1 [H2 H3]] Hu Hc Hyc Hbx. refine (conj H1 (conj _ _)).
  - rewrite (pv_hu_dom Hu). auto.
  - intros z itm Hb1 Hb2. destruct (classicT (z = x)).
    + subst. destruct (pv_hu_x Hu) as [U1 [hds1 [hds' [Hb3 [Hb4 Hdu]]]]].
      assert (Heq : item_obj U1 hds1 = item_obj U hds) by (eapply binds_functional; eauto). inversion Heq; subst.
      assert (itm = item_obj U hds') by (eapply binds_functional; eauto). subst.
      pose proof (H3 _ _ Hc Hbx) as Hci. inversion Hci; subst.
      constructor. eapply pv_du_cch; eauto.
    + eapply H3; eauto. apply (proj2 (@pv_hu_other _ _ _ _ _ _ itm Hu n)); auto.
Qed.

Lemma pv_fsh_single_upd : forall ℰ Sg D x a y Sg' U hds hds',
  free_sub_heap ℰ Sg D -> heap_update Sg x a y Sg' -> x \in dom ℰ ->
  binds x (item_obj U hds) Sg -> binds x (item_obj U hds') Sg' -> defs_update hds a y hds' ->
  well_pointed D (upd_ctx ℰ x hds') y ->
  free_sub_heap (upd_ctx ℰ x hds') Sg' D.
Proof.
  intros ℰ Sg D x a y Sg' U hds hds' Hf Hu Hxin Hb1 Hb2 Hdu Hwp.
  assert (Hsub : dom ℰ \c dom (upd_ctx ℰ x hds')) by (rewrite (pv_upd_dom hds' Hxin); intros z Hz; auto).
  intros z effs0 Hb. unfold upd_ctx in Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[Hzx Hb]].
  - subst. split.
    + intros y' a' Hin. destruct (pv_effs_label _ _ Hin) as [E _]. auto.
    + exists (item_obj U hds'). split; auto.
      destruct (pv_dom_binds Hxin) as [effs1 Hbe].
      destruct (Hf _ _ Hbe) as [_ [itm [Hb3 Hfi]]].
      assert (itm = item_obj U hds) by (eapply binds_functional; eauto). subst.
      inversion Hfi; subst. match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree [Hbeff Hwp0]] end.
      constructor. refine (conj Hfree (conj _ _)).
      * unfold upd_ctx. apply binds_push_eq.
      * intros z' Hz'. destruct (pv_du_pts Hdu Hz') as [Hz1|Hz1].
        -- eapply pv_wp_mono; eauto.
        -- subst; auto.
  - destruct (Hf _ _ Hb) as [H1 [itm [Hb3 Hfi]]]. split; auto. exists itm. split.
    + apply (proj1 (@pv_hu_other _ _ _ _ _ _ itm Hu Hzx)); auto.
    + inversion Hfi; subst. match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree [Hbeff Hwp0]] end.
      constructor. refine (conj Hfree (conj _ _)).
      * unfold upd_ctx. apply binds_push_neq; auto.
      * intros z' Hz'. eapply pv_wp_mono; eauto.
Qed.

Lemma pv_wk_vs : forall G D vs vs' (t : trm) i, G ⸴ D ⸴ vs ⊢i t ∶ i -> ok G -> vs \c vs' -> G ⸴ D ⸴ vs' ⊢i t ∶ i.
Proof.
  intros. pose proof (@init_weaken_trm G empty D empty vs t i) as Hw.
  rewrite !concat_empty_r in Hw. specialize (Hw H empty empty vs'). rewrite !concat_empty_r in Hw.
  apply Hw; auto.
  intros z Hz. rewrite dom_empty in Hz. exfalso. eapply in_empty_inv; eauto.
Qed.

Lemma pv_stack_dom : forall G D Es Fs T i effss U, ty_stack G D Es Fs T i effss U ->
  forall ℰ' ℰ ℰs, ok G -> Es = (ℰ :: ℰs)%list -> dom ℰ \c dom ℰ' ->
  ty_stack G D (ℰ' :: ℰs) Fs T i effss U.
Proof.
  intros G D Es Fs T i effss U H. induction H; intros ℰ'' ℰ0 ℰs0 Hok E Hsub; inversion E; subst.
  - constructor. auto.
  - eapply ty_stack_let with (L := L \u dom Gamma).
    + eapply IHty_stack; eauto.
    + intros x Hx. apply H0. notin_solve.
    + intros x Hx. assert (Hxn : x \notin L) by notin_solve.
      eapply pv_wk_vs; [exact (H1 x Hxn) | | apply pv_sub_union_r; auto].
      apply ok_push; auto; try notin_solve.
    + intros x Hx. apply H2. notin_solve.
  - eapply ty_stack_ret_free.
    + eapply IHty_stack; eauto.
    + auto.
    + eapply pv_wk_vs; eauto.
  - destruct (pv_stack_nonempty H) as [ℰ1 [ℰs1 [e1 [es1 [E1 E2]]]]]. subst.
    eapply ty_stack_ret_committed.
    + eapply IHty_stack; eauto. intros z Hz; auto.
    + auto.
    + eapply pv_wk_vs; eauto.
Qed.

(* ===== Pres12 ===== *)

Lemma pv_init_var_cases : forall D vs z i, inert_inits D -> init_var D vs z i ->
  binds z committed D \/ (z \in vs /\ binds z free D).
Proof.
  intros D vs z i HD H. induction H.
  - left; auto.
  - right; auto.
  - exfalso. destruct (HD _ _ H0) as [E|E]; discriminate.
  - auto.
Qed.

Lemma pv_eff_asn : forall x a y effs', ⊢e trm_asn (avar_f x) a (avar_f y) ∶ effs' ->
  effs' = nil \/ effs' = ((x, a) :: nil)%list.
Proof. intros. inversion H; auto. Qed.

Lemma pv_fsh_head_vars : forall G D Sg ℰ ℰs, free_sub_heaps G D Sg (ℰ :: ℰs) ->
  free_sub_heap ℰ Sg D /\ all_notin (dom ℰ) (list_dom_union ℰs) /\ free_sub_heaps G D Sg ℰs.
Proof. intros. inversion H; subst. auto. Qed.

Lemma pv_corr_split : forall ℰ ℰs effs effss, eff_ctx_corr (ℰ :: ℰs) (effs :: effss)%list ->
  eff_ctx_corr ℰs effss /\ eff_ctx_corr_one ℰ effs.
Proof. intros. inversion H; subst. auto. Qed.

Lemma pv_dom_free : forall G D Sg Es x, free_sub_heaps G D Sg Es -> x \in list_dom_union Es -> binds x free D.
Proof.
  intros G D Sg Es x H. induction H; intros Hx; simpl in Hx.
  - exfalso. eapply in_empty_inv; eauto.
  - rewrite in_union in Hx. destruct Hx as [Hx|Hx]; auto.
    destruct (pv_dom_binds Hx) as [effs Hb]. destruct (H0 _ _ Hb) as [_ [itm [_ Hfi]]].
    inversion Hfi; subst. match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree _] end. auto.
Qed.

Lemma pv_corr_one_new : forall (ℰ' : eff_ctx) effs' effs x a ℰ,
  (effs' = nil \/ effs' = ((x, a) :: nil)%list) ->
  eff_ctx_corr_one ℰ (effs' ++ effs)%list ->
  (forall z effs0 e, binds z effs0 ℰ' -> e \in from_list effs0 -> e \in from_list (effs' ++ effs)%list /\ e <> (x, a)) ->
  eff_ctx_corr_one ℰ' effs.
Proof.
  intros ℰ' effs' effs x a ℰ Heff Hone HQ z effs0 Hb e He.
  destruct (HQ _ _ _ Hb He) as [H1 H2].
  destruct Heff as [E|E]; subst; simpl in H1; auto.
  rewrite from_list_cons, in_union in H1. destruct H1 as [H1|H1].
  - rewrite in_singleton in H1. exfalso. auto.
  - auto.
Qed.

Lemma pv_asn : forall G D Es effss Fs Sg U x a y Sg',
  ty_config G D Es effss (trm_asn (avar_f x) a (avar_f y), Fs, Sg) U ->
  heap_update Sg x a y Sg' ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' (trm_var (avar_f y), Fs, Sg') U.
Proof.
  intros G D Es effss Fs Sg U x a y Sg' H Hu.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [Tc [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst.
  destruct (inv_asn Ht) as [S [T' [Hx [Hy Hsub]]]].
  destruct (pg_canon_rcd Hi Hc Hx) as [U1 [hds [T0 [Hb1 [Hb2 [Hd [Hr [H1 H2]]]]]]]].
  destruct (pv_hu_x Hu) as [U2 [hds2 [hds' [Hb3 [Hb4 Hdu]]]]].
  assert (Heq: item_obj U2 hds2 = item_obj U1 hds) by (eapply binds_functional; eauto). inversion Heq; subst.
  assert (HyT0 : G ⊢ trm_var (avar_f y) ∶ T0) by (eapply ty_sub; eauto).
  assert (HyTc : G ⊢ trm_var (avar_f y) ∶ Tc) by (eapply ty_sub; [exact HyT0 | eapply subtyp_trans; eauto]).
  pose proof (pv_hc_update Hc Hu Hb1 Hb2 Hd Hr HyT0) as Hc'.
  destruct (pv_fsh_head_vars Hf) as [Hf1 [Han Hf2]].
  pose proof (pg_free_committed Hf) as Hw.
  destruct (pv_corr_split Hcor) as [Hcor_tail Hone].
  pose proof (pv_eff_asn He) as Heff.
  assert (Hcases : (binds x committed D /\ binds y committed D /\ i = committed) \/
                   (x \in dom ℰ /\ binds x free D /\
                     ((binds y committed D /\ i = committed) \/ (y \in dom ℰ /\ binds y free D /\ i = free)))).
  { destruct (init_asn_inv Hit) as [[E [Hxc Hyc]] | [[ix [Hix [E Hiy]]] | [E [Hix Hiy]]]].
    - left. auto.
    - destruct (pv_init_var_cases HD Hix) as [Hc1|[Hc1 Hc2]].
      + left. split; auto. split; [eapply pv_init_var_committed; eauto | auto].
      + right. split; auto. split; auto. left. split; [eapply pv_init_var_committed; eauto | auto].
    - right. destruct (pv_init_var_free Hix eq_refl) as [A B]. destruct (pv_init_var_free Hiy eq_refl) as [C E'].
      exact (conj A (conj B (or_intror (conj C (conj E' E))))). }
  destruct Hcases as [[Hxc [Hyc Ei]] | [Hxin [Hxf Hy_]]].
  - (* x committed *)
    subst i.
    assert (Hxn : x \notin list_dom_union (ℰ :: ℰs)).
    { intro Hq. pose proof (pv_dom_free Hf Hq) as Hq2. pose proof (binds_functional Hxc Hq2). discriminate. }
    exists (empty : ctx), D, (ℰ :: ℰs)%list, ((nil ++ effs) :: effss')%list.
    rewrite concat_empty_r.
    econstructor.
    + exact Hi.
    + exact HD.
    + exact Hc'.
    + eapply pv_fsh_tail; [exact Hf | exact Hu | exact Hxn | ].
      intros Hwc. eapply pv_wch_upd_committed; eauto.
    + exact Hs.
    + exact HyTc.
    + constructor.
    + constructor. apply init_var_commit. auto.
    + constructor; auto.
      eapply pv_corr_one_new with (ℰ := ℰ) (x := x) (a := a); eauto.
      intros z effs0 e Hb He0. split.
      * apply Hone with (x := z) (effs' := effs0); auto.
      * intro Hq; subst e. 
        destruct (Hf1 _ _ Hb) as [Hv _]. specialize (Hv x a He0). subst z.
        apply Hxn. simpl. rewrite in_union. left. eapply pg_binds_dom; eauto.
  - (* x free in the current frame *)
    assert (Hdomeq : dom (upd_ctx ℰ x hds') = dom ℰ) by (apply pv_upd_dom; auto).
    assert (Hwp : well_pointed D (upd_ctx ℰ x hds') y).
    { destruct Hy_ as [[Hyc E]|[Hyin [Hyf E]]].
      - left; auto.
      - right. split; auto. rewrite Hdomeq. auto. }
    assert (Hxn : x \notin list_dom_union ℰs) by (intro Hq; apply (Han _ Hxin); auto).
    assert (Hold : binds x (heap_defs_effs x hds) ℰ).
    { destruct (pv_dom_binds Hxin) as [effs1 Hbe]. destruct (Hf1 _ _ Hbe) as [_ [itm [Hb5 Hfi]]].
      assert (itm = item_obj U1 hds) by (eapply binds_functional; eauto). subst.
      inversion Hfi; subst. match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree [Hbeff _]] end. auto. }
    exists (empty : ctx), D, ((upd_ctx ℰ x hds') :: ℰs)%list, ((nil ++ effs) :: effss')%list.
    rewrite concat_empty_r.
    econstructor.
    + exact Hi.
    + exact HD.
    + exact Hc'.
    + constructor.
      * rewrite Hdomeq. exact Han.
      * eapply pv_fsh_single_upd; eauto.
      * eapply pv_fsh_tail; [exact Hf2 | exact Hu | exact Hxn | ].
        intros Hwc. eapply pv_wch_upd_free; eauto.
    + eapply pv_stack_dom; [exact Hs | apply inert_ok; exact Hi | reflexivity | ].
      rewrite Hdomeq. intros z Hz; auto.
    + exact HyTc.
    + constructor.
    + constructor. destruct Hy_ as [[Hyc E]|[Hyin [Hyf E]]]; subst.
      * apply init_var_commit. auto.
      * apply init_var_free; auto. rewrite Hdomeq. auto.
    + constructor; auto.
      eapply pv_corr_one_new with (ℰ := ℰ) (x := x) (a := a); eauto.
      intros z effs0 e Hb He0. unfold upd_ctx in Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[Hzx Hb]].
      * subst z effs0. destruct (pv_du_effs Hd Hdu _ He0) as [H3 H4]. split; auto.
        apply Hone with (x := x) (effs' := heap_defs_effs x hds); auto.
      * split.
        -- apply Hone with (x := z) (effs' := effs0); auto.
        -- intro Hq; subst e. destruct (Hf1 _ _ Hb) as [Hv _]. specialize (Hv x a He0). subst z. auto.
Qed.

(* ===== Pres13 ===== *)

Lemma pv_inert_binds : forall G x T, inert G -> binds x T G -> inert_typ T.
Proof.
  intros G x T H. induction H; intros Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb. destruct Hb as [[? ?]|[? ?]]; subst; auto.
Qed.

Lemma pv_open_effs : forall hds k u x, heap_defs_effs x (open_rec k u hds) = heap_defs_effs x hds.
Proof.
  induction hds as [|a hds IH]; intros; auto.
  change (open_rec k u (a :: hds)%list) with (open_rec k u a :: open_rec k u hds)%list.
  destruct a as [A T|b o]; simpl.
  - apply IH.
  - destruct o as [z|]; simpl; [apply IH | rewrite IH; reflexivity].
Qed.

Lemma pv_open_pts : forall hds k u, heap_defs_points_to (open_rec k u hds) = heap_defs_points_to hds.
Proof.
  induction hds as [|a hds IH]; intros; auto.
  change (open_rec k u (a :: hds)%list) with (open_rec k u a :: open_rec k u hds)%list.
  destruct a as [A T|b o]; simpl.
  - apply IH.
  - destruct o as [z|]; simpl; [rewrite IH; reflexivity | apply IH].
Qed.

Lemma pv_open_vars_effs : forall ys hds k x, heap_defs_effs x (open_rec_vars k ys hds) = heap_defs_effs x hds.
Proof.
  induction ys; intros; simpl; auto. rewrite IHys. apply pv_open_effs.
Qed.

Lemma pv_open_vars_pts : forall ys hds k, heap_defs_points_to (open_rec_vars k ys hds) = heap_defs_points_to hds.
Proof.
  induction ys; intros; simpl; auto. rewrite IHys. apply pv_open_pts.
Qed.

Lemma pv_hdefs_effs : forall ds x, heap_defs_effs x (heap_defs_of_defs ds) = def_eff x ds.
Proof.
  induction ds; intros; simpl; auto. destruct a; simpl; auto. rewrite IHds. auto.
Qed.

Lemma pv_hdefs_pts : forall ds, heap_defs_points_to (heap_defs_of_defs ds) = \{}.
Proof.
  induction ds; intros; simpl; auto. destruct a; simpl; auto.
Qed.

Lemma pv_def_eff_var : forall ds x e, e \in from_list (def_eff x ds) -> exists l, e = (x, l).
Proof.
  induction ds; intros; simpl in *.
  - rewrite from_list_nil in H. exfalso. eapply in_empty_inv; eauto.
  - destruct a; simpl in *; eauto.
    rewrite from_list_cons, in_union in H. destruct H as [H|H].
    + rewrite in_singleton in H. eauto.
    + eauto.
Qed.

(* ===== Pres14 ===== *)

Lemma pv_hc_push2 : forall G Sg x T0 itm, heap_correspond G Sg -> ok G -> x # G ->
  ty_item_s (G & x ~ T0) (Sg & x ~ itm) x ->
  heap_correspond (G & x ~ T0) (Sg & x ~ itm).
Proof.
  intros G Sg x T0 itm [H1 H2] Hok HxG Hx.
  split.
  - rewrite !dom_push. rewrite H1. auto.
  - intros y Hy. rewrite dom_push in Hy. rewrite in_union in Hy. destruct Hy as [Hy|Hy].
    + rewrite in_singleton in Hy. subst. auto.
    + assert (Hyx : y <> x) by (intro Hq; subst; auto).
      destruct (pg_item_cases (H2 _ Hy)) as [[l' [T' [Hb1 [Hb2 Hlit]]]] | [U [hds [Hb1 [Hb2 Hd]]]]].
      * eapply ty_item_lit_s.
        -- apply binds_push_neq; eauto.
        -- apply binds_push_neq; eauto.
        -- exact (pv_wk_lit T0 Hlit Hok HxG).
      * eapply ty_item_obj_s.
        -- apply binds_push_neq; eauto.
        -- apply binds_push_neq; eauto.
        -- pose proof (@weaken_hdefs G empty hds (open y U)) as Hw. rewrite concat_empty_r in Hw.
           specialize (Hw Hd (x ~ T0)). rewrite concat_empty_r in Hw. apply Hw. apply ok_push; auto.
Qed.

Lemma pv_cch_push_gen : forall D hds x j, x # D -> committed_heap_defs D hds -> committed_heap_defs (D & x ~ j) hds.
Proof. intros. apply pv_cch_push; auto. Qed.

Lemma pv_chi_push_gen : forall G D itm x T0 j, committed_heap_item G D itm -> ok G -> x # G -> x # D ->
  committed_heap_item (G & x ~ T0) (D & x ~ j) itm.
Proof.
  intros. inversion H; subst.
  - constructor. pose proof (@commit_weaken_lit G empty D empty l) as Hw. rewrite !concat_empty_r in Hw.
    match goal with Hq : _ ⸴ _ ⊢c l |- _ => specialize (Hw Hq (x ~ T0) (x ~ j)) end. rewrite !concat_empty_r in Hw. apply Hw.
    + apply ok_push; auto.
    + intros z Hz. rewrite dom_single in Hz. rewrite in_singleton in Hz. subst. auto.
  - constructor. apply pv_cch_push; auto.
Qed.

Lemma pv_wch_push_free : forall G D Sg x T0 itm, well_committed_heap G D Sg -> ok G -> x # G -> x # D -> x # Sg ->
  well_committed_heap (G & x ~ T0) (D & x ~ free) (Sg & x ~ itm).
Proof.
  intros G D Sg x T0 itm [H1 [H2 H3]] Hok HxG HxD HxS.
  refine (conj _ (conj _ _)).
  - rewrite !dom_push. rewrite H1. auto.
  - rewrite !dom_push. rewrite H2. auto.
  - intros y itm' Hb1 Hb2. apply binds_push_inv in Hb1. destruct Hb1 as [[? ?]|[? ?]].
    + discriminate.
    + apply binds_push_neq_inv in Hb2; auto. apply pv_chi_push_gen; auto. eapply H3; eauto.
Qed.

Lemma pv_fsh_push_free : forall G D Sg Es x T0 itm, free_sub_heaps G D Sg Es -> ok G -> x # G -> x # D -> x # Sg ->
  free_sub_heaps (G & x ~ T0) (D & x ~ free) (Sg & x ~ itm) Es.
Proof.
  intros G D Sg Es x T0 itm H. induction H; intros Hok HxG HxD HxS.
  - constructor. apply pv_wch_push_free; auto.
  - constructor; auto. apply pv_fsh_push_single; auto.
Qed.

(** extending the current frame with a new free object *)
Lemma pv_fhi_ext : forall D (ℰ ℰ' : eff_ctx) y itm x j, free_heap_item D ℰ y itm -> x # D -> y <> x ->
  (forall effs, binds y effs ℰ -> binds y effs ℰ') -> dom ℰ \c dom ℰ' ->
  free_heap_item (D & x ~ j) ℰ' y itm.
Proof.
  intros. inversion H; subst.
  match goal with Hq : free_heap_defs _ _ _ _ |- _ => destruct Hq as [Hfree [Hbeff Hwp]] end.
  constructor. refine (conj _ (conj _ _)).
  - apply binds_push_neq; auto.
  - apply H2; auto.
  - intros z Hz. destruct (Hwp z Hz) as [Hz1|[Hz1 Hz2]].
    + left. apply binds_push_neq; auto. intro Hq. subst. apply (binds_fresh_inv Hz1 H0).
    + right. split; auto. apply binds_push_neq; auto. intro Hq. subst. apply (binds_fresh_inv Hz2 H0).
Qed.

(* ===== Pres15 ===== *)

Lemma pv_inits_forall2 : forall ys (avs : avars), vars_of_avars ys avs -> forall G D V is',
  G ⸴ D ⸴ V ⊢i avs :: is' -> List.Forall2 (fun y i => init_var D V y i) ys is'.
Proof.
  intros ys avs Hv. induction Hv; intros G D V is' H.
  - inversion H; subst. constructor.
  - inversion H; subst. constructor.
    + eapply init_var_of_init_typ; eauto.
    + eapply IHHv; eauto.
Qed.

Lemma pv_commit_forall2 : forall ys (avs : avars), vars_of_avars ys avs -> forall G D V is',
  G ⸴ D ⊢c avs -> all_comm_unspec is' -> length ys = length is' ->
  List.Forall2 (fun y i => init_var D V y i) ys is'.
Proof.
  intros ys avs Hv. induction Hv; intros G D V is' Hc Hu Hl.
  - destruct is'; simpl in Hl; try discriminate. constructor.
  - destruct is'; simpl in Hl; try discriminate. inversion Hu; subst.
    inversion Hc; subst.
    constructor.
    + match goal with Hq : _ ⸴ _ ⊢c trm_var (avar_f x) |- _ => inversion Hq; subst end.
      destruct H1 as [E|E]; subst.
      * apply init_var_commit; auto.
      * eapply init_var_sub; [apply init_var_commit; eauto | constructor].
    + eapply IHHv; eauto.
Qed.

(* ===== Pres16 ===== *)

Lemma pv_vars_fun : forall xs avs, vars_of_avars xs avs -> forall ys, vars_of_avars ys avs -> xs = ys.
Proof.
  intros xs avs H. induction H; intros ys Hy; inversion Hy; subst; auto.
  f_equal. apply IHvars_of_avars; auto.
Qed.

Lemma pv_forall2_notin : forall G x ys (Ts : list typ), x # G ->
  List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) ys Ts -> x \notin from_list ys.
Proof.
  intros G x ys Ts Hx H. induction H.
  - rewrite from_list_nil. apply notin_empty.
  - rewrite from_list_cons. apply notin_union. split; auto.
    rewrite notin_singleton. intro Hq. subst. apply Hx. eapply ty_var_in_dom; eauto.
Qed.

Lemma pv_forall2_len : forall (A B : Type) (P : A -> B -> Prop) xs ys, List.Forall2 P xs ys -> length xs = length ys.
Proof. intros. induction H; simpl; auto. Qed.

Lemma pv_hdefs_open_vars : forall (ds : defs) ys, 
  open_rec_vars 0 ys (heap_defs_of_defs ds) = heap_defs_of_defs (open_rec_vars 0 ys ds).
Proof. intros. apply open_vars_hdefs. Qed.

Lemma pv_new_common : forall G Sg c avs Ts is' T ds t Tc ys,
  forall Hi : inert G,
  heap_correspond G Sg -> binds c (item_lit (lit_con Ts is' T ds t)) Sg -> G ⊢ trm_new (avar_f c) avs ∶ Tc -> vars_of_avars ys avs ->
  binds c (typ_con Ts is' T) G /\ G ⊢ typ_bnd (open_rec_vars 1 ys T) <: Tc /\
  List.Forall2 (fun y T0 => G ⊢ trm_var (avar_f y) ∶ T0) ys (to_list Ts) /\
  (exists L T', 
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
        G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T ⊢ open_vars (x :: ys) ds ∶ open_vars (x :: ys) T) /\
    (forall x ys, length ys = length_s Ts -> fresh L (S (length ys)) (x :: ys) ->
        G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T ⊢ open_vars (x :: ys) t ∶ open_vars (x :: ys) T')) /\
  length ys = length_s Ts.
Proof.
  intros G Sg c avs Ts is' T ds t Tc ys Hi Hc Hb Ht Hv.
  destruct (inv_new Ht) as [xs [Ts1 [is1 [T1 [Hc1 [Hav [Hxs Hsub]]]]]]].
  assert (xs = ys) by (eapply pv_vars_fun; eauto). subst xs.
  pose proof (var_con_inv Hi Hc1) as Hbc.
  destruct (pg_canon_con Hi Hc Hc1) as [ds1 [t1 [Hb1 Hlit1]]].
  assert (Heq : item_lit (lit_con Ts1 is1 T1 ds1 t1) = item_lit (lit_con Ts is' T ds t)) by (eapply binds_functional; eauto).
  inversion Heq; subst.
  destruct (inv_lit_con Hlit1) as [_ [L [T' [H1 H2]]]].
  refine (conj Hbc (conj Hsub (conj _ (conj _ _)))).
  - eapply avars_forall2; eauto.
  - exists L, T'. auto.
  - eapply pg_avars_len; eauto.
Qed.

(* ===== Pres16b ===== *)

Lemma pv_in_app_l : forall (l1 l2 : list effect) e, e \in from_list l1 -> e \in from_list (l1 ++ l2)%list.
Proof.
  induction l1; intros; simpl in *.
  - rewrite from_list_nil in H. exfalso. eapply in_empty_inv; eauto.
  - rewrite from_list_cons, in_union in *. destruct H as [H|H]; [left; auto | right; apply IHl1; auto].
Qed.

Lemma pv_in_app_r : forall (l1 l2 : list effect) e, e \in from_list l2 -> e \in from_list (l1 ++ l2)%list.
Proof.
  induction l1; intros; simpl in *; auto.
  rewrite from_list_cons, in_union. right. apply IHl1; auto.
Qed.

Lemma pv_forall2_vs : forall D (V V' : vars) ys is', List.Forall2 (fun y i => init_var D V y i) ys is' -> V \c V' ->
  List.Forall2 (fun y i => init_var D V' y i) ys is'.
Proof.
  intros D V V' ys is' H Hs. induction H; constructor; auto.
  clear H0 IHForall2. induction H.
  - apply init_var_commit; auto.
  - apply init_var_free; auto.
  - apply init_var_unspec; auto.
  - eapply init_var_sub; eauto.
Qed.

(** a freshly allocated object with no initialised field *)
Lemma pv_fsh_new : forall D (ℰ : eff_ctx) Sg x U (ds : defs) ys,
  ℰ = x ~ def_eff x ds -> binds x free D -> 
  binds x (item_obj U (open_vars (x :: ys) (heap_defs_of_defs ds))) Sg ->
  free_sub_heap ℰ Sg D.
Proof.
  intros D ℰ Sg x U ds ys Hℰ Hf Hb z effs0 Hbz. subst ℰ.
  apply binds_single_inv in Hbz. destruct Hbz as [? ?]; subst z effs0. split.
  - intros y' a' Hin. destruct (pv_def_eff_var _ _ Hin) as [l E]. inversion E; auto.
  - exists (item_obj U (open_vars (x :: ys) (heap_defs_of_defs ds))). split; auto.
    constructor. refine (conj Hf (conj _ _)).
    + rewrite pv_open_vars_effs, pv_hdefs_effs. apply binds_single_eq.
    + intros z Hz. rewrite pv_open_vars_pts, pv_hdefs_pts in Hz. exfalso. eapply in_empty_inv; eauto.
Qed.

Lemma pv_new_obj_item : forall D' (ℰ' : eff_ctx) x U (ds : defs) ys,
  binds x free D' -> binds x (def_eff x ds) ℰ' ->
  free_heap_item D' ℰ' x (item_obj U (open_vars (x :: ys) (heap_defs_of_defs ds))).
Proof.
  intros. constructor. refine (conj H (conj _ _)).
  - rewrite pv_open_vars_effs, pv_hdefs_effs. auto.
  - intros z Hz. rewrite pv_open_vars_pts, pv_hdefs_pts in Hz. exfalso. eapply in_empty_inv; eauto.
Qed.

Lemma pv_new_effs_vars : forall (ds : defs) x, forall y' a', (y', a') \in from_list (def_eff x ds) -> y' = x.
Proof. intros. destruct (pv_def_eff_var _ _ H) as [l E]. inversion E; auto. Qed.

(* ===== Pres17 ===== *)

Lemma pv_new : forall G D Es effss Fs Sg U c avs Ts is' T ds t x ys,
  ty_config G D Es effss (trm_new (avar_f c) avs, Fs, Sg) U ->
  x # Sg -> binds c (item_lit (lit_con Ts is' T ds t)) Sg -> length ys = length_s Ts -> vars_of_avars ys avs ->
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss'
     (open_vars (x :: ys) t, (frame_ret x :: Fs)%list,
      Sg & x ~ item_obj (open_rec_vars 1 ys T) (open_vars (x :: ys) (heap_defs_of_defs ds))) U.
Proof.
  intros G D Es effss Fs Sg U c avs Ts is' T ds t x ys H Hx Hb Hlen Hv.
  destruct (pv_inv H) as [ℰ [ℰs [effs' [effs [effss' [Tc [i [E1 [E2 [Hi [HD [Hc [Hf [Hs [Ht [He [Hit Hcor]]]]]]]]]]]]]]]]].
  subst. pose proof (pv_eff_ignore_new He); subst effs'.
  destruct (pv_new_common Hi Hc Hb Ht Hv) as [Hbc [Hsub [Hfor [[L [T' [Hds Htm]]] Hlen2]]]].
  destruct (init_new_inv Hit) as [Ts2 [is2 [T2 [Hbcomm [Hc2 Hcase]]]]].
  pose proof (var_con_inv Hi Hc2) as Hbc2.
  assert (Heq : typ_con Ts2 is2 T2 = typ_con Ts is' T) by (eapply binds_functional; eauto). inversion Heq; subst.
  pose proof (pg_free_committed Hf) as Hw.
  destruct Hw as [Hw1 [Hw2 Hw3]].
  pose proof (Hw3 _ _ Hbcomm Hb) as Hci. inversion Hci; subst.
  match goal with Hq : _ ⸴ _ ⊢c lit_con _ _ _ _ _ |- _ => destruct (commit_lit_con_inv Hq) as [L2 [i0 [Hleni [Hef Hinit]]]] end.
  assert (HxG : x # G) by (destruct Hc as [Hc1 _]; rewrite Hc1; auto).
  assert (HxD : x # D) by (rewrite Hw2; auto). 
  assert (Hokk := inert_ok Hi).
  assert (Hrec : record_type T).
  { pose proof (pv_inert_binds Hi Hbc) as Hit'. inversion Hit'; subst; auto. }
  assert (HxN : x \notin from_list ys) by (eapply pv_forall2_notin; eauto).
  set (U0 := open_rec_vars 1 ys T).
  assert (Hrec0 : record_type U0) by (apply record_type_open_vars; auto).
  assert (Hbody : G & x ~ typ_bnd U0 ⊢ open_vars (x :: ys) t ∶ open_vars (x :: ys) T').
  { eapply con_inst_trm; eauto. }
  assert (Hdefs : G & x ~ typ_bnd U0 ⊢ open_vars (x :: ys) ds ∶ open x U0).
  { eapply con_inst_defs; eauto. }
  assert (Hhd : G & x ~ typ_bnd U0 ⊢ open_vars (x :: ys) (heap_defs_of_defs ds) ∶ open x U0).
  { rewrite open_vars_hdefs. apply defs_to_hdefs. auto. }
  destruct (@has_effs_con_inst L2 Ts ds t Hef x ys Hlen HxN) as [effs_b [Hefb Heqb]].
  assert (Hxty : G & x ~ typ_bnd U0 ⊢ trm_var (avar_f x) ∶ Tc).
  { eapply ty_sub; [apply ty_var; apply binds_push_eq | apply pv_wk_sub; auto]. }
  assert (HitemN : ty_item_s (G & x ~ typ_bnd U0) (Sg & x ~ item_obj U0 (open_vars (x :: ys) (heap_defs_of_defs ds))) x).
  { eapply ty_item_obj_s; [apply binds_push_eq | apply binds_push_eq | exact Hhd]. }
  assert (Heffs : heap_defs_effs x (open_vars (x :: ys) (heap_defs_of_defs ds)) = def_eff x ds).
  { rewrite pv_open_vars_effs, pv_hdefs_effs. auto. }
  assert (Hpts : heap_defs_points_to (open_vars (x :: ys) (heap_defs_of_defs ds)) = \{}).
  { rewrite pv_open_vars_pts, pv_hdefs_pts. auto. }
  destruct Hcase as [[Ei Hfreeargs] | [Ei [Hall Hcavs]]].
  - (* free object created in the current frame *)
    subst i.
    set (ℰ' := ℰ & x ~ def_eff x ds).
    assert (Hdom' : dom ℰ' = \{x} \u dom ℰ) by (unfold ℰ'; rewrite dom_push; auto).
    assert (Hxin : x \in dom ℰ') by (rewrite Hdom'; rewrite in_union; left; rewrite in_singleton; auto).
    assert (Hsubdom : dom ℰ \c dom ℰ') by (rewrite Hdom'; intros z Hz; rewrite in_union; right; auto).
    assert (Hxn : x \notin list_dom_union (ℰ :: ℰs)).
    { intro Hq. pose proof (pv_dom_free Hf Hq) as Hq2. exact (binds_fresh_inv Hq2 HxD). }
    destruct (pv_fsh_head_vars Hf) as [Hf1 [Han Hf2]].
    destruct (pv_corr_split Hcor) as [Hcor_tail Hone].
    assert (HxfreeN : binds x free (D & x ~ free)) by apply binds_push_eq.
    assert (Hbx : binds x (item_obj U0 (open_vars (x :: ys) (heap_defs_of_defs ds))) (Sg & x ~ item_obj U0 (open_vars (x :: ys) (heap_defs_of_defs ds))))
      by apply binds_push_eq.
    exists (x ~ typ_bnd U0), (D & x ~ free), (ℰ' :: ℰs)%list, ((effs_b ++ effs) :: effss')%list.
    econstructor.
    + apply inert_all; auto. constructor. exact Hrec0.
    + apply pv_inits_push; auto.
    + apply pv_hc_push2; auto.
    + constructor.
      * intros z Hz Hq. rewrite Hdom' in Hz. rewrite in_union in Hz. destruct Hz as [Hz|Hz].
        -- rewrite in_singleton in Hz. subst z. apply Hxn. simpl. rewrite in_union. right; auto.
        -- apply (Han _ Hz). auto.
      * intros z effs0 Hbz. unfold ℰ' in Hbz. apply binds_push_inv in Hbz. destruct Hbz as [[? ?]|[Hzx Hbz]].
        -- subst z effs0. split; [apply pv_new_effs_vars | exists (item_obj U0 (open_vars (x :: ys) (heap_defs_of_defs ds))); split; [apply binds_push_eq | eapply pv_new_obj_item; [apply binds_push_eq | unfold ℰ'; apply binds_push_eq]]].
        -- destruct (Hf1 _ _ Hbz) as [H1 [itm [Hb3 Hfi]]]. split; auto. exists itm. split.
           ++ apply binds_push_neq; auto.
           ++ eapply pv_fhi_ext; [exact Hfi | exact HxD | exact Hzx | intros e0 Hbe; unfold ℰ'; apply binds_push_neq; auto | exact Hsubdom].
      * apply pv_fsh_push_free; auto.
    + eapply ty_stack_ret_free.
      * eapply pv_stack_weak; [exact Hs | exact Hokk | exact HxG | exact HxD | reflexivity | exact Hsubdom].
      * exact Hxty.
      * constructor. apply init_var_free; auto.
    + exact Hbody.
    + exact Hefb.
    + eapply init_con_inst with (L := L2) (vs' := dom ℰ'); eauto.
      * eapply pv_forall2_vs; [eapply pv_inits_forall2; eauto | exact Hsubdom].
    + constructor; auto.
      intros z effs0 Hbz e He0. unfold ℰ' in Hbz. apply binds_push_inv in Hbz. destruct Hbz as [[? ?]|[Hzx Hbz]].
      * subst z effs0. apply pv_in_app_l. rewrite <- Heqb. auto.
      * apply pv_in_app_r. specialize (Hone _ _ Hbz e He0). simpl in Hone. auto.
  - (* committed: a fresh frame for the new object *)
    subst i.
    set (ℰn := x ~ def_eff x ds).
    assert (Hdomn : dom ℰn = \{x}) by (unfold ℰn; apply dom_single).
    assert (Hxin : x \in dom ℰn) by (rewrite Hdomn; rewrite in_singleton; auto).
    assert (Hxn : x \notin list_dom_union (ℰ :: ℰs)).
    { intro Hq. pose proof (pv_dom_free Hf Hq) as Hq2. exact (binds_fresh_inv Hq2 HxD). }
    assert (HxfreeN : binds x free (D & x ~ free)) by apply binds_push_eq.
    exists (x ~ typ_bnd U0), (D & x ~ free), (ℰn :: ℰ :: ℰs)%list, ((effs_b ++ nil) :: effs :: effss')%list.
    econstructor.
    + apply inert_all; auto. constructor. exact Hrec0.
    + apply pv_inits_push; auto.
    + apply pv_hc_push2; auto.
    + constructor.
      * intros z Hz Hq. rewrite Hdomn in Hz. rewrite in_singleton in Hz. subst z. apply Hxn. exact Hq.
      * intros z effs0 Hbz. unfold ℰn in Hbz. apply binds_single_inv in Hbz. destruct Hbz as [? ?]. subst z effs0.
        split; [apply pv_new_effs_vars | exists (item_obj U0 (open_vars (x :: ys) (heap_defs_of_defs ds))); split; [apply binds_push_eq | eapply pv_new_obj_item; [apply binds_push_eq | unfold ℰn; apply binds_single_eq]]].
      * apply pv_fsh_push_free; auto.
    + eapply ty_stack_ret_committed.
      * eapply pv_stack_weak; [exact Hs | exact Hokk | exact HxG | exact HxD | reflexivity | intros z Hz; auto].
      * exact Hxty.
      * constructor. apply init_var_free; auto.
    + exact Hbody.
    + exact Hefb.
    + eapply init_con_inst with (L := L2) (vs' := dom ℰn); eauto.
      * eapply pv_commit_forall2; eauto. rewrite Hlen. rewrite Hleni. auto.
    + constructor; auto.
      intros z effs0 Hbz e He0. unfold ℰn in Hbz. apply binds_single_inv in Hbz. destruct Hbz as [? ?]. subst z effs0.
      apply pv_in_app_l. rewrite <- Heqb. auto.
Qed.

(* ===== Pres18 ===== *)

Theorem preservation : forall Gamma Delta ℰs effss c c' U,
    ty_config Gamma Delta ℰs effss c U ->
    c ↦ c' ->
    exists Gamma' Delta' ℰs' effss', ty_config (Gamma & Gamma') Delta' ℰs' effss' c' U.
Proof.
  intros Gamma Delta ℰs effss c c' U H Hr.
  destruct Hr.
  - eapply pv_sel; eauto.
  - eapply pv_asn; eauto.
  - eapply pv_app; eauto.
  - eapply pv_let_lit; eauto.
  - eapply pv_new; eauto.
  - eapply pv_return; eauto.
  - eapply pv_let_var; eauto.
  - eapply pv_let_sta; eauto.
Qed.

(* ===== Prog2 ===== *)

Theorem progress: forall Gamma Delta ℰs Es t s Sigma T,
    ty_config Gamma Delta ℰs Es (t ; s; Sigma) T ->
    answer (t; s; Sigma) \/
    exists s' Sigma' t', (t; s; Sigma) ↦ (t'; s'; Sigma').
Proof.
  intros Gamma Delta ℰs Es t s Sigma T H.
  inversion H; subst.
  match goal with
  | Hi : inert Gamma, Hc : heap_correspond Gamma Sigma, Hf : free_sub_heaps _ _ _ _, Ht : Gamma ⊢ t ∶ _, Hit : _ ⸴ _ ⸴ _ ⊢i t ∶ _ |- _ =>
    assert (Hw := pg_free_committed Hf);
    destruct t as [a | | | | | |]; 
    [ pose proof (ty_trm_lf Ht) as Hlf; simpl in Hlf; destruct Hlf as [x ?]; subst a;
      destruct s as [|F s0]; [left; constructor | right; destruct F; eexists _, _, _; constructor]
    | right; eapply pg_core; eauto; discriminate .. ]
  end.
Qed.

