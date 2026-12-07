Set Implicit Arguments.

Require Import LibExtra.

Require Import AbstractSyntax Typing GeneralTyping RecordTypes InertTypes DefRecordInertTyping OperationalSemantics Effects Initialization InitTyping ConfigTyping.


Require Import HeapCorrespondence FreeSubHeapStack StackTyping FreeItems CommittedSubHeap FreeSubHeapSingle EffectCorrespondence InertInitContexts HeapUpdate InitLookup HeapEffects HeapDefsPointsTo WellPointed.
From Stdlib Require Import Lia.


Scheme typ_mut := Induction for typ Sort Prop
with typs_mut := Induction for typs Sort Prop
with dec_mut := Induction for dec Sort Prop.
Combined Scheme typ_mutind from typ_mut, typs_mut, dec_mut.

Scheme trm_mut := Induction for trm Sort Prop
with lit_mut := Induction for lit Sort Prop.
Combined Scheme trm_mutind from trm_mut, lit_mut.

(** * Renaming *)

Definition rn_avar (f : var -> var) (a : avar) : avar :=
  match a with
  | avar_b n => avar_b n
  | avar_f x => avar_f (f x)
  end.

Fixpoint rn_typ (f : var -> var) (T : typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (rn_dec f D)
  | typ_and T1 T2 => typ_and (rn_typ f T1) (rn_typ f T2)
  | typ_sel a L => typ_sel (rn_avar f a) L
  | typ_bnd T1 => typ_bnd (rn_typ f T1)
  | typ_all T1 T2 => typ_all (rn_typ f T1) (rn_typ f T2)
  | typ_con Ts is' T1 => typ_con (rn_typs f Ts) is' (rn_typ f T1)
  end
with rn_typs (f : var -> var) (Ts : typs) : typs :=
  match Ts with
  | typs_nil => typs_nil
  | typs_cons T Ts => typs_cons (rn_typ f T) (rn_typs f Ts)
  end
with rn_dec (f : var -> var) (D : dec) : dec :=
  match D with
  | dec_typ L T U => dec_typ L (rn_typ f T) (rn_typ f U)
  | dec_trm m T U => dec_trm m (rn_typ f T) (rn_typ f U)
  end.

Definition rn_def (f : var -> var) (d : def) : def :=
  match d with
  | def_typ L T => def_typ L (rn_typ f T)
  | def_trm m => def_trm m
  end.

Definition rn_defs (f : var -> var) (ds : defs) : defs := List.map (rn_def f) ds.

Definition rn_avars (f : var -> var) (avs : avars) : avars := List.map (rn_avar f) avs.

Fixpoint rn_trm (f : var -> var) (t : trm) : trm :=
  match t with
  | trm_var a => trm_var (rn_avar f a)
  | trm_sel a m => trm_sel (rn_avar f a) m
  | trm_app a b => trm_app (rn_avar f a) (rn_avar f b)
  | trm_let T t1 t2 => trm_let (rn_typ f T) (rn_trm f t1) (rn_trm f t2)
  | trm_lit T l t1 => trm_lit (rn_typ f T) (rn_lit f l) (rn_trm f t1)
  | trm_asn a m b => trm_asn (rn_avar f a) m (rn_avar f b)
  | trm_new a avs => trm_new (rn_avar f a) (rn_avars f avs)
  end
with rn_lit (f : var -> var) (l : lit) : lit :=
  match l with
  | lit_fun T t => lit_fun (rn_typ f T) (rn_trm f t)
  | lit_con Ts is' T ds t =>
    lit_con (rn_typs f Ts) is' (rn_typ f T) (rn_defs f ds) (rn_trm f t)
  end.

(** * Free variables *)

Definition fv_av (a : avar) : vars :=
  match a with
  | avar_b _ => \{}
  | avar_f x => \{x}
  end.

Definition fv_defs (ds : defs) : vars :=
  List.fold_right (fun d acc => fv_def d \u acc) \{} ds.

Definition fv_avs (avs : avars) : vars :=
  List.fold_right (fun a acc => fv_av a \u acc) \{} avs.

Fixpoint fv_trm (t : trm) : vars :=
  match t with
  | trm_var a => fv_av a
  | trm_sel a m => fv_av a
  | trm_app a b => fv_av a \u fv_av b
  | trm_let T t1 t2 => fv_typ T \u fv_trm t1 \u fv_trm t2
  | trm_lit T l t1 => fv_typ T \u fv_lit l \u fv_trm t1
  | trm_asn a m b => fv_av a \u fv_av b
  | trm_new a avs => fv_av a \u fv_avs avs
  end
with fv_lit (l : lit) : vars :=
  match l with
  | lit_fun T t => fv_typ T \u fv_trm t
  | lit_con Ts is' T ds t => fv_typs Ts \u fv_typ T \u fv_defs ds \u fv_trm t
  end.

Definition fv_ctx (G : ctx) : vars := fv_in_values fv_typ G.

Definition fv_effs (E : effects) : vars :=
  List.fold_right (fun e acc => \{fst e} \u acc) \{} E.

(** * Lengths *)

Lemma len_rn_typs : forall f Ts, length_s (rn_typs f Ts) = length_s Ts.
Proof.
  intros f Ts. induction Ts; simpl in *; auto.
Qed.

Lemma len_open_typs : forall k z Ts, length_s (open_rec_typs k z Ts) = length_s Ts.
Proof.
  intros k z Ts. induction Ts; simpl in *; auto.
Qed.

Lemma to_list_rn_typs : forall f Ts,
    to_list (rn_typs f Ts) = List.map (rn_typ f) (to_list Ts).
Proof.
  intros f Ts. induction Ts; simpl in *; auto. f_equal. auto.
Qed.

(** * Renaming commutes with opening *)

Lemma rn_open_avar : forall f k z a,
    rn_avar f (open_rec k z a) = open_rec k (f z) (rn_avar f a).
Proof.
  intros. destruct a; simpl; auto. case_if; auto.
Qed.

Lemma rn_open_typ_mut : forall f z,
    (forall T k, rn_typ f (open_rec_typ k z T) = open_rec_typ k (f z) (rn_typ f T)) /\
    (forall Ts k, rn_typs f (open_rec_typs k z Ts) = open_rec_typs k (f z) (rn_typs f Ts)) /\
    (forall D k, rn_dec f (open_rec_dec k z D) = open_rec_dec k (f z) (rn_dec f D)).
Proof.
  intros f z. apply typ_mutind; intros; simpl; try f_equal; auto.
  - apply rn_open_avar.
  - rewrite len_rn_typs. auto.
Qed.

Lemma rn_open_typ : forall f z k T,
    rn_typ f (open_rec k z T) = open_rec k (f z) (rn_typ f T).
Proof. intros. apply rn_open_typ_mut. Qed.

Lemma rn_open_typs : forall f z k Ts,
    rn_typs f (open_rec k z Ts) = open_rec k (f z) (rn_typs f Ts).
Proof. intros. apply rn_open_typ_mut. Qed.

Lemma rn_open_dec : forall f z k D,
    rn_dec f (open_rec_dec k z D) = open_rec_dec k (f z) (rn_dec f D).
Proof. intros. apply rn_open_typ_mut. Qed.

Lemma rn_open_def : forall f z k d,
    rn_def f (open_rec k z d) = open_rec k (f z) (rn_def f d).
Proof.
  intros. destruct d; simpl; auto. f_equal. apply rn_open_typ.
Qed.

Lemma rn_open_defs : forall f z k ds,
    rn_defs f (open_rec k z ds) = open_rec k (f z) (rn_defs f ds).
Proof.
  intros. induction ds; simpl in *; auto. f_equal; auto. apply rn_open_def.
Qed.

Lemma rn_open_avars : forall f z k avs,
    rn_avars f (open_rec k z avs) = open_rec k (f z) (rn_avars f avs).
Proof.
  intros. induction avs; simpl in *; auto. f_equal; auto. apply rn_open_avar.
Qed.

Lemma rn_open_trm_mut : forall f z,
    (forall t k, rn_trm f (open_rec_trm k z t) = open_rec_trm k (f z) (rn_trm f t)) /\
    (forall l k, rn_lit f (open_rec_lit k z l) = open_rec_lit k (f z) (rn_lit f l)).
Proof.
  intros f z. apply trm_mutind; intros; simpl;
    repeat rewrite rn_open_avar; repeat rewrite rn_open_typ;
    repeat rewrite rn_open_avars; f_equal; auto.
  all: try rewrite len_rn_typs; auto using rn_open_typs, rn_open_typ, rn_open_defs.
Qed.

Lemma rn_open_trm : forall f z k t,
    rn_trm f (open_rec k z t) = open_rec k (f z) (rn_trm f t).
Proof. intros. apply rn_open_trm_mut. Qed.

Lemma rn_open_lit : forall f z k l,
    rn_lit f (open_rec_lit k z l) = open_rec_lit k (f z) (rn_lit f l).
Proof. intros. apply rn_open_trm_mut. Qed.

Lemma rn_open_vars_gen : forall {A} `{Openable A} (r : A -> A) f,
    (forall k z X, r (open_rec k z X) = open_rec k (f z) (r X)) ->
    forall zs k X, r (open_rec_vars k zs X) = open_rec_vars k (List.map f zs) (r X).
Proof.
  intros A O r f Hr zs. induction zs; intros; simpl; auto.
  rewrite IHzs. rewrite Hr. auto.
Qed.

Lemma rn_open_vars_typ : forall f zs k T,
    rn_typ f (open_rec_vars k zs T) = open_rec_vars k (List.map f zs) (rn_typ f T).
Proof. intros. apply rn_open_vars_gen. intros. apply rn_open_typ. Qed.

Lemma rn_open_vars_defs : forall f zs k ds,
    rn_defs f (open_rec_vars k zs ds) = open_rec_vars k (List.map f zs) (rn_defs f ds).
Proof. intros. apply rn_open_vars_gen. intros. apply rn_open_defs. Qed.

Lemma rn_open_vars_trm : forall f zs k t,
    rn_trm f (open_rec_vars k zs t) = open_rec_vars k (List.map f zs) (rn_trm f t).
Proof. intros. apply rn_open_vars_gen. intros. apply rn_open_trm. Qed.

(** * Renaming with no effect on free variables *)

Definition fixes (f : var -> var) (L : vars) := forall z, z \in L -> f z = z.

Lemma fixes_union : forall f L1 L2, fixes f (L1 \u L2) -> fixes f L1 /\ fixes f L2.
Proof.
  unfold fixes. intros. split; intros; apply H; rewrite in_union; auto.
Qed.

Ltac fixes_split :=
  repeat match goal with
         | H : fixes _ (_ \u _) |- _ => apply fixes_union in H; destruct H
         end.

Lemma rn_avar_fix : forall f a, fixes f (fv_av a) -> rn_avar f a = a.
Proof.
  intros. destruct a; simpl in *; auto. f_equal. apply H. apply in_singleton_self.
Qed.

Lemma rn_typ_fix_mut : forall f,
    (forall T, fixes f (fv_typ T) -> rn_typ f T = T) /\
    (forall Ts, fixes f (fv_typs Ts) -> rn_typs f Ts = Ts) /\
    (forall D, fixes f (fv_dec D) -> rn_dec f D = D).
Proof.
  intros f. apply typ_mutind; intros; simpl in *; fixes_split; f_equal; auto.
  apply rn_avar_fix. destruct a; auto.
Qed.

Lemma rn_typ_fix : forall f T, fixes f (fv_typ T) -> rn_typ f T = T.
Proof. intros. apply rn_typ_fix_mut; auto. Qed.

Lemma rn_typs_fix : forall f Ts, fixes f (fv_typs Ts) -> rn_typs f Ts = Ts.
Proof. intros. apply rn_typ_fix_mut; auto. Qed.

Lemma rn_defs_fix : forall f ds, fixes f (fv_defs ds) -> rn_defs f ds = ds.
Proof.
  intros. induction ds; simpl in *; fixes_split; f_equal; auto.
  destruct a; simpl in *; auto. f_equal. apply rn_typ_fix; auto.
Qed.

Lemma rn_avars_fix : forall f avs, fixes f (fv_avs avs) -> rn_avars f avs = avs.
Proof.
  intros. induction avs; simpl in *; fixes_split; f_equal; auto.
  apply rn_avar_fix; auto.
Qed.

Lemma rn_trm_fix_mut : forall f,
    (forall t, fixes f (fv_trm t) -> rn_trm f t = t) /\
    (forall l, fixes f (fv_lit l) -> rn_lit f l = l).
Proof.
  intros f. apply trm_mutind; intros; simpl in *; fixes_split; f_equal;
    auto using rn_avar_fix, rn_typ_fix, rn_typs_fix, rn_defs_fix, rn_avars_fix.
Qed.

Lemma rn_trm_fix : forall f t, fixes f (fv_trm t) -> rn_trm f t = t.
Proof. intros. apply rn_trm_fix_mut; auto. Qed.

Lemma rn_lit_fix : forall f l, fixes f (fv_lit l) -> rn_lit f l = l.
Proof. intros. apply rn_trm_fix_mut; auto. Qed.


(** * Opening commutes at distinct indices *)

Lemma open_comm_avar : forall k j a b x, k <> j ->
    open_rec k a (open_rec j b x) = open_rec j b (open_rec k a x : avar).
Proof.
  intros. destruct x; simpl; auto. repeat (case_if; simpl); subst; auto; try false.
Qed.

Lemma open_comm_typ_mut : forall a b,
    (forall T k j, k <> j -> open_rec_typ k a (open_rec_typ j b T) = open_rec_typ j b (open_rec_typ k a T)) /\
    (forall Ts k j, k <> j -> open_rec_typs k a (open_rec_typs j b Ts) = open_rec_typs j b (open_rec_typs k a Ts)) /\
    (forall D k j, k <> j -> open_rec_dec k a (open_rec_dec j b D) = open_rec_dec j b (open_rec_dec k a D)).
Proof.
  intros a b. apply typ_mutind; intros; simpl; f_equal; auto.
  - apply open_comm_avar; auto.
  - repeat rewrite len_open_typs. apply H0. lia.
Qed.

Lemma open_comm_typ : forall a b T k j, k <> j ->
    open_rec k a (open_rec j b T) = open_rec j b (open_rec k a T : typ).
Proof. intros. apply open_comm_typ_mut; auto. Qed.

Lemma open_vars_comm_typ : forall ys k j x T, j < k ->
    open_rec_vars k ys (open_rec j x T : typ) = open_rec j x (open_rec_vars k ys T).
Proof.
  intros ys. induction ys; intros; simpl; auto.
  rewrite open_comm_typ; [| lia]. rewrite IHys; auto.
Qed.

Lemma open_vars_cons_typ : forall x ys T,
    open_vars (x :: ys) T = open x (open_rec_vars 1 ys T : typ).
Proof.
  intros. simpl. apply open_vars_comm_typ. lia.
Qed.

(** * Set tactics *)

Ltac notin_split :=
  repeat match goal with
         | H : _ \notin _ \u _ |- _ => apply notin_union in H; destruct H
         end.

Ltac in_solve :=
  repeat (match goal with
          | H : _ \in _ \u _ |- _ => rewrite in_union in H
          | H : _ \in \{} |- _ => rewrite in_empty in H; false
          | H : _ \in \{ _ } |- _ => rewrite in_singleton in H
          | |- _ \in _ \u _ => rewrite in_union
          | H : _ \/ _ |- _ => destruct H
          end); auto.

(** * Free variables of opened types *)

Lemma fv_open_avar : forall k z a w,
    w \in fv_av (open_rec k z a) -> w \in fv_av a \/ w = z.
Proof.
  intros. destruct a; simpl in *.
  - case_if; simpl in *; in_solve.
  - auto.
Qed.

Lemma fv_open_typ_mut : forall z w,
    (forall T k, w \in fv_typ (open_rec_typ k z T) -> w \in fv_typ T \/ w = z) /\
    (forall Ts k, w \in fv_typs (open_rec_typs k z Ts) -> w \in fv_typs Ts \/ w = z) /\
    (forall D k, w \in fv_dec (open_rec_dec k z D) -> w \in fv_dec D \/ w = z).
Proof.
  intros z w. apply typ_mutind; intros; simpl in *; in_solve;
    try solve [ match goal with
                | H : forall k, w \in _ -> _, H1 : w \in _ |- _ =>
                  apply H in H1; destruct H1; auto; left; rewrite in_union; auto
                end ].
  - apply fv_open_avar in H. destruct H; auto.
Qed.

Lemma fv_open_typ : forall z w T k,
    w \in fv_typ (open_rec k z T) -> w \in fv_typ T \/ w = z.
Proof. intros. eapply fv_open_typ_mut. eauto. Qed.

Lemma notin_fv_open_typ : forall z w T k,
    w \notin fv_typ T -> w <> z -> w \notin fv_typ (open_rec k z T).
Proof.
  introv H1 H2 H3. apply fv_open_typ in H3. destruct H3; auto.
Qed.

(** * Injectivity of opening with a fresh variable *)

Lemma open_inj_avar : forall k z a1 a2,
    open_rec k z a1 = open_rec k z a2 ->
    z \notin fv_av a1 -> z \notin fv_av a2 -> a1 = a2.
Proof.
  intros. destruct a1, a2; simpl in *; repeat case_if; inversion H; subst; auto.
  - false. apply H1. apply in_singleton_self.
  - false. apply H0. apply in_singleton_self.
Qed.

Lemma open_inj_typ_mut : forall z,
    (forall T1 T2 k, open_rec_typ k z T1 = open_rec_typ k z T2 ->
        z \notin fv_typ T1 -> z \notin fv_typ T2 -> T1 = T2) /\
    (forall T1 T2 k, open_rec_typs k z T1 = open_rec_typs k z T2 ->
        z \notin fv_typs T1 -> z \notin fv_typs T2 -> T1 = T2) /\
    (forall T1 T2 k, open_rec_dec k z T1 = open_rec_dec k z T2 ->
        z \notin fv_dec T1 -> z \notin fv_dec T2 -> T1 = T2).
Proof.
  intros z. apply typ_mutind; intros;
    match goal with
    | H : _ = _ ?k z ?T2 |- _ = ?T2 => destruct T2; simpl in H; inversion H; clear H
    end; simpl in *; notin_split; f_equal; eauto.
  - eapply open_inj_avar; eauto.
  - assert (t = t1) by eauto. subst. eauto.
Qed.

Lemma open_inj_typ : forall z T1 T2 k, open_rec k z T1 = open_rec k z T2 ->
    z \notin fv_typ T1 -> z \notin fv_typ T2 -> T1 = T2.
Proof. intros. eapply open_inj_typ_mut; eauto. Qed.

(** * Record types *)

Lemma record_dec_open : forall k z D, record_dec D -> record_dec (open_rec_dec k z D).
Proof. intros. inversion H; subst; simpl; constructor. Qed.

Lemma label_of_open_dec : forall k z D, label_of (open_rec_dec k z D) = label_of D.
Proof. intros. destruct D; auto. Qed.

Lemma record_typ_open : forall k z T ls, record_typ T ls -> record_typ (open_rec k z T) ls.
Proof.
  intros. induction H; subst; simpl.
  - constructor; auto using record_dec_open. rewrite label_of_open_dec; auto.
  - constructor; auto using record_dec_open. rewrite label_of_open_dec; auto.
Qed.

Lemma record_dec_open_inv : forall k z d, record_dec (open_rec_dec k z d) ->
    z \notin fv_dec d -> record_dec d.
Proof.
  intros. destruct d; simpl in *; inversion H; subst; notin_split;
    match goal with
    | H : open_rec_typ _ _ ?A = open_rec_typ _ _ ?B |- _ =>
      assert (A = B) by (eapply open_inj_typ; eauto); subst
    end; constructor.
Qed.

Lemma record_typ_open_inv : forall k z T ls, record_typ (open_rec k z T) ls ->
    z \notin fv_typ T -> record_typ T ls.
Proof.
  intros k z T ls H. remember (open_rec k z T) as T'. gen T.
  induction H; intros T0 Heq Hfv; subst.
  - destruct T0; inversion Heq; subst. simpl in *.
    rewrite label_of_open_dec. constructor; eauto using record_dec_open_inv.
  - destruct T0; inversion Heq; subst.
    match goal with H : typ_rcd _ = open_rec_typ _ _ ?T |- _ => destruct T; inversion H; subst end.
    simpl in *; notin_split.
    rewrite label_of_open_dec in *. constructor; eauto using record_dec_open_inv.
Qed.

Lemma record_type_open_vars_inv : forall zs L n k T,
    fresh L n zs -> (forall w, w \in fv_typ T -> w \in L) ->
    record_type (open_rec_vars k zs T) -> record_type T.
Proof.
  intros zs. induction zs; intros; simpl in *; auto.
  destruct n; [false|]. destruct H.
  apply IHzs with (L := L \u \{a}) (n := n) (k := S k) in H1; auto.
  - destruct H1 as [ls Hls]. exists ls. eapply record_typ_open_inv; eauto.
    intro Hc. apply H0 in Hc. auto.
  - intros. apply fv_open_typ in H3. rewrite in_union. destruct H3; auto.
    right. rewrite in_singleton. auto.
Qed.

Lemma record_type_open_vars : forall zs k T,
    record_type T -> record_type (open_rec_vars k zs T).
Proof.
  intros zs. induction zs; intros; simpl; auto.
  apply IHzs. destruct H as [ls H]. exists ls. apply record_typ_open; auto.
Qed.


Scheme ty_trm_mut := Induction for ty_trm Sort Prop
with ty_lit_mut := Induction for ty_lit Sort Prop
with subtyp_mut := Induction for subtyp Sort Prop
with ty_avars_mut := Induction for ty_avars Sort Prop.
Combined Scheme ty_mutind from ty_trm_mut, ty_lit_mut, subtyp_mut, ty_avars_mut.

(** * Singles *)

Lemma singles_app_one : forall {A} (l : list var) (m : list A) y v,
    length l = length m ->
    singles (l ++ y :: nil) (m ++ v :: nil) = y ~ v & singles l m.
Proof.
  intros A l. induction l; intros; destruct m; simpl in *; try discriminate.
  - rewrite singles_cons, singles_nil, concat_empty_l, concat_empty_r. auto.
  - rewrite singles_cons, singles_cons. rewrite IHl; auto. rewrite concat_assoc. auto.
Qed.

Lemma singles_rev_cons : forall {A} (ys : list var) (vs : list A) y v,
    length ys = length vs ->
    (y :: ys) ~** (v :: vs) = y ~ v & (ys ~** vs).
Proof.
  intros. simpl. apply singles_app_one. repeat rewrite List.length_rev. auto.
Qed.

Lemma singles_rev_nil : forall {A}, (nil ~** nil : env A) = empty.
Proof. intros. simpl. apply singles_nil. Qed.

Lemma dom_singles_rev : forall {A} (ys : list var) (vs : list A),
    length ys = length vs -> dom (ys ~** vs) = from_list ys.
Proof.
  intros A ys. induction ys; intros vs Hl; destruct vs; try discriminate.
  - rewrite singles_rev_nil, dom_empty, from_list_nil. reflexivity.
  - simpl in Hl. rewrite singles_rev_cons; auto.
    rewrite dom_concat, dom_single, from_list_cons, IHys; auto.
Qed.

Lemma map_singles_rev : forall {A B} (g : A -> B) (ys : list var) (vs : list A),
    length ys = length vs -> map g (ys ~** vs) = ys ~** List.map g vs.
Proof.
  intros A B g ys. induction ys; intros vs Hl; destruct vs; try discriminate.
  - simpl. rewrite singles_nil, map_empty, singles_nil. reflexivity.
  - simpl in Hl. rewrite List.map_cons. rewrite !singles_rev_cons; auto;
      [| rewrite List.length_map; auto].
    rewrite map_concat, map_single, IHys; auto.
Qed.

Lemma binds_singles_in : forall {A} (ys : list var) (vs : list A) w v,
    length ys = length vs -> binds w v (ys ~** vs) -> w \in from_list ys.
Proof.
  intros. rewrite <- dom_singles_rev with (vs := vs); auto. eapply get_some_inv; eauto.
Qed.

Lemma binds_singles_map : forall {A B} (g : A -> B) (ys : list var) (vs : list A) w v,
    length ys = length vs -> binds w v (ys ~** vs) -> binds w (g v) (ys ~** List.map g vs).
Proof.
  intros. rewrite <- map_singles_rev; auto.
Qed.

(** * Context inclusion *)

Definition ctx_incl {A} (G G' : env A) := forall x T, binds x T G -> binds x T G'.

Lemma ctx_incl_concat : forall {A} (G G' E : env A), ctx_incl G G' -> ctx_incl (G & E) (G' & E).
Proof.
  unfold ctx_incl. intros. apply binds_concat_inv in H0. destruct H0.
  - apply binds_concat_right; auto.
  - destruct H0. apply binds_concat_left; auto.
Qed.

Lemma ctx_incl_push : forall {A} (G G' : env A) x T, ctx_incl G G' -> ctx_incl (G & x ~ T) (G' & x ~ T).
Proof. intros. apply ctx_incl_concat; auto. Qed.

Lemma ctx_incl_refl : forall {A} (G : env A), ctx_incl G G.
Proof. unfold ctx_incl. auto. Qed.

Lemma ctx_incl_fresh : forall {A} (G E : env A),
    (forall x, x \in dom G -> x # E) -> ctx_incl G (G & E).
Proof.
  unfold ctx_incl. intros. apply binds_concat_left; auto. apply H. eapply get_some_inv; eauto.
Qed.

Lemma ty_def_any_ctx : forall G (d : def) D, G ⊢ d ∶d D -> forall G', G' ⊢ d ∶d D.
Proof. intros. destruct H. constructor. eapply ty_def_trm. exact t. Qed.

Lemma ty_defs_any_ctx : forall G (ds : defs) T, G ⊢ ds ∶ T -> forall G', G' ⊢ ds ∶ T.
Proof.
  intros G ds T H. induction H; intros.
  - constructor. eapply ty_def_any_ctx; eauto.
  - constructor; auto. eapply ty_def_any_ctx; eauto.
Qed.

Lemma weaken_mut :
  (forall G t T, G ⊢ t ∶ T -> forall G', ctx_incl G G' -> G' ⊢ t ∶ T) /\
  (forall G (l : lit) T, G ⊢ l ∶ T -> forall G', ctx_incl G G' -> G' ⊢ l ∶ T) /\
  (forall G S T, G ⊢ S <: T -> forall G', ctx_incl G G' -> G' ⊢ S <: T) /\
  (forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall G', ctx_incl G G' -> G' ⊢ avs :: Ts).
Proof.
  apply ty_mutind; intros;
    try solve [econstructor; eauto using ctx_incl_push, ctx_incl_concat].

  eapply ty_con_intro with (L := L) (T' := T'); intros; eauto using ctx_incl_concat.
    eapply ty_defs_any_ctx; eauto.
Qed.

Lemma weaken_trm : forall G t T, G ⊢ t ∶ T -> forall G', ctx_incl G G' -> G' ⊢ t ∶ T.
Proof. apply weaken_mut. Qed.
Lemma weaken_lit : forall G (l : lit) T, G ⊢ l ∶ T -> forall G', ctx_incl G G' -> G' ⊢ l ∶ T.
Proof. apply weaken_mut. Qed.
Lemma weaken_subtyp : forall G S T, G ⊢ S <: T -> forall G', ctx_incl G G' -> G' ⊢ S <: T.
Proof. apply weaken_mut. Qed.
Lemma weaken_avars : forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall G', ctx_incl G G' -> G' ⊢ avs :: Ts.
Proof. apply weaken_mut. Qed.


(** * Freshness helpers *)

Lemma fresh_in_notin : forall xs L n x, fresh L n xs -> x \in from_list xs -> x \notin L.
Proof.
  intros xs. induction xs; intros; simpl in *.
  - rewrite from_list_nil in H0. rewrite in_empty in H0. contradiction.
  - destruct n; [false|]. destruct H. rewrite from_list_cons in H0. rewrite in_union in H0.
    destruct H0.
    + rewrite in_singleton in H0. subst. auto.
    + apply IHxs with (x := x) in H1; auto.
Qed.

Lemma fresh_cons_inv : forall L n x xs, fresh L n (x :: xs) ->
    x \notin L /\ x \notin from_list xs /\ (forall y, y \in from_list xs -> y \notin L).
Proof.
  intros. destruct n; simpl in H; [false|]. destruct H as [Hx Hxs]. splits; auto.
  - intro Hc. apply fresh_in_notin with (x := x) in Hxs; auto.
    apply Hxs. rewrite in_union. right. apply in_singleton_self.
  - intros. apply fresh_in_notin with (x := y) in Hxs; auto.
Qed.

Lemma fresh_sub : forall xs L1 L2 n, fresh L2 n xs -> (forall z, z \in L1 -> z \in L2) -> fresh L1 n xs.
Proof.
  intros xs. induction xs; intros; destruct n; simpl in *; auto.
  destruct H. split.
  - intro Hc. apply H0 in Hc. auto.
  - apply IHxs with (L2 := L2 \u \{a}); auto. intros. rewrite in_union in *. destruct H2; auto.
Qed.

Definition fixes_out (f : var -> var) (D : vars) := forall z, z \notin D -> f z = z.

Lemma map_fixes : forall (f : var -> var) (ys : list var), (forall y, y \in from_list ys -> f y = y) -> List.map f ys = ys.
Proof.
  intros f ys. induction ys; intros; simpl; auto. f_equal.
  - apply H. rewrite from_list_cons. rewrite in_union. left. apply in_singleton_self.
  - apply IHys. intros. apply H. rewrite from_list_cons. rewrite in_union. auto.
Qed.

Lemma map_fixes_fresh : forall f D L n x ys,
    fixes_out f D -> fresh L n (x :: ys)%list -> (forall z, z \in D -> z \in L) ->
    List.map f (x :: ys)%list = (x :: ys)%list.
Proof.
  intros. apply map_fixes. intros. apply H. intro Hc. apply H1 in Hc.
  eapply fresh_in_notin; eauto.
Qed.

(** * Labels *)

Lemma get_labeld_map : forall {A} {LA : LabelOf A} (g : A -> A),
    (forall a, label_of (g a) = label_of a) ->
    forall l ds, get_labeld_list l (List.map g ds) = option_map g (get_labeld_list l ds).
Proof.
  intros. induction ds; simpl; auto. rewrite H. case_if; auto.
Qed.

Lemma label_of_rn_def : forall f d, label_of (rn_def f d) = label_of d.
Proof. intros. destruct d; auto. Qed.

Lemma ty_defs_rn : forall G (ds : defs) T, G ⊢ ds ∶ T ->
    forall f G', G' ⊢ rn_defs f ds ∶ rn_typ f T.
Proof.
  intros G ds T H. induction H; intros; simpl.
  - constructor. destruct H; simpl; constructor. exact t.
  - constructor; auto.
    + destruct H0; simpl; constructor. exact t.
    + unfold labels_hasnt, get_labeld, ListGetLabeled in *. unfold rn_defs.
      rewrite get_labeld_map; [| apply label_of_rn_def]. rewrite label_of_rn_def.
      rewrite H1. auto.
Qed.

Lemma vars_of_avars_rn : forall f xs avs, vars_of_avars xs avs ->
    vars_of_avars (List.map f xs) (rn_avars f avs).
Proof.
  intros. induction H; simpl; constructor; auto.
Qed.

(** * Context morphisms *)

Definition ty_morph (f : var -> var) (G G' : ctx) :=
  forall x T, binds x T G -> G' ⊢ trm_var (avar_f (f x)) ∶ rn_typ f T.

Lemma ty_morph_push : forall f D G G' x T,
  fixes_out f D -> x \notin D -> x # G' ->
  ty_morph f G G' -> ty_morph f (G & x ~ T) (G' & x ~ rn_typ f T).
Proof.
  unfold ty_morph. intros. apply binds_push_inv in H3. destruct H3 as [[? ?]|[? ?]]; subst.
  - rewrite H by auto. apply ty_var. apply binds_push_eq.
  - eapply weaken_trm; eauto. apply ctx_incl_fresh. intros. rewrite dom_single.
    rewrite notin_singleton. intro; subst. auto.
Qed.

Lemma ty_morph_singles : forall f D G G' ys Ts,
  fixes_out f D -> length ys = length Ts ->
  (forall y, y \in from_list ys -> y \notin D /\ y # G') ->
  ty_morph f G G' -> ty_morph f (G & ys ~** Ts) (G' & ys ~** List.map (rn_typ f) Ts).
Proof.
  unfold ty_morph. intros. apply binds_concat_inv in H3. destruct H3.
  - forwards Hin: (@binds_singles_in typ) H0 H3. destruct (H1 _ Hin).
    rewrite H by auto. apply ty_var. apply binds_concat_right. apply binds_singles_map; auto.
  - destruct H3. eapply weaken_trm; eauto. apply ctx_incl_fresh. intros.
    rewrite dom_singles_rev; [| rewrite List.length_map; auto].
    intro Hc. apply H1 in Hc. destruct Hc. auto.
Qed.

Ltac spec_ih :=
  match goal with
  | Hf : fixes_out ?f ?D, Hm : ty_morph ?f ?G ?G' |- _ =>
    repeat match goal with
           | H : forall f D G', fixes_out f D -> ty_morph f G G' -> _ |- _ =>
             specialize (H f D G' Hf Hm); simpl in H
           end
  end.

Lemma morph_mut :
  (forall G t T, G ⊢ t ∶ T -> forall f D G', fixes_out f D -> ty_morph f G G' ->
       G' ⊢ rn_trm f t ∶ rn_typ f T) /\
  (forall G (l : lit) T, G ⊢ l ∶ T -> forall f D G', fixes_out f D -> ty_morph f G G' ->
       G' ⊢ rn_lit f l ∶ rn_typ f T) /\
  (forall G S T, G ⊢ S <: T -> forall f D G', fixes_out f D -> ty_morph f G G' ->
       G' ⊢ rn_typ f S <: rn_typ f T) /\
  (forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall f D G', fixes_out f D -> ty_morph f G G' ->
       G' ⊢ rn_avars f avs :: rn_typs f Ts).
Proof.
  apply ty_mutind; intros; spec_ih; simpl.
  (* ty_var *)
  - apply H0. auto.
  (* all_elim *)
  - rewrite rn_open_typ. eapply ty_all_elim; eauto.
  (* new *)
  - rewrite rn_open_vars_typ. eapply ty_new; eauto using vars_of_avars_rn.
  (* rcd_elim *)
  - eapply ty_rcd_elim; eauto.
  (* fld_asn *)
  - eapply ty_fld_asn; eauto.
  (* let *)
  - apply ty_let with (L := L \u D \u dom G'); auto. intros z Hz. notin_split.
    forwards IH: H0 z f D (G' & z ~ rn_typ f T); auto.
    + apply ty_morph_push with (D := D); auto.
    + rewrite rn_open_trm in IH. rewrite H1 in IH by auto. auto.
  (* llit *)
  - apply ty_llit with (L := L \u D \u dom G'); auto. intros z Hz. notin_split.
    forwards IH: H0 z f D (G' & z ~ rn_typ f T); auto.
    + apply ty_morph_push with (D := D); auto.
    + rewrite rn_open_trm in IH. rewrite H1 in IH by auto. auto.
  (* rec_intro *)
  - rewrite rn_open_typ in H. apply ty_rec_intro. auto.
  (* rec_elim *)
  - rewrite rn_open_typ. apply ty_rec_elim. auto.
  (* and_intro *)
  - apply ty_and_intro; auto.
  (* sub *)
  - eapply ty_sub; eauto.
  (* all_intro *)
  - apply ty_all_intro with (L := L \u D \u dom G'); auto. intros z Hz. notin_split.
    forwards IH: H z f D (G' & z ~ rn_typ f T); auto.
    + apply ty_morph_push with (D := D); auto.
    + rewrite rn_open_trm, rn_open_typ in IH. rewrite H0 in IH by auto. auto.
  (* con_intro *)
  - apply ty_con_intro with (L := L \u D \u dom G') (T' := rn_typ f T');
      intros x ys Hlen Hfr; rewrite len_rn_typs in Hlen;
      assert (HfL : fresh L (S (length ys)) (x :: ys))
        by (apply fresh_sub with (L2 := L \u D \u dom G'); [exact Hfr | intros; rewrite !in_union; auto]);
      assert (Hmap : List.map f (x :: ys) = (x :: ys)%list)
        by (apply map_fixes_fresh with (D := D) (L := L \u D \u dom G') (n := S (length ys)); auto; intros; rewrite !in_union; auto);
      forwards (Hx & Hxys & Hys): fresh_cons_inv Hfr; notin_split.
    + assert (E1 : open_vars (x :: ys) (rn_defs f ds) = rn_defs f (open_vars (x :: ys) ds))
        by (rewrite (rn_open_vars_defs f (x :: ys) 0 ds), Hmap; auto).
      assert (E2 : open_vars (x :: ys) (rn_typ f T) = rn_typ f (open_vars (x :: ys) T))
        by (rewrite (rn_open_vars_typ f (x :: ys) 0 T), Hmap; auto).
      rewrite E1, E2. eapply ty_defs_rn. apply t0; auto.
    + assert (Hm : ty_morph f (G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)
                     (G' & ys ~** to_list (rn_typs f Ts) & x ~ open_vars (x :: ys) (rn_typ f T))).
      { replace (open_vars (x :: ys) (rn_typ f T)) with (rn_typ f (open_vars (x :: ys) T))
          by (rewrite (rn_open_vars_typ f (x :: ys) 0 T), Hmap; auto).
        apply ty_morph_push with (D := D); auto.
        -- rewrite dom_concat. rewrite notin_union. split; auto.
           rewrite dom_singles_rev; auto. rewrite to_list_rn_typs, List.length_map. auto.
        -- rewrite to_list_rn_typs. apply ty_morph_singles with (D := D); auto.
           intros y Hy. forwards Hy': Hys Hy. notin_split. auto. }
      pose proof (H x ys Hlen HfL f D _ H0 Hm) as IH.
      rewrite (rn_open_vars_trm f (x :: ys) 0 t), (rn_open_vars_typ f (x :: ys) 0 T'), Hmap in IH. auto.
  (* subtyping *)
  - eapply subtyp_top; eauto.
  - eapply subtyp_bot; eauto.
  - eapply subtyp_refl; eauto.
  - eapply subtyp_trans; eauto.
  - eapply subtyp_and11; eauto.
  - eapply subtyp_and12; eauto.
  - eapply subtyp_and2; eauto.
  - eapply subtyp_fld; eauto.
  - eapply subtyp_typ; eauto.
  - eapply subtyp_sel2; eauto.
  - eapply subtyp_sel1; eauto.
  (* subtyp_all *)
  - apply subtyp_all with (L := L \u D \u dom G'); auto. intros z Hz. notin_split.
    forwards IH: H0 z f D (G' & z ~ rn_typ f S2); auto.
    + apply ty_morph_push with (D := D); auto.
    + rewrite !rn_open_typ in IH. rewrite H1 in IH by auto. auto.
  - econstructor; eauto.
  - econstructor; eauto.
Qed.

Lemma morph_trm : forall G t T, G ⊢ t ∶ T -> forall f D G', fixes_out f D -> ty_morph f G G' ->
    G' ⊢ rn_trm f t ∶ rn_typ f T.
Proof. apply morph_mut. Qed.
Lemma morph_lit : forall G (l : lit) T, G ⊢ l ∶ T -> forall f D G', fixes_out f D -> ty_morph f G G' ->
    G' ⊢ rn_lit f l ∶ rn_typ f T.
Proof. apply morph_mut. Qed.
Lemma morph_subtyp : forall G S T, G ⊢ S <: T -> forall f D G', fixes_out f D -> ty_morph f G G' ->
    G' ⊢ rn_typ f S <: rn_typ f T.
Proof. apply morph_mut. Qed.
Lemma morph_avars : forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall f D G', fixes_out f D ->
    ty_morph f G G' -> G' ⊢ rn_avars f avs :: rn_typs f Ts.
Proof. apply morph_mut. Qed.


(** * Inert contexts *)

Lemma inert_binds : forall G x T, inert G -> binds x T G -> inert_typ T.
Proof.
  intros. induction H.
  - false. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in H0. destruct H0 as [[? ?]|[? ?]]; subst; auto.
Qed.

Lemma inert_ok : forall G, inert G -> ok G.
Proof. intros. induction H; constructor; auto. Qed.

(** * Record components *)

Inductive component : typ -> typ -> Prop :=
| comp_refl : forall T, component T T
| comp_and1 : forall T U V, component T V -> component (typ_and T U) V
| comp_and2 : forall T U V, component U V -> component (typ_and T U) V.

Hint Constructors component : core.

Lemma component_and_l : forall R T U, component R (typ_and T U) -> component R T.
Proof.
  intros. remember (typ_and T U) as V. induction H; subst; auto.
Qed.

Lemma component_and_r : forall R T U, component R (typ_and T U) -> component R U.
Proof.
  intros. remember (typ_and T U) as V. induction H; subst; auto.
Qed.

Lemma component_rcd_inv : forall D V, component (typ_rcd D) V -> V = typ_rcd D.
Proof. intros. inversion H; auto. Qed.

Ltac comp_rcd :=
  repeat match goal with
         | H : component (typ_rcd _) _ |- _ => apply component_rcd_inv in H; try (inversion H; subst; clear H)
         end.

Lemma component_record : forall R ls V, record_typ R ls -> component R V -> record_type V.
Proof.
  intros R ls V H. gen V. induction H; intros V Hc.
  - comp_rcd. eexists. constructor; eauto.
  - inversion Hc; subst.
    + eexists. econstructor; eauto.
    + eapply IHrecord_typ; eauto.
    + comp_rcd. eexists. constructor; eauto.
Qed.

Lemma record_type_rcd_inv : forall D, record_type (typ_rcd D) -> record_dec D.
Proof. intros. destruct H. inversion H; auto. Qed.

Lemma comp_label_in : forall T ls D, record_typ T ls -> component T (typ_rcd D) -> label_of D \in ls.
Proof.
  intros T ls D H. induction H; intros Hc.
  - comp_rcd. apply in_singleton_self.
  - inversion Hc; subst; rewrite in_union.
    + left. auto.
    + comp_rcd. right. apply in_singleton_self.
Qed.

Lemma comp_unique : forall R ls D1 D2, record_typ R ls ->
    component R (typ_rcd D1) -> component R (typ_rcd D2) -> label_of D1 = label_of D2 -> D1 = D2.
Proof.
  intros R ls D1 D2 H. induction H; intros Hc1 Hc2 Hl.
  - comp_rcd. auto.
  - inversion Hc1; subst; inversion Hc2; subst; auto; comp_rcd; auto.
    + forwards Hin: comp_label_in H; eauto. rewrite Hl in Hin. false.
    + forwards Hin: comp_label_in H; eauto. rewrite <- Hl in Hin. false.
Qed.
(** * Precise typing *)

Inductive ty_prec : ctx -> var -> typ -> Prop :=
| tp_var : forall G x T, binds x T G -> ty_prec G x T
| tp_rec : forall G x T, ty_prec G x (typ_bnd T) -> ty_prec G x (open x T)
| tp_and1 : forall G x T U, ty_prec G x (typ_and T U) -> ty_prec G x T
| tp_and2 : forall G x T U, ty_prec G x (typ_and T U) -> ty_prec G x U.

Hint Constructors ty_prec : core.

Lemma record_type_not_bnd : forall T, record_type (typ_bnd T) -> False.
Proof. intros. destruct H. inversion H. Qed.

Lemma record_type_not_and_rcd : forall T U, record_type (typ_and T U) -> record_type T.
Proof. intros. destruct H. inversion H; subst. eexists; eauto. Qed.

Lemma prec_inert : forall G x T, inert G -> ty_prec G x T ->
    binds x T G \/ exists U, binds x (typ_bnd U) G /\ record_type U /\ component (open x U) T.
Proof.
  intros G x T Hi H. induction H.
  - auto.
  - right. destruct IHty_prec as [Hb|[U (Hb & Hr & Hc)]]; auto.
    + forwards Hit: inert_binds Hi Hb. inversion Hit; subst. exists T. splits; auto.
    + destruct Hr as [ls Hr]. forwards Hrt: component_record (record_typ_open 0 x Hr) Hc.
      apply record_type_not_bnd in Hrt. false.
  - right. destruct IHty_prec as [Hb|[U' (Hb & Hr & Hc)]]; auto.
    + forwards Hit: inert_binds Hi Hb. inversion Hit.
    + exists U'. splits; auto. eapply component_and_l; eauto.
  - right. destruct IHty_prec as [Hb|[U' (Hb & Hr & Hc)]]; auto.
    + forwards Hit: inert_binds Hi Hb. inversion Hit.
    + exists U'. splits; auto. eapply component_and_r; eauto.
Qed.

Lemma prec_record_comp : forall G x T, inert G -> ty_prec G x T ->
    (exists U, binds x (typ_bnd U) G /\ record_type U /\ component (open x U) T) ->
    record_type T.
Proof.
  intros. destruct H1 as [U (Hb & [ls Hr] & Hc)].
  apply (component_record (record_typ_open 0 x Hr) Hc).
Qed.

Lemma prec_not_sel : forall G x y A, inert G -> ty_prec G x (typ_sel y A) -> False.
Proof.
  intros. forwards Hp: prec_inert H H0. destruct Hp as [Hb|Hc].
  - forwards Hit: inert_binds H Hb. inversion Hit.
  - forwards Hr: prec_record_comp H H0 Hc. destruct Hr as [ls Hr]. inversion Hr.
Qed.

Lemma prec_not_bot : forall G x, inert G -> ty_prec G x typ_bot -> False.
Proof.
  intros. forwards Hp: prec_inert H H0. destruct Hp as [Hb|Hc].
  - forwards Hit: inert_binds H Hb. inversion Hit.
  - forwards Hr: prec_record_comp H H0 Hc. destruct Hr as [ls Hr]. inversion Hr.
Qed.

Lemma prec_all : forall G x S T, inert G -> ty_prec G x (typ_all S T) -> binds x (typ_all S T) G.
Proof.
  intros. forwards Hp: prec_inert H H0. destruct Hp as [Hb|Hc]; auto.
  forwards Hr: prec_record_comp H H0 Hc. destruct Hr as [ls Hr]. inversion Hr.
Qed.

Lemma prec_con : forall G x Ts is' T, inert G -> ty_prec G x (typ_con Ts is' T) ->
    binds x (typ_con Ts is' T) G.
Proof.
  intros. forwards Hp: prec_inert H H0. destruct Hp as [Hb|Hc]; auto.
  forwards Hr: prec_record_comp H H0 Hc. destruct Hr as [ls Hr]. inversion Hr.
Qed.

Lemma prec_rcd : forall G x D, inert G -> ty_prec G x (typ_rcd D) ->
    record_dec D /\ exists U, binds x (typ_bnd U) G /\ record_type U /\ component (open x U) (typ_rcd D).
Proof.
  intros. forwards Hp: prec_inert H H0. destruct Hp as [Hb|Hc].
  - forwards Hit: inert_binds H Hb. inversion Hit.
  - split; auto. forwards Hr: prec_record_comp H H0 Hc. apply record_type_rcd_inv; auto.
Qed.

Lemma prec_unique : forall G x D1 D2, inert G -> ty_prec G x (typ_rcd D1) -> ty_prec G x (typ_rcd D2) ->
    label_of D1 = label_of D2 -> D1 = D2.
Proof.
  intros. forwards (_ & U1 & Hb1 & [ls Hr1] & Hc1): prec_rcd H H0.
  forwards (_ & U2 & Hb2 & Hr2 & Hc2): prec_rcd H H1.
  forwards Heq: binds_functional Hb1 Hb2. inversion Heq; subst.
  apply (comp_unique (record_typ_open 0 x Hr1) Hc1 Hc2 H2).
Qed.

Lemma prec_to_gen : forall G x T, ty_prec G x T -> G ⊢ trm_var (avar_f x) ∶ T.
Proof.
  intros. induction H.
  - apply ty_var; auto.
  - apply ty_rec_elim; auto.
  - eapply ty_sub; eauto. apply subtyp_and11.
  - eapply ty_sub; eauto. apply subtyp_and12.
Qed.

(** * Tight typing *)

Inductive subtyp_t : ctx -> typ -> typ -> Prop :=
| st_top : forall G T, subtyp_t G T typ_top
| st_bot : forall G T, subtyp_t G typ_bot T
| st_refl : forall G T, subtyp_t G T T
| st_trans : forall G S T U, subtyp_t G S T -> subtyp_t G T U -> subtyp_t G S U
| st_and11 : forall G T U, subtyp_t G (typ_and T U) T
| st_and12 : forall G T U, subtyp_t G (typ_and T U) U
| st_and2 : forall G S T U, subtyp_t G S T -> subtyp_t G S U -> subtyp_t G S (typ_and T U)
| st_fld : forall G a T1 T2 U1 U2, G ⊢ T1 <: T2 -> G ⊢ U1 <: U2 ->
    subtyp_t G (typ_rcd (dec_trm a T2 U1)) (typ_rcd (dec_trm a T1 U2))
| st_typ : forall G A S1 T1 S2 T2, subtyp_t G S2 S1 -> subtyp_t G T1 T2 ->
    subtyp_t G (typ_rcd (dec_typ A S1 T1)) (typ_rcd (dec_typ A S2 T2))
| st_sel2 : forall G x A S, ty_prec G x (typ_rcd (dec_typ A S S)) -> subtyp_t G S (typ_sel (avar_f x) A)
| st_sel1 : forall G x A S, ty_prec G x (typ_rcd (dec_typ A S S)) -> subtyp_t G (typ_sel (avar_f x) A) S
| st_all : forall L G S1 T1 S2 T2, G ⊢ S2 <: S1 ->
    (forall x, x \notin L -> G & x ~ S2 ⊢ open x T1 <: open x T2) ->
    subtyp_t G (typ_all S1 T1) (typ_all S2 T2).

Inductive ty_t : ctx -> var -> typ -> Prop :=
| tt_var : forall G x T, binds x T G -> ty_t G x T
| tt_rec_intro : forall G x T, ty_t G x (open x T) -> ty_t G x (typ_bnd T)
| tt_rec_elim : forall G x T, ty_t G x (typ_bnd T) -> ty_t G x (open x T)
| tt_and : forall G x T U, ty_t G x T -> ty_t G x U -> ty_t G x (typ_and T U)
| tt_sub : forall G x T U, ty_t G x T -> subtyp_t G T U -> ty_t G x U.

Inductive ty_inv : ctx -> var -> typ -> Prop :=
| ti_prec : forall G x T, ty_prec G x T -> ty_inv G x T
| ti_fld : forall G x a S T S' T', ty_inv G x (typ_rcd (dec_trm a S T)) ->
    G ⊢ S' <: S -> G ⊢ T <: T' -> ty_inv G x (typ_rcd (dec_trm a S' T'))
| ti_typ : forall G x A S T S' T', ty_inv G x (typ_rcd (dec_typ A S T)) ->
    subtyp_t G S' S -> subtyp_t G T T' -> ty_inv G x (typ_rcd (dec_typ A S' T'))
| ti_all : forall L G x S T S' T', ty_inv G x (typ_all S T) -> G ⊢ S' <: S ->
    (forall y, y \notin L -> G & y ~ S' ⊢ open y T <: open y T') ->
    ty_inv G x (typ_all S' T')
| ti_and : forall G x S T, ty_inv G x S -> ty_inv G x T -> ty_inv G x (typ_and S T)
| ti_sel : forall G x y A S, ty_inv G x S -> ty_prec G y (typ_rcd (dec_typ A S S)) ->
    ty_inv G x (typ_sel (avar_f y) A)
| ti_bnd : forall G x T, ty_inv G x (open x T) -> ty_inv G x (typ_bnd T)
| ti_top : forall G x, ty_inv G x typ_top.

Hint Constructors subtyp_t ty_t ty_inv : core.

Lemma tight_to_gen_subtyp : forall G S T, subtyp_t G S T -> G ⊢ S <: T.
Proof.
  intros. induction H; eauto using subtyp_top, subtyp_bot, subtyp_refl, subtyp_trans,
    subtyp_and11, subtyp_and12, subtyp_and2, subtyp_fld, subtyp_typ, subtyp_all.
  - eapply subtyp_sel2. apply prec_to_gen; eauto.
  - eapply subtyp_sel1. apply prec_to_gen; eauto.
Qed.

Lemma inv_sub : forall G S T, inert G -> subtyp_t G S T -> forall x, ty_inv G x S -> ty_inv G x T.
Proof.
  intros G S T Hi H. induction H; intros z Hx.
  - auto.
  - inversion Hx; subst. false. eapply prec_not_bot; eauto.
  - auto.
  - eauto.
  - inversion Hx; subst; eauto.
  - inversion Hx; subst; eauto.
  - eauto.
  - eapply ti_fld; eauto.
  - eapply ti_typ; eauto.
  - eapply ti_sel; eauto.
  - inversion Hx; subst.
    + false. eapply prec_not_sel; eauto.
    + match goal with H1 : ty_prec _ _ (typ_rcd (dec_typ _ ?S0 _)) |- _ =>
        forwards Heq: prec_unique Hi H H1; auto end. inversion Heq; subst. auto.
  - eapply ti_all; eauto.
Qed.

Lemma tight_to_inv : forall G x T, inert G -> ty_t G x T -> ty_inv G x T.
Proof.
  intros G x T Hi H. induction H.
  - auto.
  - auto.
  - forwards IH: IHty_t Hi. inversion IH; subst; eauto.
  - auto.
  - eapply inv_sub; eauto.
Qed.

Lemma inv_typ_dec : forall G x A S T, inert G -> ty_inv G x (typ_rcd (dec_typ A S T)) ->
    exists U, ty_prec G x (typ_rcd (dec_typ A U U)) /\ subtyp_t G S U /\ subtyp_t G U T.
Proof.
  intros G x A S T Hi H. remember (typ_rcd (dec_typ A S T)) as V. gen S T.
  induction H; intros S0 T0 HeqV; inversion HeqV; subst.
  - forwards (Hrd & _): prec_rcd Hi H. inversion Hrd; subst. exists T0. splits; auto.
  - forwards (U & Hp & H2 & H3): IHty_inv S T; auto. exists U. splits; eauto.
Qed.

Lemma gen_to_tight_mut :
  (forall G t T, G ⊢ t ∶ T -> inert G -> forall x, t = trm_var (avar_f x) -> ty_t G x T) /\
  (forall G (l : lit) T, G ⊢ l ∶ T -> True) /\
  (forall G S T, G ⊢ S <: T -> inert G -> subtyp_t G S T) /\
  (forall G (avs : avars) Ts, G ⊢ avs :: Ts -> True).
Proof.
  apply ty_mutind; intros; try discriminate; auto;
    try match goal with H : trm_var _ = trm_var _ |- _ => inversion H; subst end; eauto.
  - forwards Ht: H H0; eauto. forwards Hinv: tight_to_inv H0 Ht.
    forwards (U & Hp & H1 & H2): inv_typ_dec H0 Hinv. eauto.
  - forwards Ht: H H0; eauto. forwards Hinv: tight_to_inv H0 Ht.
    forwards (U & Hp & H1 & H2): inv_typ_dec H0 Hinv. eauto.
Qed.

Lemma gen_to_inv : forall G x T, inert G -> G ⊢ trm_var (avar_f x) ∶ T -> ty_inv G x T.
Proof.
  intros. apply tight_to_inv; auto. eapply gen_to_tight_mut; eauto.
Qed.


Definition idf : var -> var := fun z => z.

Lemma rn_typ_id : forall T, rn_typ idf T = T.
Proof. intros. apply rn_typ_fix. unfold fixes, idf. auto. Qed.

Lemma rn_trm_id : forall t, rn_trm idf t = t.
Proof. intros. apply rn_trm_fix. unfold fixes, idf. auto. Qed.

Lemma rn_lit_id : forall l, rn_lit idf l = l.
Proof. intros. apply rn_lit_fix. unfold fixes, idf. auto. Qed.

Lemma fixes_out_id : forall D, fixes_out idf D.
Proof. unfold fixes_out, idf. auto. Qed.

Lemma ctx_incl_push_fresh : forall {A} (G : env A) x T, x # G -> ctx_incl G (G & x ~ T).
Proof.
  intros. apply ctx_incl_fresh. intros. rewrite dom_single. rewrite notin_singleton.
  intro; subst. auto.
Qed.

Lemma narrow_morph : forall G y S S1, G ⊢ S <: S1 -> y # G ->
    ty_morph idf (G & y ~ S1) (G & y ~ S).
Proof.
  unfold ty_morph. intros. rewrite rn_typ_id. unfold idf.
  apply binds_push_inv in H1. destruct H1 as [[? ?]|[? ?]]; subst.
  - eapply ty_sub. apply ty_var. apply binds_push_eq.
    eapply weaken_subtyp; eauto. apply ctx_incl_push_fresh; auto.
  - apply ty_var. apply binds_push_neq; auto.
Qed.

Lemma narrow_subtyp : forall G y S S1 A B, G & y ~ S1 ⊢ A <: B -> G ⊢ S <: S1 -> y # G ->
    G & y ~ S ⊢ A <: B.
Proof.
  intros. pose proof (@morph_subtyp _ _ _ H idf \{} _ (@fixes_out_id \{}) (narrow_morph H0 H1)) as Hn.
  rewrite !rn_typ_id in Hn. auto.
Qed.

(** * Canonical forms *)

Lemma canon_all : forall G x S T, inert G -> G ⊢ trm_var (avar_f x) ∶ typ_all S T ->
    exists L S' T', binds x (typ_all S' T') G /\ G ⊢ S <: S' /\
      (forall y, y \notin L -> G & y ~ S ⊢ open y T' <: open y T).
Proof.
  intros G x S T Hi Ht. forwards Hinv: gen_to_inv Hi Ht. clear Ht.
  remember (typ_all S T) as V. gen S T.
  induction Hinv; intros S0 T0 HeqV; inversion HeqV; subst.
  - exists (\{} : vars) S0 T0. splits; auto using prec_all.
    + apply subtyp_refl.
    + intros. apply subtyp_refl.
  - forwards (L1 & S' & T'' & Hb & Hs & Hb2): IHHinv S T; auto.
    exists (L \u L1 \u dom G) S' T''. splits; auto.
    + eapply subtyp_trans; eauto.
    + intros y Hy. notin_split. eapply subtyp_trans; [| apply H0; auto].
      apply narrow_subtyp with (S1 := S); auto.
Qed.

Lemma canon_con : forall G x Ts is' T, inert G -> G ⊢ trm_var (avar_f x) ∶ typ_con Ts is' T ->
    binds x (typ_con Ts is' T) G.
Proof.
  intros. forwards Hinv: gen_to_inv H H0. inversion Hinv; subst. apply prec_con; auto.
Qed.

Lemma canon_fld : forall G x a S T, inert G -> G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm a S T) ->
    exists U R, binds x (typ_bnd R) G /\ record_type R /\
      component (open x R) (typ_rcd (dec_trm a U U)) /\ G ⊢ S <: U /\ G ⊢ U <: T.
Proof.
  intros G x a S T Hi Ht. forwards Hinv: gen_to_inv Hi Ht. clear Ht.
  remember (typ_rcd (dec_trm a S T)) as V. gen S T.
  induction Hinv; intros S0 T0 HeqV; inversion HeqV; subst.
  - forwards (Hrd & R & Hb & Hr & Hc): prec_rcd Hi H. inversion Hrd; subst.
    exists T0 R. splits; auto; apply subtyp_refl.
  - forwards (U & R & Hb & Hr & Hc & H1 & H2): IHHinv S T; auto.
    exists U R. splits; eauto using subtyp_trans.
Qed.

(** * Inversion of term typing *)

Lemma ty_var_b_false : forall G n T, G ⊢ trm_var (avar_b n) ∶ T -> False.
Proof.
  intros. remember (trm_var (avar_b n)) as t. induction H; inversion Heqt; subst; auto.
Qed.

Lemma inv_app : forall G a b T, G ⊢ trm_app a b ∶ T ->
    exists x z S U, a = avar_f x /\ b = avar_f z /\
      G ⊢ trm_var (avar_f x) ∶ typ_all S U /\ G ⊢ trm_var (avar_f z) ∶ S /\ G ⊢ open z U <: T.
Proof.
  intros. remember (trm_app a b) as t. induction H; inversion Heqt; subst.
  - exists x z S T. splits; auto. apply subtyp_refl.
  - forwards (x & z & S & U' & E1 & E2 & Ha & Hb & Hc): IHty_trm; auto.
    exists x z S U'. splits; eauto using subtyp_trans.
Qed.

Lemma inv_sel : forall G a m T, G ⊢ trm_sel a m ∶ T ->
    exists x S U, a = avar_f x /\ G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm m S U) /\ G ⊢ U <: T.
Proof.
  intros. remember (trm_sel a m) as t. induction H; inversion Heqt; subst.
  - exists x S T. splits; auto. apply subtyp_refl.
  - forwards (x & S & U' & E1 & Ha & Hb): IHty_trm; auto.
    exists x S U'. splits; eauto using subtyp_trans.
Qed.

Lemma inv_asn : forall G a m b T, G ⊢ trm_asn a m b ∶ T ->
    exists x y S U, a = avar_f x /\ b = avar_f y /\
      G ⊢ trm_var (avar_f x) ∶ typ_rcd (dec_trm m S U) /\ G ⊢ trm_var (avar_f y) ∶ S /\ G ⊢ U <: T.
Proof.
  intros. remember (trm_asn a m b) as t. induction H; inversion Heqt; subst.
  - exists x y S T. splits; auto. apply subtyp_refl.
  - forwards (x & y & S & U' & E1 & E2 & Ha & Hb & Hc): IHty_trm; auto.
    exists x y S U'. splits; eauto using subtyp_trans.
Qed.

Lemma inv_new : forall G a avs T, G ⊢ trm_new a avs ∶ T ->
    exists x Ts is' U xs, a = avar_f x /\ G ⊢ trm_var (avar_f x) ∶ typ_con Ts is' U /\
      G ⊢ avs :: Ts /\ vars_of_avars xs avs /\ G ⊢ typ_bnd (open_rec_vars 1 xs U) <: T.
Proof.
  intros. remember (trm_new a avs) as t. induction H; inversion Heqt; subst.
  - exists x Ts is' T xs. splits; auto. apply subtyp_refl.
  - forwards (x & Ts & is' & U' & xs & E1 & Ha & Hb & Hc & Hd): IHty_trm; auto.
    exists x Ts is' U' xs. splits; eauto using subtyp_trans.
Qed.

Lemma inv_let : forall G T0 t u T, G ⊢ trm_let T0 t u ∶ T ->
    exists L, G ⊢ t ∶ T0 /\ forall x, x \notin L -> G & x ~ T0 ⊢ open x u ∶ T.
Proof.
  intros. remember (trm_let T0 t u) as t'. induction H; inversion Heqt'; subst.
  - exists L. split; auto.
  - forwards (L & Ha & Hb): IHty_trm; auto.
    exists (L \u dom G). split; auto. intros x Hx. notin_split.
    eapply ty_sub; eauto. eapply weaken_subtyp; eauto. apply ctx_incl_push_fresh; auto.
Qed.

Lemma inv_llit : forall G T0 l u T, G ⊢ trm_lit T0 l u ∶ T ->
    exists L, G ⊢ l ∶ T0 /\ forall x, x \notin L -> G & x ~ T0 ⊢ open x u ∶ T.
Proof.
  intros. remember (trm_lit T0 l u) as t'. induction H; inversion Heqt'; subst.
  - exists L. split; auto.
  - forwards (L & Ha & Hb): IHty_trm; auto.
    exists (L \u dom G). split; auto. intros x Hx. notin_split.
    eapply ty_sub; eauto. eapply weaken_subtyp; eauto. apply ctx_incl_push_fresh; auto.
Qed.


Scheme wc_mut := Induction for well_committed Sort Prop
with wca_mut := Induction for well_committed_avars Sort Prop
with wcl_mut := Induction for well_committed_lit Sort Prop
with wi_mut := Induction for well_init Sort Prop
with wis_mut := Induction for well_inits Sort Prop.
Combined Scheme init_mutind from wc_mut, wca_mut, wcl_mut, wi_mut, wis_mut.

Lemma fset_ext : forall {A} (E F : fset A), (forall x, x \in E <-> x \in F) -> E = F.
Proof. intros. apply fset_extens; unfold subset; intros; apply H; auto. Qed.

Lemma in_from_list : forall {A} (l : list A) x, x \in from_list l <-> List.In x l.
Proof.
  intros A l. induction l; intros; simpl.
  - rewrite from_list_nil. rewrite in_empty. tauto.
  - rewrite from_list_cons, in_union, in_singleton, IHl. intuition.
Qed.

(** * Effects under renaming *)

Definition rn_eff (f : var -> var) (e : effect) : effect := (f (fst e), snd e).

Lemma eff_morph : forall t E, ⊢e t ∶ E -> forall f D, fixes_out f D ->
    ⊢e rn_trm f t ∶ List.map (rn_eff f) E.
Proof.
  intros t E H. induction H; intros; simpl.
  - constructor.
  - constructor.
  - rewrite List.map_app. apply eff_let with (L := L \u D); [eauto|].
    intros z Hz. notin_split. forwards IH: H1 z H3 f D; auto.
    rewrite rn_open_trm in IH. rewrite H2 in IH by auto. auto.
  - apply eff_llit with (L := L \u D); auto.
    intros z Hz. notin_split. forwards IH: H0 z H2 f D; auto.
    rewrite rn_open_trm in IH. rewrite H1 in IH by auto. auto.
Qed.

Lemma def_eff_rn : forall f x ds, def_eff x (rn_defs f ds) = def_eff x ds.
Proof. intros. induction ds; simpl; auto. destruct a; simpl; auto. f_equal. auto. Qed.

Lemma def_eff_map : forall f x ds, List.map (rn_eff f) (def_eff x ds) = def_eff (f x) ds.
Proof. intros. induction ds; simpl; auto. destruct a; simpl; auto. f_equal. auto. Qed.

Lemma from_list_map_eq : forall {A B} (g : A -> B) l1 l2,
    from_list l1 = from_list l2 -> from_list (List.map g l1) = from_list (List.map g l2).
Proof.
  intros. apply fset_ext. intros y. rewrite !in_from_list, !List.in_map_iff.
  split; intros [a [Ha Hin]]; exists a; split; auto; rewrite <- in_from_list in *.
  - rewrite <- H. auto.
  - rewrite H. auto.
Qed.

(** * Init variables *)

Lemma init_var_of_binds : forall D vs z k, binds z k D -> z \in vs -> init_var D vs z k.
Proof. intros. destruct k; constructor; auto. Qed.

Lemma init_var_weaken : forall D vs z k, init_var D vs z k ->
    forall D' vs', ctx_incl D D' -> (forall y, y \in vs -> y \in vs') -> init_var D' vs' z k.
Proof.
  intros D vs z k H. induction H; intros; eauto using init_var.
Qed.

Definition c_morph (f : var -> var) (D D' : init_ctx) :=
  forall z, binds z committed D -> binds (f z) committed D'.

Definition v_morph (f : var -> var) (D : init_ctx) (vs : vars) (D' : init_ctx) (vs' : vars) :=
  forall z k, z \in vs -> binds z k D -> init_var D' vs' (f z) k.

Lemma init_var_morph : forall D vs z j, init_var D vs z j ->
    forall f D' vs', c_morph f D D' -> v_morph f D vs D' vs' -> init_var D' vs' (f z) j.
Proof.
  intros D vs z j H. induction H; intros; eauto using init_var.
Qed.

Lemma c_morph_concat : forall f Dm D D' E, fixes_out f Dm -> c_morph f D D' ->
    (forall z, z \in dom E -> z \notin Dm /\ z # D') -> c_morph f (D & E) (D' & E).
Proof.
  unfold c_morph. intros. apply binds_concat_inv in H2. destruct H2.
  - assert (Hz : z \in dom E) by (eapply get_some_inv; eauto).
    destruct (H1 _ Hz). rewrite H by auto. apply binds_concat_right; auto.
  - destruct H2. apply binds_concat_left; auto.
    intro Hc. destruct (H1 _ Hc). apply H5. apply get_some_inv with (v := committed). apply H0. auto.
Qed.

Lemma c_morph_push : forall f Dm D D' x k, fixes_out f Dm -> c_morph f D D' ->
    x \notin Dm -> x # D' -> c_morph f (D & x ~ k) (D' & x ~ k).
Proof.
  intros. apply c_morph_concat with (Dm := Dm); auto. intros. rewrite dom_single in H3.
  rewrite in_singleton in H3. subst. auto.
Qed.

Lemma v_morph_push_vs : forall f Dm D vs D' vs' x k, fixes_out f Dm ->
    v_morph f D vs D' vs' -> x \notin Dm -> x # D' ->
    v_morph f (D & x ~ k) (vs \u \{x}) (D' & x ~ k) (vs' \u \{x}).
Proof.
  unfold v_morph. intros. apply binds_push_inv in H4. destruct H4 as [[? ?]|[? ?]]; subst.
  - rewrite H by auto. apply init_var_of_binds; auto. rewrite in_union. right. apply in_singleton_self.
  - rewrite in_union in H3. destruct H3; [| rewrite in_singleton in H3; false].
    eapply init_var_weaken; eauto.
    + apply ctx_incl_push_fresh; auto.
    + intros. rewrite in_union. auto.
Qed.

Lemma v_morph_push_comm : forall f Dm D vs D' vs' x, fixes_out f Dm ->
    v_morph f D vs D' vs' -> x \notin Dm -> x # D' ->
    v_morph f (D & x ~ committed) vs (D' & x ~ committed) vs'.
Proof.
  unfold v_morph. intros. apply binds_push_inv in H4. destruct H4 as [[? ?]|[? ?]]; subst.
  - rewrite H by auto. apply init_var_commit. apply binds_push_eq.
  - eapply init_var_weaken; eauto. apply ctx_incl_push_fresh; auto.
Qed.

Lemma v_morph_fresh : forall f Dm D D' E vs, fixes_out f Dm ->
    (forall z, z \in vs -> z \in dom E /\ z \notin Dm) ->
    v_morph f (D & E) vs (D' & E) vs.
Proof.
  unfold v_morph. intros. destruct (H0 _ H1). rewrite H by auto.
  apply init_var_of_binds; auto. apply binds_concat_inv in H2. destruct H2.
  - apply binds_concat_right; auto.
  - destruct H2. false.
Qed.

Ltac spec_ih_init :=
  match goal with
  | Hf : fixes_out ?f ?Dm, Hm : ty_morph ?f ?G ?G', Hc : c_morph ?f ?D ?D' |- _ =>
    repeat match goal with
           | H : forall f Dm G' D', fixes_out f Dm -> ty_morph f G G' -> c_morph f D D' -> _ |- _ =>
             specialize (H f Dm G' D' Hf Hm Hc); simpl in H
           end;
    try match goal with
        | Hv : v_morph ?f ?D ?vs ?D' ?vs' |- _ =>
          repeat match goal with
                 | H : forall f Dm G' D' vs', fixes_out f Dm -> ty_morph f G G' -> c_morph f D D' ->
                                         v_morph f D vs D' vs' -> _ |- _ =>
                   specialize (H f Dm G' D' vs' Hf Hm Hc Hv); simpl in H
                 end
        end
  end.

Lemma fresh_facts : forall L Dm (G' : ctx) (D' : init_ctx) x ys f, fixes_out f Dm ->
    fresh (L \u Dm \u dom G' \u dom D') (S (length ys)) (x :: ys) ->
    fresh L (S (length ys)) (x :: ys) /\ List.map f (x :: ys) = (x :: ys)%list /\
    x \notin Dm /\ x # G' /\ x # D' /\ x \notin from_list ys /\
    (forall y, y \in from_list ys -> y \notin Dm /\ y # G' /\ y # D').
Proof.
  intros. forwards (Hx & Hxys & Hys): fresh_cons_inv H0. notin_split.
  assert (A1 : fresh L (S (length ys)) (x :: ys)).
  { apply fresh_sub with (L2 := L \u Dm \u dom G' \u dom D'); auto.
    intros. rewrite !in_union. auto. }
  assert (A2 : List.map f (x :: ys) = (x :: ys)%list).
  { apply map_fixes_fresh with (D := Dm) (L := L \u Dm \u dom G' \u dom D') (n := S (length ys)); auto.
    intros. rewrite !in_union. auto. }
  splits; auto.
  intros. forwards Hy: Hys H5. notin_split. auto.
Qed.

Lemma ty_morph_con : forall f Dm G G' x ys Ts T, fixes_out f Dm -> ty_morph f G G' ->
    length ys = length_s Ts -> List.map f (x :: ys) = (x :: ys)%list ->
    x \notin Dm -> x # G' -> x \notin from_list ys ->
    (forall y, y \in from_list ys -> y \notin Dm /\ y # G') ->
    ty_morph f (G & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)
               (G' & ys ~** to_list (rn_typs f Ts) & x ~ open_vars (x :: ys) (rn_typ f T)).
Proof.
  intros. replace (open_vars (x :: ys) (rn_typ f T)) with (rn_typ f (open_vars (x :: ys) T))
    by (rewrite (rn_open_vars_typ f (x :: ys) 0 T), H2; auto).
  apply ty_morph_push with (D := Dm); auto.
  - rewrite dom_concat. rewrite notin_union. split; auto.
    rewrite dom_singles_rev; auto. rewrite to_list_rn_typs, List.length_map. auto.
  - rewrite to_list_rn_typs. apply ty_morph_singles with (D := Dm); auto.
Qed.

Ltac find_hyps :=
  match goal with
  | Hf : fixes_out ?f ?Dm, Hm : ty_morph ?f ?G ?G', Hc : c_morph ?f ?D ?D' |- _ =>
    rename Hf into HF; rename Hm into HM; rename Hc into HC
  end;
  try match goal with
      | Hv : v_morph _ _ _ _ _ |- _ => rename Hv into HV
      end.

Lemma init_morph_mut :
  (forall G D t, G ⸴ D ⊢c t -> forall f Dm G' D', fixes_out f Dm -> ty_morph f G G' ->
      c_morph f D D' -> G' ⸴ D' ⊢c rn_trm f t) /\
  (forall G D (avs : avars), G ⸴ D ⊢c avs -> forall f Dm G' D', fixes_out f Dm -> ty_morph f G G' ->
      c_morph f D D' -> G' ⸴ D' ⊢c rn_avars f avs) /\
  (forall G D (l : lit), G ⸴ D ⊢c l -> forall f Dm G' D', fixes_out f Dm -> ty_morph f G G' ->
      c_morph f D D' -> G' ⸴ D' ⊢c rn_lit f l) /\
  (forall G D vs t i, G ⸴ D ⸴ vs ⊢i t ∶ i -> forall f Dm G' D' vs', fixes_out f Dm -> ty_morph f G G' ->
      c_morph f D D' -> v_morph f D vs D' vs' -> G' ⸴ D' ⸴ vs' ⊢i rn_trm f t ∶ i) /\
  (forall G D vs (avs : avars) is', G ⸴ D ⸴ vs ⊢i avs :: is' -> forall f Dm G' D' vs', fixes_out f Dm ->
      ty_morph f G G' -> c_morph f D D' -> v_morph f D vs D' vs' -> G' ⸴ D' ⸴ vs' ⊢i rn_avars f avs :: is').
Proof.
  apply init_mutind; intros; spec_ih_init; simpl; find_hyps.
  (* commit_var *)
  - apply commit_var. apply HC. auto.
  (* commit_all_elim *)
  - apply commit_all_elim; auto.
  (* commit_new *)
  - pose proof (morph_trm t HF HM) as Ht. simpl in Ht. eapply commit_new; eauto.
  (* commit_rcd_elim *)
  - apply commit_rcd_elim; auto.
  (* commit_fld_asn *)
  - apply (@commit_fld_asn _ _ _ committed); auto.
  (* commit_let *)
  - apply commit_let with (L := L \u Dm \u dom G' \u dom D'); auto. intros z Hz. notin_split.
    forwards IH: H0 z f Dm (G' & z ~ rn_typ f T) (D' & z ~ committed); auto.
    + apply ty_morph_push with (D := Dm); auto.
    + apply c_morph_push with (Dm := Dm); auto.
    + rewrite rn_open_trm in IH. rewrite HF in IH by auto. auto.
  (* commit_llit *)
  - apply commit_llit with (L := L \u Dm \u dom G' \u dom D'); auto. intros z Hz. notin_split.
    forwards IH: H0 z f Dm (G' & z ~ rn_typ f T) (D' & z ~ committed); auto.
    + apply ty_morph_push with (D := Dm); auto.
    + apply c_morph_push with (Dm := Dm); auto.
    + rewrite rn_open_trm in IH. rewrite HF in IH by auto. auto.
  (* committed_nil *)
  - constructor.
  (* committed_cons *)
  - constructor; auto.
  (* commit_all_intro *)
  - apply commit_all_intro with (L := L \u Dm \u dom G' \u dom D'); auto. intros z Hz. notin_split.
    forwards IH: H z f Dm (G' & z ~ rn_typ f T) (D' & z ~ committed); auto.
    + apply ty_morph_push with (D := Dm); auto.
    + apply c_morph_push with (Dm := Dm); auto.
    + rewrite rn_open_trm in IH. rewrite HF in IH by auto. auto.
  (* commit_con_intro *)
  - apply commit_con_intro with (L := L \u Dm \u dom G' \u dom D') (i := i).
    + rewrite len_rn_typs. auto.
    + intros x ys Hlen Hfr. rewrite len_rn_typs in Hlen.
      forwards (HfL & Hmap & Hx1 & Hx2 & Hx3 & Hxys & Hys): fresh_facts HF Hfr.
      forwards (E & HE & Heq): h x ys Hlen HfL.
      exists (List.map (rn_eff f) E). split.
      * assert (Eq : rn_trm f (open_vars (x :: ys) t) = open_vars (x :: ys) (rn_trm f t))
          by (rewrite (rn_open_vars_trm f (x :: ys) 0 t), Hmap; auto).
        rewrite <- Eq. apply (eff_morph HE HF).
      * rewrite def_eff_rn. 
        assert (Hfx : f x = x) by (apply HF; auto).
        rewrite <- Hfx at 1. rewrite <- def_eff_map. apply from_list_map_eq. auto.
    + intros x ys Hlen Hfr. rewrite len_rn_typs in Hlen.
      forwards (HfL & Hmap & Hx1 & Hx2 & Hx3 & Hxys & Hys): fresh_facts HF Hfr.
      assert (Hlen' : length ys = length is') by (rewrite Hlen; auto).
      assert (HM' : ty_morph f (Gamma & ys ~** to_list Ts & x ~ open_vars (x :: ys) T)
                      (G' & ys ~** to_list (rn_typs f Ts) & x ~ open_vars (x :: ys) (rn_typ f T))).
      { apply ty_morph_con with (Dm := Dm); auto.
        intros y Hy. forwards (? & ? & ?): Hys Hy. auto. }
      assert (HC' : c_morph f (Delta & ys ~** is' & x ~ free) (D' & ys ~** is' & x ~ free)).
      { apply c_morph_push with (Dm := Dm); auto.
        -- apply c_morph_concat with (Dm := Dm); auto.
           intros z Hz. rewrite dom_singles_rev in Hz; auto. forwards (? & ? & ?): Hys Hz. auto.
        -- rewrite dom_concat, notin_union. split; auto. rewrite dom_singles_rev; auto. }
      assert (HV' : v_morph f (Delta & ys ~** is' & x ~ free) (from_list ys \u \{x})
                      (D' & ys ~** is' & x ~ free) (from_list ys \u \{x})).
      { rewrite <- !concat_assoc. apply v_morph_fresh with (Dm := Dm); auto.
        intros z Hz. rewrite dom_concat, dom_singles_rev, dom_single; auto.
        rewrite in_union in *. destruct Hz as [Hz|Hz].
        -- forwards (? & ? & ?): Hys Hz. auto.
        -- rewrite in_singleton in Hz. subst. split; auto. right. apply in_singleton_self. }
      pose proof (H x ys Hlen HfL f Dm _ _ _ HF HM' HC' HV') as IH.
      rewrite (rn_open_vars_trm f (x :: ys) 0 t), Hmap in IH. auto.
  (* init_var_binds *)
  - apply init_var_binds. eapply init_var_morph; eauto.
  (* init_commit *)
  - apply init_commit; auto.
  (* init_new_free *)
  - pose proof (morph_trm t HF HM) as Ht. simpl in Ht. eapply init_new_free; eauto.
  (* init_fld_asn_ac *)
  - eapply init_fld_asn_ac; eauto.
  (* init_fld_asn_ff *)
  - eapply init_fld_asn_ff; eauto.
  (* init_let *)
  - apply init_let with (L := L \u Dm \u dom G' \u dom D') (i := i); auto. intros z Hz. notin_split.
    assert (HM' : ty_morph f (Gamma & z ~ T) (G' & z ~ rn_typ f T))
      by (apply ty_morph_push with (D := Dm); auto).
    assert (HC' : c_morph f (Delta & z ~ i) (D' & z ~ i))
      by (apply c_morph_push with (Dm := Dm); auto).
    assert (HV' : v_morph f (Delta & z ~ i) (vs \u \{z}) (D' & z ~ i) (vs' \u \{z}))
      by (apply v_morph_push_vs with (Dm := Dm); auto).
    pose proof (H0 z ltac:(auto) f Dm _ _ _ HF HM' HC' HV') as IH.
    rewrite rn_open_trm in IH. rewrite HF in IH by auto. auto.
  (* init_llit *)
  - apply init_llit with (L := L \u Dm \u dom G' \u dom D'); auto. intros z Hz. notin_split.
    assert (HM' : ty_morph f (Gamma & z ~ T) (G' & z ~ rn_typ f T))
      by (apply ty_morph_push with (D := Dm); auto).
    assert (HC' : c_morph f (Delta & z ~ committed) (D' & z ~ committed))
      by (apply c_morph_push with (Dm := Dm); auto).
    assert (HV' : v_morph f (Delta & z ~ committed) vs (D' & z ~ committed) vs')
      by (apply v_morph_push_comm with (Dm := Dm); auto).
    pose proof (H0 z ltac:(auto) f Dm _ _ _ HF HM' HC' HV') as IH.
    rewrite rn_open_trm in IH. rewrite HF in IH by auto. auto.
  (* inits *)
  - constructor.
  - constructor; auto.
Qed.

Lemma commit_morph : forall G D t, G ⸴ D ⊢c t -> forall f Dm G' D', fixes_out f Dm ->
    ty_morph f G G' -> c_morph f D D' -> G' ⸴ D' ⊢c rn_trm f t.
Proof. apply init_morph_mut. Qed.

Lemma commit_lit_morph : forall G D (l : lit), G ⸴ D ⊢c l -> forall f Dm G' D', fixes_out f Dm ->
    ty_morph f G G' -> c_morph f D D' -> G' ⸴ D' ⊢c rn_lit f l.
Proof. apply init_morph_mut. Qed.

Lemma init_morph : forall G D vs t i, G ⸴ D ⸴ vs ⊢i t ∶ i -> forall f Dm G' D' vs',
    fixes_out f Dm -> ty_morph f G G' -> c_morph f D D' -> v_morph f D vs D' vs' ->
    G' ⸴ D' ⸴ vs' ⊢i rn_trm f t ∶ i.
Proof. apply init_morph_mut. Qed.


Ltac gather_vars :=
  let A := gather_vars_with (fun x : vars => x) in
  let B := gather_vars_with (fun x : var => \{x}) in
  let C := gather_vars_with (fun x : ctx => dom x \u fv_ctx x) in
  let D := gather_vars_with (fun x : init_ctx => dom x) in
  let E := gather_vars_with (fun x : typ => fv_typ x) in
  let F := gather_vars_with (fun x : trm => fv_trm x) in
  let G := gather_vars_with (fun x : effects => fv_effs x) in
  let H := gather_vars_with (fun x : heap => dom x) in
  constr:(A \u B \u C \u D \u E \u F \u G \u H).

Ltac pick_fresh x := let L := gather_vars in pick_fresh_gen L x.

Definition sub1 (z x : var) : var -> var := fun w => If w = z then x else w.

Lemma sub1_fixes : forall z x, fixes_out (sub1 z x) \{z}.
Proof.
  unfold fixes_out, sub1. intros. case_if; auto. subst. false. apply H. apply in_singleton_self.
Qed.

Lemma sub1_eq : forall z x, sub1 z x z = x.
Proof. unfold sub1. intros. case_if; auto. Qed.

Lemma fixes_sub1 : forall z x L, z \notin L -> fixes (sub1 z x) L.
Proof.
  unfold fixes, sub1. intros. case_if; auto.
Qed.

Lemma fv_ctx_binds : forall G x T z, binds x T G -> z \notin fv_ctx G -> z \notin fv_typ T.
Proof. intros. unfold fv_ctx in H0. eapply fv_in_values_binds; eauto. Qed.

Lemma rn_open_sub1 : forall z x u, z \notin fv_trm u -> rn_trm (sub1 z x) (open z u) = open x u.
Proof.
  intros. rewrite rn_open_trm. rewrite sub1_eq. rewrite rn_trm_fix; auto. apply fixes_sub1; auto.
Qed.

Lemma rn_open_sub1_typ : forall z x U, z \notin fv_typ U -> rn_typ (sub1 z x) (open z U) = open x U.
Proof.
  intros. rewrite rn_open_typ. rewrite sub1_eq. rewrite rn_typ_fix; auto. apply fixes_sub1; auto.
Qed.

Lemma rn_sub1_typ : forall z x U, z \notin fv_typ U -> rn_typ (sub1 z x) U = U.
Proof. intros. apply rn_typ_fix. apply fixes_sub1; auto. Qed.

(** Substituting a variable for a cofinitely bound one *)

Lemma ty_morph_sub1 : forall G z S x, z # G -> z \notin fv_ctx G -> z \notin fv_typ S ->
    G ⊢ trm_var (avar_f x) ∶ S -> ty_morph (sub1 z x) (G & z ~ S) G.
Proof.
  unfold ty_morph. intros. apply binds_push_inv in H3. destruct H3 as [[? ?]|[? ?]]; subst.
  - rewrite sub1_eq, rn_sub1_typ; auto.
  - unfold sub1 at 1. case_if. rewrite rn_sub1_typ; [| eapply fv_ctx_binds; eauto].
    apply ty_var; auto.
Qed.

Lemma subst_trm : forall L G S u U x,
    (forall z, z \notin L -> G & z ~ S ⊢ open z u ∶ U) ->
    G ⊢ trm_var (avar_f x) ∶ S -> G ⊢ open x u ∶ U.
Proof.
  intros. pick_fresh z. notin_split.
  forwards Hm: ty_morph_sub1 G z S x; auto.
  forwards IH: morph_trm (H z ltac:(auto)) (@sub1_fixes z x) Hm.
  rewrite rn_open_sub1, rn_sub1_typ in IH; auto.
Qed.

Lemma subst_trm_open : forall L G S u U x,
    (forall z, z \notin L -> G & z ~ S ⊢ open z u ∶ open z U) ->
    G ⊢ trm_var (avar_f x) ∶ S -> G ⊢ open x u ∶ open x U.
Proof.
  intros. pick_fresh z. notin_split.
  forwards Hm: ty_morph_sub1 G z S x; auto.
  forwards IH: morph_trm (H z ltac:(auto)) (@sub1_fixes z x) Hm.
  rewrite rn_open_sub1, rn_open_sub1_typ in IH; auto.
Qed.

Lemma subst_subtyp_open : forall L G S A B x,
    (forall z, z \notin L -> G & z ~ S ⊢ open z A <: open z B) ->
    G ⊢ trm_var (avar_f x) ∶ S -> G ⊢ open x A <: open x B.
Proof.
  intros. pick_fresh z. notin_split.
  forwards Hm: ty_morph_sub1 G z S x; auto.
  forwards IH: morph_subtyp (H z ltac:(auto)) (@sub1_fixes z x) Hm.
  rewrite !rn_open_sub1_typ in IH; auto.
Qed.

Lemma weaken_bind_trm : forall L G S u U x, x # G ->
    (forall z, z \notin L -> G & z ~ S ⊢ open z u ∶ U) ->
    forall z, z \notin L \u \{x} -> G & x ~ S & z ~ S ⊢ open z u ∶ U.
Proof.
  introv Hx Hb Hz. notin_split. eapply weaken_trm; eauto.
  unfold ctx_incl. intros w T Hw. apply binds_push_inv in Hw. destruct Hw as [[? ?]|[? ?]]; subst.
  - apply binds_push_eq.
  - apply binds_push_neq; auto. apply binds_push_neq; auto.
    intro; subst. eapply binds_fresh_inv; eauto.
Qed.

Lemma rename_trm : forall L G S u U x, x # G ->
    (forall z, z \notin L -> G & z ~ S ⊢ open z u ∶ U) ->
    G & x ~ S ⊢ open x u ∶ U.
Proof.
  intros. apply subst_trm with (L := L \u \{x}) (S := S).
  - apply weaken_bind_trm; auto.
  - apply ty_var. apply binds_push_eq.
Qed.

(** Init typing versions *)

Lemma init_var_committed : forall D vs x, init_var D vs x committed -> binds x committed D.
Proof.
  intros. remember committed as c. induction H; subst; try discriminate; auto.
  inversion H0; subst; auto.
Qed.

Lemma init_var_free : forall D vs x, init_var D vs x free -> binds x free D /\ x \in vs.
Proof.
  intros. remember free as c. induction H; subst; try discriminate; auto.
  inversion H0; subst; auto.
Qed.

Lemma init_var_cases : forall D vs x i, init_var D vs x i ->
    binds x committed D \/ (x \in vs /\ exists k, binds x k D).
Proof.
  intros. induction H; eauto.
Qed.

Lemma c_morph_sub1 : forall D z i x, (i = committed -> binds x committed D) ->
    c_morph (sub1 z x) (D & z ~ i) D.
Proof.
  unfold c_morph. intros. apply binds_push_inv in H0. destruct H0 as [[? ?]|[? ?]]; subst.
  - rewrite sub1_eq. auto.
  - unfold sub1. case_if. auto.
Qed.

Lemma init_subst : forall L G D vs S i t i' x,
    (forall z, z \notin L -> G & z ~ S ⸴ D & z ~ i ⸴ vs \u \{z} ⊢i open z t ∶ i') ->
    G ⊢ trm_var (avar_f x) ∶ S -> init_var D vs x i ->
    G ⸴ D ⸴ vs ⊢i open x t ∶ i'.
Proof.
  intros. pick_fresh z. notin_split.
  forwards Hm: ty_morph_sub1 G z S x; auto.
  assert (Hc : c_morph (sub1 z x) (D & z ~ i) D).
  { apply c_morph_sub1. intros; subst. eapply init_var_committed; eauto. }
  assert (Hv : v_morph (sub1 z x) (D & z ~ i) (vs \u \{z}) D vs).
  { unfold v_morph. intros w k Hw Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[? ?]]; subst.
    - rewrite sub1_eq. auto.
    - unfold sub1. case_if. rewrite in_union, in_singleton in Hw. destruct Hw; [|false].
      apply init_var_of_binds; auto. }
  forwards IH: init_morph (H z ltac:(auto)) (@sub1_fixes z x) Hm Hc Hv.
  rewrite rn_open_sub1 in IH; auto.
Qed.

Lemma ty_morph_rename : forall G z x T, z # G -> z \notin fv_ctx G -> z \notin fv_typ T -> x # G ->
    ty_morph (sub1 z x) (G & z ~ T) (G & x ~ T).
Proof.
  unfold ty_morph. intros. apply binds_push_inv in H3. destruct H3 as [[? ?]|[? ?]]; subst.
  - rewrite sub1_eq, rn_sub1_typ; auto. apply ty_var. apply binds_push_eq.
  - unfold sub1 at 1. case_if. rewrite rn_sub1_typ; [| eapply fv_ctx_binds; eauto].
    apply ty_var. apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
Qed.

Lemma init_rename_comm : forall L G D vs T u i x, x # G -> x # D ->
    (forall z, z \notin L -> G & z ~ T ⸴ D & z ~ committed ⸴ vs ⊢i open z u ∶ i) ->
    G & x ~ T ⸴ D & x ~ committed ⸴ vs ⊢i open x u ∶ i.
Proof.
  intros. pick_fresh z. notin_split.
  forwards Hm: ty_morph_rename G z x T; auto.
  assert (Hc : c_morph (sub1 z x) (D & z ~ committed) (D & x ~ committed)).
  { unfold c_morph. intros w Hw. apply binds_push_inv in Hw. destruct Hw as [[? ?]|[? ?]]; subst.
    - rewrite sub1_eq. apply binds_push_eq.
    - unfold sub1. case_if. apply binds_push_neq; auto. intro; subst.
      eapply binds_fresh_inv; eauto. }
  assert (Hv : v_morph (sub1 z x) (D & z ~ committed) vs (D & x ~ committed) vs).
  { unfold v_morph. intros w k Hw Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[? ?]]; subst.
    - rewrite sub1_eq. apply init_var_commit. apply binds_push_eq.
    - unfold sub1. case_if. apply init_var_of_binds; auto. apply binds_push_neq; auto.
      intro; subst. eapply binds_fresh_inv; eauto. }
  forwards IH: init_morph (H1 z ltac:(auto)) (@sub1_fixes z x) Hm Hc Hv.
  rewrite rn_open_sub1 in IH; auto.
Qed.

Lemma commit_subst : forall L G D S (t : trm) x,
    (forall z, z \notin L -> G & z ~ S ⸴ D & z ~ committed ⊢c open z t) ->
    G ⊢ trm_var (avar_f x) ∶ S -> binds x committed D ->
    G ⸴ D ⊢c open x t.
Proof.
  intros. pick_fresh z. notin_split.
  forwards Hm: ty_morph_sub1 G z S x; auto.
  assert (Hc : c_morph (sub1 z x) (D & z ~ committed) D) by (apply c_morph_sub1; auto).
  pose proof (commit_morph (H z ltac:(auto)) (@sub1_fixes z x) Hm Hc) as IH.
  rewrite rn_open_sub1 in IH; auto.
Qed.

Lemma map_rn_eff_fix : forall f E, fixes f (fv_effs E) -> List.map (rn_eff f) E = E.
Proof.
  intros. induction E; simpl in *; auto. fixes_split. f_equal; auto.
  destruct a. unfold rn_eff. simpl. f_equal. apply H. apply in_singleton_self.
Qed.

Lemma eff_subst : forall L t E x,
    (forall z, z \notin L -> ⊢e open z t ∶ E) -> ⊢e open x t ∶ E.
Proof.
  intros. pick_fresh z. notin_split.
  forwards IH: eff_morph (H z ltac:(auto)) (@sub1_fixes z x).
  rewrite rn_open_sub1, map_rn_eff_fix in IH; auto. apply fixes_sub1; auto.
Qed.

(** * Inversions of init typing *)

Lemma commit_var_inv : forall G D x, G ⸴ D ⊢c trm_var (avar_f x) -> binds x committed D.
Proof. intros. inversion H; auto. Qed.

Lemma init_var_inv : forall G D vs x i, G ⸴ D ⸴ vs ⊢i trm_var (avar_f x) ∶ i -> init_var D vs x i.
Proof.
  intros. inversion H; subst; auto. apply init_var_commit. eapply commit_var_inv; eauto.
Qed.

Lemma commit_avars_inv : forall G D avs, G ⸴ D ⊢c avs ->
    forall x, List.In (avar_f x) avs -> binds x committed D.
Proof.
  intros G D avs H. induction H; intros; simpl in *.
  - false.
  - destruct H1; auto. inversion H1; subst. eapply commit_var_inv; eauto.
Qed.


(** * Literal typing inversions *)

Lemma lit_inv_all : forall G (l : lit) S T, G ⊢ l ∶ typ_all S T ->
    exists t L, l = lit_fun S t /\ forall y, y \notin L -> G & y ~ S ⊢ open y t ∶ open y T.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma lit_not_bnd : forall G (l : lit) T, G ⊢ l ∶ typ_bnd T -> False.
Proof. intros. inversion H. Qed.

Lemma lit_inv_con : forall G (l : lit) Ts is' T, G ⊢ l ∶ typ_con Ts is' T ->
    exists ds t, l = lit_con Ts is' T ds t.
Proof. intros. inversion H; subst. eauto. Qed.

(** * Heap correspondence *)

Lemma hc_item : forall G Sigma x T, heap_correspond G Sigma -> binds x T G -> ty_item_s G Sigma x.
Proof. intros. destruct H. apply H1. eapply get_some_inv; eauto. Qed.

Lemma hc_all : forall G Sigma x S T, heap_correspond G Sigma -> binds x (typ_all S T) G ->
    exists t L, binds x (item_lit (lit_fun S t)) Sigma /\
      forall y, y \notin L -> G & y ~ S ⊢ open y t ∶ open y T.
Proof.
  intros. forwards Hi: hc_item H H0. inversion Hi; subst.
  - forwards Heq: binds_functional H0 H1. subst.
    forwards (t & L & Hl & Ht): lit_inv_all H3. subst. eauto.
  - forwards Heq: binds_functional H0 H1. discriminate.
Qed.

Lemma hc_con : forall G Sigma x Ts is' T, heap_correspond G Sigma -> binds x (typ_con Ts is' T) G ->
    exists ds t, binds x (item_lit (lit_con Ts is' T ds t)) Sigma /\
      G ⊢ lit_con Ts is' T ds t ∶ typ_con Ts is' T.
Proof.
  intros. forwards Hi: hc_item H H0. inversion Hi; subst.
  - forwards Heq: binds_functional H0 H1. subst.
    forwards (ds & t & Hl): lit_inv_con H3. subst. eauto.
  - forwards Heq: binds_functional H0 H1. discriminate.
Qed.

Lemma hc_bnd : forall G Sigma x R, heap_correspond G Sigma -> binds x (typ_bnd R) G ->
    exists hds, binds x (item_obj R hds) Sigma /\ G ⊢ hds ∶ open x R.
Proof.
  intros. forwards Hi: hc_item H H0. inversion Hi; subst.
  - forwards Heq: binds_functional H0 H1. subst. false. eapply lit_not_bnd; eauto.
  - forwards Heq: binds_functional H0 H1. inversion Heq; subst. eauto.
Qed.

(** * Heap definitions *)

Lemma label_of_hd_typed : forall G (hd : heap_def) D, G ⊢ hd ∶d D -> label_of hd = label_of D.
Proof. intros. inversion H; subst; auto. Qed.

Lemma hd_trm_inv : forall G a o D, G ⊢ heap_def_trm a o ∶d D ->
    exists T, D = dec_trm a T T /\ (forall y, o = Some y -> G ⊢ trm_var (avar_f y) ∶ T).
Proof.
  intros. inversion H; subst; eexists; split; eauto; intros; try discriminate.
  inversion H0; subst; auto.
Qed.

Lemma labels_has_in : forall (hds : heap_defs) hd, labels_has hds hd -> List.In hd hds.
Proof.
  intros hds. unfold labels_has, get_labeld, ListGetLabeled. induction hds; simpl; intros.
  - discriminate.
  - case_if; auto. inversion H. auto.
Qed.

Lemma hasnt_not_has : forall (hds : heap_defs) l hd, labels_hasnt hds l -> labels_has hds hd ->
    label_of hd <> l.
Proof.
  unfold labels_hasnt, labels_has. intros. intro; subst. rewrite H in H0. discriminate.
Qed.

Lemma hds_has : forall G (hds : heap_defs) R, G ⊢ hds ∶ R -> forall D, component R (typ_rcd D) ->
    exists hd, labels_has hds hd /\ G ⊢ hd ∶d D.
Proof.
  intros G hds R H. induction H; intros D' Hc.
  - comp_rcd. exists d. split; auto. unfold labels_has, get_labeld, ListGetLabeled. simpl.
    case_if; auto.
  - inversion Hc; subst.
    + match goal with Hc4 : component T (typ_rcd _) |- _ => forwards (hd & Hh & Ht): IHty_defs Hc4 end. exists hd. split; auto.
      unfold labels_has, get_labeld, ListGetLabeled in *. simpl. case_if; auto.
      false. forwards Hn: hasnt_not_has H1 Hh. auto.
    + comp_rcd. exists d. split; auto. unfold labels_has, get_labeld, ListGetLabeled. simpl.
      case_if; auto.
Qed.

Lemma hds_has_inv : forall G (hds : heap_defs) R, G ⊢ hds ∶ R -> forall hd, labels_has hds hd ->
    exists D, component R (typ_rcd D) /\ G ⊢ hd ∶d D.
Proof.
  intros G hds R H. induction H; intros hd Hh;
    unfold labels_has, get_labeld, ListGetLabeled in Hh; simpl in Hh.
  - case_if; inversion Hh; subst. eauto.
  - case_if.
    + inversion Hh; subst. eauto.
    + forwards (D' & Hc & Ht): IHty_defs hd; auto. exists D'. split; auto.
Qed.

(** * Field update *)

Lemma defs_update_exists : forall (hds : heap_defs) a o y,
    labels_has hds (heap_def_trm a o) -> exists hds', defs_update hds a y hds'.
Proof.
  intros hds. unfold labels_has, get_labeld, ListGetLabeled. induction hds; simpl; intros.
  - discriminate.
  - case_if.
    + inversion H; subst. eexists. constructor.
    + forwards (hds' & Hu): IHhds H. eexists. constructor; eauto.
Qed.

Lemma defs_update_hasnt : forall hds a y hds' l, defs_update hds a y hds' ->
    labels_hasnt hds l -> labels_hasnt hds' l.
Proof.
  unfold labels_hasnt, get_labeld, ListGetLabeled. intros. induction H; simpl in *; auto.
  all: case_if in H0; try discriminate; try case_if; auto; try contradiction.
Qed.

Lemma defs_update_has : forall hds a y hds', defs_update hds a y hds' ->
    labels_has hds' (heap_def_trm a (Some y)) \/ exists d, List.In d hds' /\ label_of d = label_trm a.
Proof.
  intros. induction H.
  - right. exists (heap_def_trm a (Some x)). simpl. auto.
  - destruct IHdefs_update as [Hh|(d0 & Hin & Hl)].
    + right. exists (heap_def_trm a (Some x)). split; auto. simpl. right. apply labels_has_in; auto.
    + right. exists d0. simpl. auto.
Qed.

Lemma hasnt_not_in : forall (hds : heap_defs) l d, labels_hasnt hds l -> List.In d hds -> label_of d <> l.
Proof.
  unfold labels_hasnt, get_labeld, ListGetLabeled. intros hds. induction hds; simpl; intros.
  - contradiction.
  - revert H; case_if; intros H; [discriminate|]. destruct H0; subst; auto.
Qed.

Lemma defs_update_typ : forall G (hds : heap_defs) R, G ⊢ hds ∶ R -> forall a y hds',
    defs_update hds a y hds' ->
    (forall V, component R (typ_rcd (dec_trm a V V)) -> G ⊢ trm_var (avar_f y) ∶ V) ->
    G ⊢ hds' ∶ R.
Proof.
  intros G hds R H. induction H; intros a y hds' Hu Hy.
  - inversion Hu; subst.
    + forwards (T & E & _): hd_trm_inv H. subst. constructor. constructor. apply Hy. auto.
    + inversion H5.
  - inversion Hu; subst.
    + forwards (T' & E & _): hd_trm_inv H0. subst. constructor; auto.
      constructor. apply Hy. auto.
    + constructor; auto.
      * eapply IHty_defs; eauto.
      * eapply defs_update_hasnt; eauto.
Qed.

Lemma hasnt_effs : forall (hds : heap_defs) x a, labels_hasnt hds (label_trm a) ->
    ~ List.In (x, a) (heap_defs_effs x hds).
Proof.
  intros hds. induction hds; intros; simpl; auto.
  unfold labels_hasnt, get_labeld, ListGetLabeled in H. simpl in H. revert H. case_if; intros H; [discriminate|].
  destruct a; simpl in *; auto. destruct o; simpl; auto.
  intro Hc. destruct Hc as [Hc|Hc].
  - inversion Hc; subst. auto.
  - eapply IHhds; eauto.
Qed.

Lemma effs_update_sub : forall hds a y hds' x e, defs_update hds a y hds' ->
    List.In e (heap_defs_effs x hds') -> List.In e (heap_defs_effs x hds).
Proof.
  intros. induction H; simpl in *.
  - destruct o; simpl; auto.
  - destruct d; simpl in *; auto. destruct o; simpl in *; auto. destruct H0; auto.
Qed.

Lemma effs_update_not_a : forall G (hds' : heap_defs) R, G ⊢ hds' ∶ R -> forall hds a y x,
    defs_update hds a y hds' -> ~ List.In (x, a) (heap_defs_effs x hds').
Proof.
  intros G hds' R H. induction H; intros hds a y x Hu.
  - inversion Hu; subst; simpl.
    + auto.
    + match goal with Hn : defs_update _ _ _ nil |- _ => inversion Hn end.
  - inversion Hu; subst; simpl.
    + apply hasnt_effs. auto.
    + match goal with Hu6 : defs_update _ _ _ ds |- _ => forwards Hh: defs_update_has Hu6 end. destruct d; simpl.
      * eapply IHty_defs; eauto.
      * destruct o; simpl; [eapply IHty_defs; eauto|].
        intro Hc. destruct Hc as [Hc|Hc].
        -- inversion Hc; subst. destruct Hh as [Hh|(d0 & Hin & Hl)].
           ++ forwards Hn: hasnt_not_in H1 (labels_has_in Hh). simpl in Hn. auto.
           ++ forwards Hn: hasnt_not_in H1 Hin. simpl in Hn. auto.
        -- eapply IHty_defs; eauto.
Qed.

Lemma points_to_update : forall hds a y hds' z, defs_update hds a y hds' ->
    z \in heap_defs_points_to hds' -> z \in heap_defs_points_to hds \/ z = y.
Proof.
  intros. induction H; simpl in *.
  - rewrite in_union, in_singleton in H0. destruct H0; auto.
    destruct o; simpl; auto. left. rewrite in_union. auto.
  - destruct d; simpl in *; auto. destruct o; simpl in *; auto.
    rewrite in_union in *. destruct H0; auto. destruct (IHdefs_update H0); auto.
Qed.

Lemma committed_update : forall D hds a y hds', committed_heap_defs D hds ->
    defs_update hds a y hds' -> binds y committed D -> committed_heap_defs D hds'.
Proof.
  intros. gen hds'. induction H; intros hds' Hu; inversion Hu; subst.
  - constructor; auto. constructor; auto.
  - constructor; auto.
Qed.

Lemma committed_defs_in : forall D hds hd, committed_heap_defs D hds -> List.In hd hds ->
    committed_heap_def D hd.
Proof.
  intros. induction H; simpl in *; [false|]. destruct H0; subst; auto.
Qed.

(** * Splitting environments *)

Lemma binds_split : forall {A} (E : env A) x v, binds x v E ->
    exists E1 E2, E = E1 & x ~ v & E2 /\ x # E2.
Proof.
  intros A E. induction E using env_ind; intros.
  - false. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in H. destruct H as [[? ?]|[? ?]]; subst.
    + exists E (empty : env A). rewrite concat_empty_r. split; auto.
    + forwards (E1 & E2 & Heq & Hn): IHE H0. subst. exists E1 (E2 & x ~ v).
      rewrite concat_assoc. split; auto.
Qed.

Lemma binds_middle_change : forall {A} (E1 E2 : env A) x a b z w, z <> x ->
    binds z w (E1 & x ~ a & E2) -> binds z w (E1 & x ~ b & E2).
Proof.
  unfold binds. intros. rewrite !get_concat, !get_single in *. case_if; auto.
Qed.

Lemma dom_middle_change : forall {A} (E1 E2 : env A) x a b,
    dom (E1 & x ~ a & E2) = dom (E1 & x ~ b & E2).
Proof. intros. rewrite !dom_concat, !dom_single. auto. Qed.


(** * Weakening of commitment / init typing *)

Lemma ty_morph_id : forall G G', ctx_incl G G' -> ty_morph idf G G'.
Proof. unfold ty_morph. intros. rewrite rn_typ_id. apply ty_var. apply H. auto. Qed.

Lemma commit_weaken : forall G D (t : trm), G ⸴ D ⊢c t -> forall G' D', ctx_incl G G' ->
    (forall z, binds z committed D -> binds z committed D') -> G' ⸴ D' ⊢c t.
Proof.
  intros. forwards H': commit_morph H (@fixes_out_id \{}) (ty_morph_id H0).
  - unfold c_morph, idf. eauto.
  - rewrite rn_trm_id in H'. auto.
Qed.

Lemma commit_lit_weaken : forall G D (l : lit), G ⸴ D ⊢c l -> forall G' D', ctx_incl G G' ->
    (forall z, binds z committed D -> binds z committed D') -> G' ⸴ D' ⊢c l.
Proof.
  intros. forwards H': commit_lit_morph H (@fixes_out_id \{}) (ty_morph_id H0).
  - unfold c_morph, idf. eauto.
  - rewrite rn_lit_id in H'. auto.
Qed.

Lemma init_weaken : forall G D vs (t : trm) i, G ⸴ D ⸴ vs ⊢i t ∶ i -> forall G' D' vs',
    ctx_incl G G' -> (forall z, binds z committed D -> binds z committed D') ->
    (forall z k, z \in vs -> binds z k D -> binds z k D') -> (forall z, z \in vs -> z \in vs') ->
    G' ⸴ D' ⸴ vs' ⊢i t ∶ i.
Proof.
  intros. forwards H': init_morph H (@fixes_out_id \{}) (ty_morph_id H0).
  - unfold c_morph, idf. eauto.
  - unfold v_morph, idf. intros. apply init_var_of_binds; auto.
  - rewrite rn_trm_id in H'. auto.
Qed.

(** * Stack typing *)

Inductive dom_le : list eff_ctx -> list eff_ctx -> Prop :=
| dom_le_nil : dom_le nil nil
| dom_le_cons : forall E E' Es Es', (forall z, z \in dom E -> z \in dom E') -> dom_le Es Es' ->
    dom_le (E :: Es) (E' :: Es').

Lemma dom_le_refl : forall Es, dom_le Es Es.
Proof. intros. induction Es; constructor; auto. Qed.

Lemma ty_stack_weaken : forall G D Es Fs T i effss U, ty_stack G D Es Fs T i effss U ->
    forall G' D' Es', ctx_incl G G' -> (forall z, binds z committed D -> binds z committed D') ->
    (forall z k, z \in list_dom_union Es -> binds z k D -> binds z k D') -> dom_le Es Es' ->
    ty_stack G' D' Es' Fs T i effss U.
Proof.
  intros G D Es Fs T i effss U H. induction H; intros G' D' Es' HG HC HV Hle;
    inversion Hle; subst; simpl in *.
  - match goal with H : dom_le nil _ |- _ => inversion H; subst end.
    constructor. eapply weaken_subtyp; eauto.
  - apply ty_stack_let with (L := L) (T := T) (i' := i').
    + apply IHty_stack; auto.
    + intros. eapply weaken_trm; eauto. apply ctx_incl_push; auto.
    + intros. eapply init_weaken; eauto.
      * apply ctx_incl_push; auto.
      * intros z Hz. apply binds_push_inv in Hz. destruct Hz as [[? ?]|[? ?]]; subst.
        -- apply binds_push_eq.
        -- apply binds_push_neq; auto.
      * intros z k Hz Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[Hne Hb]]; subst.
        -- apply binds_push_eq.
        -- apply binds_push_neq; auto. apply HV; auto. rewrite in_union in *.
           destruct Hz as [Hz|Hz]; auto. rewrite in_singleton in Hz. false.
      * intros z Hz. rewrite in_union in *. destruct Hz; auto.
    + auto.
  - apply ty_stack_ret_free with (T := T).
    + apply IHty_stack; auto.
    + eapply weaken_trm; eauto.
    + eapply init_weaken; eauto. intros. apply HV; auto. rewrite in_union. auto.
  - apply ty_stack_ret_committed with (T := T).
    + apply IHty_stack; auto. intros. apply HV; auto. rewrite in_union. auto.
    + eapply weaken_trm; eauto.
    + eapply init_weaken; eauto. intros. apply HV; auto. rewrite in_union. auto.
Qed.

Lemma ty_stack_nonempty : forall G D Es Fs T i effss U, ty_stack G D Es Fs T i effss U ->
    exists E Es' e es, Es = (E :: Es')%list /\ effss = (e :: es)%list.
Proof. intros. inversion H; subst; eauto 6. Qed.

(** * Free sub-heaps *)

Lemma fsh_wch : forall G D Sigma Es, free_sub_heaps G D Sigma Es -> well_committed_heap G D Sigma.
Proof. intros. induction H; auto. Qed.

Lemma committed_defs_weaken : forall D hds D', committed_heap_defs D hds ->
    (forall z, binds z committed D -> binds z committed D') -> committed_heap_defs D' hds.
Proof.
  intros. induction H; constructor; auto. inversion H1; subst; constructor; auto.
Qed.

Lemma committed_item_weaken : forall G D itm G' D', committed_heap_item G D itm ->
    ctx_incl G G' -> (forall z, binds z committed D -> binds z committed D') ->
    committed_heap_item G' D' itm.
Proof.
  intros. inversion H; subst.
  - constructor. eapply commit_lit_weaken; eauto.
  - constructor. eapply committed_defs_weaken; eauto.
Qed.

Lemma free_sub_heap_binds_dom : forall E Sigma D z e, free_sub_heap E Sigma D -> binds z e E ->
    z \in dom Sigma.
Proof.
  intros. destruct (H _ _ H0) as [_ (itm & Hb & _)]. eapply get_some_inv; eauto.
Qed.

Lemma fsh_extend : forall G D Sigma Es x T k itm, free_sub_heaps G D Sigma Es ->
    x # G -> x # D -> x # Sigma ->
    (k = committed -> committed_heap_item (G & x ~ T) (D & x ~ k) itm) ->
    free_sub_heaps (G & x ~ T) (D & x ~ k) (Sigma & x ~ itm) Es.
Proof.
  intros. induction H.
  - constructor. destruct H as (Hd1 & Hd2 & Hc). splits.
    + rewrite !dom_push. rewrite Hd1. auto.
    + rewrite !dom_push. rewrite Hd2. auto.
    + intros z itm' Hz Hb. apply binds_push_inv in Hz. apply binds_push_inv in Hb.
      destruct Hz as [[? ?]|[? Hz]]; destruct Hb as [[? ?]|[? Hb]]; subst; try congruence.
      * auto.
      * eapply committed_item_weaken; eauto.
        -- apply ctx_incl_push_fresh; auto.
        -- intros. apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
  - constructor; auto. unfold free_sub_heap in *. intros z effs Hz.
    forwards (Hfx & itm' & Hb & Hf): H4 Hz. split; auto.
    assert (Hzx : z <> x).
    { intro; subst. apply H2. eapply get_some_inv; eauto. }
    exists itm'. split.
    + apply binds_push_neq; auto.
    + inversion Hf; subst. constructor. destruct H6 as (Hb1 & Hb2 & Hp). splits.
      * apply binds_push_neq; auto.
      * auto.
      * intros w Hw. destruct (Hp w Hw) as [Hw'|[Hw1 Hw2]].
        -- left. apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
        -- right. split; auto. apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
Qed.


(** * Effect inversions *)

Lemma eff_var_inv : forall a E, ⊢e trm_var a ∶ E -> E = nil.
Proof. intros. inversion H; auto. Qed.
Lemma eff_sel_inv : forall a m E, ⊢e trm_sel a m ∶ E -> E = nil.
Proof. intros. inversion H; auto. Qed.
Lemma eff_app_inv : forall a b E, ⊢e trm_app a b ∶ E -> E = nil.
Proof. intros. inversion H; auto. Qed.
Lemma eff_new_inv : forall a avs E, ⊢e trm_new a avs ∶ E -> E = nil.
Proof. intros. inversion H; auto. Qed.
Lemma eff_asn_inv : forall x a y E, ⊢e trm_asn (avar_f x) a (avar_f y) ∶ E ->
    E = nil \/ E = ((x, a) :: nil)%list.
Proof. intros. inversion H; auto. Qed.

Lemma eff_let_inv : forall T t u E, ⊢e trm_let T t u ∶ E ->
    exists L e1 e2, E = (e1 ++ e2)%list /\ ⊢e t ∶ e1 /\ forall x, x \notin L -> ⊢e open x u ∶ e2.
Proof.
  intros. inversion H; subst.
  - exists (\{} : vars) (nil : effects) (nil : effects). splits; auto; try constructor.
  - exists L eff1 eff2. splits; auto.
Qed.

Lemma eff_llit_inv : forall T l u E, ⊢e trm_lit T l u ∶ E ->
    exists L, forall x, x \notin L -> ⊢e open x u ∶ E.
Proof.
  intros. inversion H; subst.
  - exists (\{} : vars). intros. constructor.
  - exists L. auto.
Qed.

(** * Init inversions *)

Lemma init_let_inv : forall G D vs T t u i, G ⸴ D ⸴ vs ⊢i trm_let T t u ∶ i ->
    exists L i0, G ⸴ D ⸴ vs ⊢i t ∶ i0 /\
      forall x, x \notin L -> G & x ~ T ⸴ D & x ~ i0 ⸴ vs \u \{x} ⊢i open x u ∶ i.
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. exists L committed. split.
    + apply init_commit; auto.
    + intros. apply init_commit; auto.
  - exists L i0. split; auto.
Qed.

Lemma init_llit_inv : forall G D vs T l u i, G ⸴ D ⸴ vs ⊢i trm_lit T l u ∶ i ->
    exists L, G ⸴ D ⊢c l /\
      forall x, x \notin L -> G & x ~ T ⸴ D & x ~ committed ⸴ vs ⊢i open x u ∶ i.
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. exists L. split; auto. intros. apply init_commit; auto.
  - exists L. split; auto.
Qed.

Lemma init_sel_inv : forall G D vs x a i, G ⸴ D ⸴ vs ⊢i trm_sel (avar_f x) a ∶ i ->
    i = committed /\ binds x committed D.
Proof.
  intros. inversion H; subst. inversion H0; subst. split; auto. eapply commit_var_inv; eauto.
Qed.

Lemma init_app_inv : forall G D vs x z i, G ⸴ D ⸴ vs ⊢i trm_app (avar_f x) (avar_f z) ∶ i ->
    i = committed /\ binds x committed D /\ binds z committed D.
Proof.
  intros. inversion H; subst. inversion H0; subst. splits; auto; eapply commit_var_inv; eauto.
Qed.

Lemma init_asn_inv : forall G D vs x a y i, G ⸴ D ⸴ vs ⊢i trm_asn (avar_f x) a (avar_f y) ∶ i ->
    (i = committed /\ (exists ix, init_var D vs x ix) /\ binds y committed D) \/
    (i = free /\ init_var D vs x free /\ init_var D vs y free).
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. left. splits; auto.
    + exists committed. apply init_var_commit. eapply commit_var_inv; eauto.
    + eapply commit_var_inv; eauto.
  - left. splits; eauto using init_var_inv.
    apply init_var_committed with (vs := vs). eapply init_var_inv; eauto.
  - right. splits; eauto using init_var_inv.
Qed.

Lemma init_new_inv : forall G D vs c avs i, G ⸴ D ⸴ vs ⊢i trm_new (avar_f c) avs ∶ i ->
    binds c committed D /\
    ((i = free /\ exists Ts is' T, G ⊢ trm_var (avar_f c) ∶ typ_con Ts is' T /\
                                   G ⸴ D ⸴ vs ⊢i avs :: is') \/
     (i = committed /\ exists Ts is' T, G ⊢ trm_var (avar_f c) ∶ typ_con Ts is' T /\
                                        all_comm_unspec is' /\ G ⸴ D ⊢c avs)).
Proof.
  intros. inversion H; subst.
  - inversion H0; subst. split; [eapply commit_var_inv; eauto|]. right. split; eauto 10.
  - split; [eapply commit_var_inv; eauto|]. left. split; eauto 10.
Qed.

(** * Misc environment facts *)

Lemma binds_map_inv : forall (A B : Type) (f : A -> B) (E : env A) z k, binds z k (map f E) ->
    exists v, binds z v E /\ k = f v.
Proof.
  intros A B f E. induction E using env_ind; intros z k Hb.
  { rewrite map_empty in Hb. false. eapply binds_empty_inv; eauto. }
  rewrite map_push in Hb. apply binds_push_inv in Hb. destruct Hb as [[? ?]|[Hne Hb0]]; subst.
  - exists v. split; auto.
  - forwards (v' & Hb & Hk): IHE Hb0. exists v'. split; auto.
Qed.

Lemma in_dom_binds : forall (A : Type) (E : env A) z, z \in dom E -> exists v, binds z v E.
Proof. intros. forwards (v & Hv): get_some H. eauto. Qed.

Lemma binds_in_dom : forall (A : Type) (E : env A) z v, binds z v E -> z \in dom E.
Proof. intros. eapply get_some_inv; eauto. Qed.

(** * Records from definitions *)

Lemma ty_defs_record : forall G (ds : defs) R, G ⊢ ds ∶ R ->
    exists ls, record_typ R ls /\ forall l, l \in ls -> get_labeld_list l ds <> None.
Proof.
  intros. induction H.
  - exists \{label_of D}. split.
    + constructor; auto. destruct H; constructor.
    + intros. rewrite in_singleton in H0. subst. simpl.
      destruct H; simpl; case_if; discriminate.
  - destruct IHty_defs as (ls & Hr & Hl). assert (Hlab : label_of d = label_of D) by (destruct H0; auto).
    exists (ls \u \{label_of D}). split.
    + constructor; auto.
      * destruct H0; constructor.
      * intro Hc. apply Hl in Hc. unfold labels_hasnt, get_labeld, ListGetLabeled in H1.
        rewrite <- Hlab in Hc. auto.
    + intros l Hin. simpl. case_if; [discriminate|]. rewrite in_union in Hin. destruct Hin; auto.
      rewrite in_singleton in H2. subst. false.
Qed.

Lemma liblen : forall A (l : list A), LibList.length l = length l.
Proof. intros. induction l; simpl; auto. rewrite LibList.length_cons. rewrite IHl. lia. Qed.

Lemma pick_freshes : forall L n, exists x ys, length ys = n /\ fresh L (S n) (x :: ys).
Proof.
  intros. destruct (var_freshes L (S n)) as [xs Hf]. destruct xs as [|x ys]; [simpl in Hf; false|].
  exists x ys. split; auto. forwards Hl: fresh_length Hf. rewrite liblen in Hl. simpl in Hl. lia.
Qed.

Lemma lit_inert : forall G (l : lit) T, G ⊢ l ∶ T -> inert_typ T.
Proof.
  intros. inversion H; subst.
  - constructor.
  - constructor.
    destruct (pick_freshes (L \u fv_typ T0) (length_s Ts)) as (x & ys & Hlen & Hf). rewrite <- Hlen in Hf.
    assert (HfL : fresh L (S (length ys)) (x :: ys)).
    { apply fresh_sub with (L2 := L \u fv_typ T0); auto. intros. rewrite in_union. auto. }
    pose proof (H0 x ys Hlen HfL) as Hds.
    forwards (ls & Hr & _): ty_defs_record Hds.
    apply record_type_open_vars_inv with (zs := (x :: ys)%list) (L := L \u fv_typ T0)
      (n := S (length ys)) (k := 0); auto.
    + intros. rewrite in_union. auto.
    + exists ls. auto.
Qed.


(** * Heap correspondence extension *)

Lemma ty_hdef_weaken : forall G (hd : heap_def) D, G ⊢ hd ∶d D -> forall G', ctx_incl G G' -> G' ⊢ hd ∶d D.
Proof. intros. inversion H; subst; constructor. eapply weaken_trm; eauto. Qed.

Lemma ty_hdefs_weaken : forall G (hds : heap_defs) R, G ⊢ hds ∶ R -> forall G', ctx_incl G G' -> G' ⊢ hds ∶ R.
Proof.
  intros G hds R H. induction H; intros.
  - constructor. eapply ty_hdef_weaken; eauto.
  - constructor; auto. eapply ty_hdef_weaken; eauto.
Qed.

Lemma ty_item_weaken : forall G Sigma z x T itm, ty_item_s G Sigma z -> x # G -> x # Sigma ->
    ty_item_s (G & x ~ T) (Sigma & x ~ itm) z.
Proof.
  intros. inversion H; subst.
  - apply ty_item_lit_s with (T := T0) (l := l).
    + apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
    + apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
    + eapply weaken_lit; eauto. apply ctx_incl_push_fresh; auto.
  - apply ty_item_obj_s with (U := U) (hds := hds).
    + apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
    + apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
    + eapply ty_hdefs_weaken; eauto. apply ctx_incl_push_fresh; auto.
Qed.

Lemma hc_extend : forall G Sigma x T itm, heap_correspond G Sigma -> x # G -> x # Sigma ->
    ty_item_s (G & x ~ T) (Sigma & x ~ itm) x -> heap_correspond (G & x ~ T) (Sigma & x ~ itm).
Proof.
  intros. destruct H as [Hd Hi]. split.
  - rewrite !dom_push. rewrite Hd. auto.
  - intros z Hz. rewrite dom_push, in_union, in_singleton in Hz. destruct Hz; subst; auto.
    apply ty_item_weaken; auto.
Qed.

(** * Renaming by lists *)

Fixpoint ren_list (xs ys : list var) (z : var) : var :=
  match xs, ys with
  | (x :: xs')%list, (y :: ys')%list => If z = x then y else ren_list xs' ys' z
  | _, _ => z
  end.

Lemma ren_list_out : forall xs ys z, z \notin from_list xs -> ren_list xs ys z = z.
Proof.
  intros xs. induction xs; intros; destruct ys; simpl; auto.
  rewrite from_list_cons, notin_union, notin_singleton in H. destruct H. case_if. auto.
Qed.

Lemma ren_list_fixes : forall xs ys, fixes_out (ren_list xs ys) (from_list xs).
Proof. unfold fixes_out. intros. apply ren_list_out; auto. Qed.

Lemma ren_list_map : forall xs ys L n, fresh L n xs -> length xs = length ys ->
    List.map (ren_list xs ys) xs = ys.
Proof.
  intros xs. induction xs; intros; destruct ys; simpl in *; try discriminate; auto.
  destruct n; [false|]. destruct H. case_if. f_equal.
  transitivity (List.map (ren_list xs ys) xs).
  - apply List.map_ext_in. intros z Hz. case_if; auto.
    forwards Hn: fresh_in_notin H1 (proj2 (in_from_list _ _) Hz).
    rewrite notin_union in Hn. destruct Hn as [_ Hn]. rewrite notin_singleton in Hn. false.
  - apply IHxs with (L := L \u \{a}) (n := n); auto.
Qed.

Lemma singles_ren : forall {A} (P : var -> A -> Prop) ys' vs ys L n,
    fresh L n ys' -> length ys' = length vs -> List.Forall2 P ys vs ->
    forall z v, binds z v (ys' ~** vs) -> P (ren_list ys' ys z) v.
Proof.
  intros A P ys'. induction ys'; intros vs ys L n Hf Hl HF z v Hb; destruct vs; simpl in Hl;
    try discriminate.
  - rewrite singles_rev_nil in Hb. false. eapply binds_empty_inv; eauto.
  - inversion HF; subst. rewrite singles_rev_cons in Hb; auto.
    destruct n; [simpl in Hf; false|]. destruct Hf as [Ha Hf].
    apply binds_concat_inv in Hb. destruct Hb as [Hb|[Hn Hb]].
    + forwards Hin: (@binds_singles_in A) Hb; auto.
      forwards Hn: fresh_in_notin Hf Hin. rewrite notin_union, notin_singleton in Hn.
      simpl. case_if. { destruct Hn; false. } eapply IHys'; eauto.
    + apply binds_single_inv in Hb. destruct Hb; subst. simpl. case_if. auto.
Qed.

Lemma singles_in_values : forall {A} (ys : list var) (vs : list A) z v,
    length ys = length vs -> binds z v (ys ~** vs) -> List.In v vs.
Proof.
  intros A ys. induction ys; intros; destruct vs; simpl in H; try discriminate.
  - rewrite singles_rev_nil in H0. false. eapply binds_empty_inv; eauto.
  - rewrite singles_rev_cons in H0; auto. apply binds_concat_inv in H0.
    destruct H0 as [Hb|[Hn Hb]].
    + right. eapply IHys; eauto.
    + apply binds_single_inv in Hb. destruct Hb; subst. left. auto.
Qed.

(** * Lists of actual arguments *)

Lemma vars_of_avars_func : forall xs ys avs, vars_of_avars xs avs -> vars_of_avars ys avs -> xs = ys.
Proof.
  intros xs ys avs H. gen ys. induction H; intros ys' Hv; inversion Hv; subst; auto.
  f_equal. auto.
Qed.

Lemma vars_of_avars_len : forall xs avs, vars_of_avars xs avs -> length xs = length avs.
Proof. intros. induction H; simpl; auto. Qed.

Lemma ty_avars_len : forall G (avs : avars) Ts, G ⊢ avs :: Ts -> length avs = length_s Ts.
Proof. intros. induction H; simpl; auto. Qed.

Lemma ty_avars_forall2 : forall G (avs : avars) Ts, G ⊢ avs :: Ts -> forall ys, vars_of_avars ys avs ->
    List.Forall2 (fun y T => G ⊢ trm_var (avar_f y) ∶ T) ys (to_list Ts).
Proof.
  intros G avs Ts H. induction H; intros ys Hv; inversion Hv; subst; simpl; constructor; auto.
Qed.

Lemma inits_forall2 : forall G D vs (avs : avars) is', G ⸴ D ⸴ vs ⊢i avs :: is' ->
    forall ys, vars_of_avars ys avs -> List.Forall2 (fun y k => init_var D vs y k) ys is'.
Proof.
  intros. gen ys. induction H; intros ys Hv; inversion Hv; subst; constructor; auto.
  eapply init_var_inv; eauto.
Qed.

Lemma commit_avars_forall : forall G D (avs : avars), G ⸴ D ⊢c avs ->
    forall ys, vars_of_avars ys avs -> List.Forall (fun y => binds y committed D) ys.
Proof.
  intros. gen ys. induction H; intros ys Hv; inversion Hv; subst; constructor; auto.
  eapply commit_var_inv; eauto.
Qed.

Lemma all_comm_unspec_forall : forall is', all_comm_unspec is' ->
    List.Forall (fun k => k = committed \/ k = unspecified) is'.
Proof. intros. induction H; constructor; auto. Qed.

Lemma forall2_of_foralls : forall {A B} (P : A -> Prop) (Q : B -> Prop) xs ys,
    length xs = length ys -> List.Forall P xs -> List.Forall Q ys ->
    List.Forall2 (fun x y => P x /\ Q y) xs ys.
Proof.
  intros A B P Q xs. induction xs; intros; destruct ys; simpl in H; try discriminate; constructor.
  - inversion H0. inversion H1. auto.
  - inversion H0. inversion H1. auto.
Qed.

Lemma in_to_list_fv : forall Ts S z, List.In S (to_list Ts) -> z \in fv_typ S -> z \in fv_typs Ts.
Proof.
  intros Ts. induction Ts; simpl; intros; [false|]. rewrite in_union.
  destruct H; subst; eauto.
Qed.

(** * Heap definitions from definitions *)

Lemma open_hdefs : forall k z ds,
    open_rec k z (heap_defs_of_defs ds) = heap_defs_of_defs (open_rec k z ds).
Proof.
  intros. induction ds; simpl in *; auto. f_equal; auto. destruct a; auto.
Qed.

Lemma open_vars_hdefs : forall zs k ds,
    open_rec_vars k zs (heap_defs_of_defs ds) = heap_defs_of_defs (open_rec_vars k zs ds).
Proof.
  intros zs. induction zs; intros; simpl; auto. rewrite open_hdefs. auto.
Qed.

Lemma hdefs_points_to : forall ds, heap_defs_points_to (heap_defs_of_defs ds) = \{}.
Proof. intros. induction ds; simpl; auto. destruct a; simpl; auto. Qed.

Lemma hdefs_effs : forall x ds, heap_defs_effs x (heap_defs_of_defs ds) = def_eff x ds.
Proof. intros. induction ds; simpl; auto. destruct a; simpl; auto. f_equal. auto. Qed.

Lemma def_eff_open : forall x k z ds, def_eff x (open_rec k z ds) = def_eff x ds.
Proof. intros. induction ds; simpl in *; auto. destruct a; simpl; auto. f_equal. auto. Qed.

Lemma def_eff_open_vars : forall x zs k ds, def_eff x (open_rec_vars k zs ds) = def_eff x ds.
Proof. intros x zs. induction zs; intros; simpl; auto. rewrite IHzs. apply def_eff_open. Qed.

Lemma ty_defs_to_heap : forall G (ds : defs) R, G ⊢ ds ∶ R -> forall G',
    G' ⊢ heap_defs_of_defs ds ∶ R.
Proof.
  intros G ds R H. induction H; intros; simpl.
  - constructor. destruct H; constructor.
  - constructor; auto.
    + destruct H0; constructor.
    + unfold labels_hasnt, get_labeld, ListGetLabeled in *. unfold heap_defs_of_defs.
      assert (Hl : forall d0, label_of (heap_def_of_def d0) = label_of d0) by (destruct d0; auto).
      clear H H0 IHty_defs. induction ds; simpl in *; auto.
      rewrite Hl. rewrite Hl. revert H1. case_if; intros; [discriminate|]. rewrite <- (Hl d). auto.
Qed.

Lemma heap_defs_effs_fst : forall x hds w l, List.In (w, l) (heap_defs_effs x hds) -> w = x.
Proof.
  intros x hds. induction hds; simpl; intros; [false|].
  destruct a; eauto. destruct o; eauto. simpl in H. destruct H; eauto. inversion H; auto.
Qed.


Lemma free_heap_item_mono : forall D E z itm x e, free_heap_item D E z itm -> z <> x ->
    free_heap_item D (E & x ~ e) z itm.
Proof.
  intros. inversion H; subst. constructor. destruct H1 as (Hb1 & Hb2 & Hp). splits.
  - auto.
  - apply binds_push_neq; auto.
  - intros w Hw. destruct (Hp w Hw) as [Hc|[Hd Hf]]; auto. right. split; auto.
    rewrite dom_push, in_union. auto.
Qed.

Lemma free_sub_heap_add : forall E Sigma D x T hds,
    (forall z effs, z <> x -> binds z effs E ->
        (forall y a, (y, a) \in from_list effs -> y = z) /\
        exists itm, binds z itm Sigma /\ free_heap_item D E z itm) ->
    binds x free D -> binds x (item_obj T hds) Sigma ->
    (forall w, w \in heap_defs_points_to hds -> well_pointed D (E & x ~ heap_defs_effs x hds) w) ->
    free_sub_heap (E & x ~ heap_defs_effs x hds) Sigma D.
Proof.
  unfold free_sub_heap. intros. apply binds_push_inv in H3. destruct H3 as [[? ?]|[? ?]]; subst.
  - split.
    + intros. rewrite in_from_list in H3. eapply heap_defs_effs_fst; eauto.
    + exists (item_obj T hds). split; auto. constructor. splits; auto.
  - forwards (Hf & itm & Hb & Hi): H H3 H4. split; auto. exists itm. split; auto.
    apply free_heap_item_mono; auto.
Qed.

Lemma free_sub_heap_empty : forall Sigma D, free_sub_heap empty Sigma D.
Proof. unfold free_sub_heap. intros. false. eapply binds_empty_inv; eauto. Qed.

Lemma fsh_inv : forall G D Sigma E Es, free_sub_heaps G D Sigma (E :: Es) ->
    all_notin (dom E) (list_dom_union Es) /\ free_sub_heap E Sigma D /\ free_sub_heaps G D Sigma Es.
Proof. intros. inversion H; subst. auto. Qed.

Lemma free_sub_heap_binds_free : forall E Sigma D z e, free_sub_heap E Sigma D -> binds z e E ->
    binds z free D.
Proof.
  intros. forwards (_ & itm & _ & Hi): H H0. inversion Hi; subst. destruct H1. auto.
Qed.

Lemma free_sub_heap_dom_free : forall E Sigma D z, free_sub_heap E Sigma D -> z \in dom E ->
    binds z free D.
Proof.
  intros. forwards (e & He): in_dom_binds H0. eapply free_sub_heap_binds_free; eauto.
Qed.

Lemma list_dom_union_free : forall G D Sigma Es z, free_sub_heaps G D Sigma Es ->
    z \in list_dom_union Es -> binds z free D.
Proof.
  intros. induction H; simpl in *.
  - rewrite in_empty in H0. false.
  - rewrite in_union in H0. destruct H0; auto. eapply free_sub_heap_dom_free; eauto.
Qed.

(** Allocation of a new free object on the top level *)

Lemma fsh_add_top : forall G D Sigma E Es x T hds, free_sub_heaps G D Sigma (E :: Es) ->
    binds x free D -> binds x (item_obj T hds) Sigma -> heap_defs_points_to hds = \{} ->
    x \notin list_dom_union Es ->
    free_sub_heaps G D Sigma ((E & x ~ heap_defs_effs x hds) :: Es).
Proof.
  intros. forwards (Ha & Hf & Hfs): fsh_inv H. constructor; auto.
  - unfold all_notin in *. intros z Hz. rewrite dom_push, in_union, in_singleton in Hz.
    destruct Hz; subst; auto.
  - apply free_sub_heap_add with (T := T); auto.
    all: try solve [intros; apply Hf; auto].
    intros w Hw. rewrite H2 in Hw. rewrite in_empty in Hw. false.
Qed.

Lemma fsh_push_level : forall G D Sigma Es x T hds, free_sub_heaps G D Sigma Es ->
    binds x free D -> binds x (item_obj T hds) Sigma -> heap_defs_points_to hds = \{} ->
    x \notin list_dom_union Es ->
    free_sub_heaps G D Sigma ((x ~ heap_defs_effs x hds) :: Es).
Proof.
  intros. constructor; auto.
  - unfold all_notin. intros z Hz. rewrite dom_single, in_singleton in Hz. subst. auto.
  - rewrite <- (concat_empty_l (x ~ heap_defs_effs x hds)).
    apply free_sub_heap_add with (T := T); auto.
    all: try solve [intros; false; eapply binds_empty_inv; eauto].
    intros w Hw. rewrite H2 in Hw. rewrite in_empty in Hw. false.
Qed.

(** Change of a single heap cell *)

Lemma fsh_change_at : forall G D Sigma Sigma' Es x, free_sub_heaps G D Sigma Es ->
    x \notin list_dom_union Es -> dom Sigma' = dom Sigma ->
    (forall z v, z <> x -> (binds z v Sigma' <-> binds z v Sigma)) ->
    (forall itm, binds x itm Sigma' -> binds x committed D -> committed_heap_item G D itm) ->
    free_sub_heaps G D Sigma' Es.
Proof.
  intros. induction H; simpl in *.
  - constructor. destruct H as (Hd1 & Hd2 & Hc). splits; auto.
    + rewrite H1. auto.
    + intros z itm Hz Hb. destruct (classicT (z = x)); subst; auto.
      apply Hc with (x := z); auto. apply H2; auto.
  - notin_split. constructor; auto. unfold free_sub_heap in *. intros z effs Hz.
    forwards (Hfx & itm & Hb & Hi): H4 Hz. split; auto. exists itm. split; auto.
    apply H2; auto. intro; subst. apply H0. eapply binds_in_dom; eauto.
Qed.

(** Committing a whole level *)

Definition commit_env (E : eff_ctx) : init_ctx := map (fun _ => committed) E.

Lemma binds_commit_env : forall E z k, binds z k (commit_env E) -> k = committed.
Proof. unfold commit_env. intros. forwards (v & _ & Hk): binds_map_inv H. auto. Qed.

Lemma binds_commit_env_in : forall E z, z \in dom E -> binds z committed (commit_env E).
Proof.
  unfold commit_env. intros. forwards (v & Hv): in_dom_binds H.
  apply (binds_map (fun _ : effects => committed) Hv).
Qed.

Lemma dom_commit_env : forall E, dom (commit_env E) = dom E.
Proof. intros. unfold commit_env. apply dom_map. Qed.

Lemma binds_commit_ext : forall D E z k, binds z k (D & commit_env E) ->
    (z \in dom E /\ k = committed) \/ (z \notin dom E /\ binds z k D).
Proof.
  intros. apply binds_concat_inv in H. destruct H as [Hb|[Hn Hb]].
  - left. split.
    + rewrite <- dom_commit_env. eapply binds_in_dom; eauto.
    + eapply binds_commit_env; eauto.
  - right. rewrite dom_commit_env in Hn. auto.
Qed.

Lemma binds_commit_ext_out : forall D E z k, z \notin dom E -> binds z k D ->
    binds z k (D & commit_env E).
Proof. intros. apply binds_concat_left; auto. rewrite dom_commit_env. auto. Qed.

Lemma binds_commit_ext_committed : forall D E z, binds z committed D ->
    binds z committed (D & commit_env E).
Proof.
  intros. destruct (classicT (z \in dom E)).
  - apply binds_concat_right. apply binds_commit_env_in; auto.
  - apply binds_commit_ext_out; auto.
Qed.

Lemma fsh_commit_lower : forall G D Sigma Es E, free_sub_heaps G D Sigma Es ->
    all_notin (dom E) (list_dom_union Es) ->
    (forall z, z \in dom E -> exists T hds, binds z (item_obj T hds) Sigma /\
        heap_defs_effs z hds = nil /\
        forall w, w \in heap_defs_points_to hds -> well_pointed D E w) ->
    (forall z, z \in dom E -> z \in dom D) ->
    free_sub_heaps G (D & commit_env E) Sigma Es.
Proof.
  intros. induction H; simpl in *.
  - constructor. destruct H as (Hd1 & Hd2 & Hc). splits.
    + rewrite Hd1. rewrite dom_concat, dom_commit_env. apply fset_ext. intros y.
      rewrite in_union. split; auto. intros [Hy|Hy]; auto.
    + rewrite dom_concat, dom_commit_env, <- Hd2. apply fset_ext. intros y.
      rewrite in_union. split; auto. intros [Hy|Hy]; auto.
    + intros z itm Hz Hb. apply binds_commit_ext in Hz. destruct Hz as [[Hin _]|[Hn Hz]].
      * forwards (T & hds & Hb' & He & Hp): H1 Hin.
        forwards Heq: binds_functional Hb Hb'. subst. constructor.
        clear Hb Hb'. induction hds; constructor.
        -- apply IHhds; simpl in *.
           ++ destruct a; simpl in *; auto. destruct o; simpl in *; auto. discriminate.
           ++ intros w Hw. apply Hp. destruct a; simpl; auto. destruct o; simpl; auto.
              rewrite in_union. auto.
        -- destruct a; [constructor|]. destruct o; simpl in He; [|discriminate].
           constructor. forwards Hw: Hp v. { simpl. rewrite in_union, in_singleton. auto. }
           destruct Hw as [Hw|[Hw _]].
           ++ apply binds_commit_ext_committed; auto.
           ++ apply binds_concat_right. apply binds_commit_env_in; auto.
      * eapply committed_item_weaken; eauto.
        -- apply ctx_incl_refl.
        -- intros. apply binds_commit_ext_committed; auto.
  - unfold all_notin in H0. constructor.
    + auto.
    + unfold free_sub_heap in *. intros z effs Hz. forwards (Hfx & itm & Hb & Hi): H3 Hz.
      split; auto. exists itm. split; auto. inversion Hi; subst. constructor.
      match goal with Hfd : free_heap_defs _ _ _ _ |- _ => destruct Hfd as (Hb1 & Hb2 & Hp) end.
      assert (Hzn : z \notin dom E).
      { intro Hc. forwards Hx: H0 Hc. rewrite notin_union in Hx. destruct Hx as [Hx _].
        apply Hx. eapply binds_in_dom; eauto. }
      splits.
      * apply binds_commit_ext_out; auto.
      * auto.
      * intros w Hw. destruct (Hp w Hw) as [Hc|[Hd Hf]].
        -- left. apply binds_commit_ext_committed; auto.
        -- right. split; auto. apply binds_commit_ext_out; auto.
           intro Hc. forwards Hx: H0 Hc. rewrite notin_union in Hx. destruct Hx as [Hx _]. auto.
    + apply IHfree_sub_heaps; auto. unfold all_notin. intros y Hy. forwards Hx: H0 Hy.
      rewrite notin_union in Hx. destruct Hx. auto.
Qed.


Section Pres.

Context (G : ctx) (D : init_ctx) (Sigma : heap) (E : eff_ctx) (Es : list eff_ctx)
          (Fs : stack) (t : trm) (T : typ) (i : init_typ) (U : typ)
          (effs' effs : effects) (effss : list effects).

Context (Hi : inert G) (Hd : inert_inits D) (Hhc : heap_correspond G Sigma)
           (Hfsh : free_sub_heaps G D Sigma (E :: Es))
           (Hst : ty_stack G D (E :: Es) Fs T i (effs :: effss)%list U)
           (Ht : G ⊢ t ∶ T) (He : ⊢e t ∶ effs') (Hit : G ⸴ D ⸴ dom E ⊢i t ∶ i)
           (Hc : eff_ctx_corr (E :: Es) ((effs' ++ effs) :: effss)%list).

Definition goal (c' : config) :=
  exists G' D' Es' effss', ty_config (G & G') D' Es' effss' c' U.

Lemma goal_empty : forall c' D' Es' effss', ty_config G D' Es' effss' c' U -> goal c'.
Proof.
  intros. exists (empty : ctx) D' Es' effss'. rewrite concat_empty_r. auto.
Qed.

Lemma pres_let_sta : forall T0 s u, t = trm_let T0 s u -> goal (s, (frame_let u :: Fs)%list, Sigma).
Proof.
  intros. subst t.
  forwards (L1 & Hs & Hu): inv_let Ht.
  forwards (L2 & i0 & His & Hiu): init_let_inv Hit.
  forwards (L3 & e1 & e2 & Heq & Hes & Heu): eff_let_inv He. subst effs'.
  apply goal_empty with (D' := D) (Es' := (E :: Es)%list) (effss' := ((e1 ++ (e2 ++ effs)) :: effss)%list).
  apply ty_config_c with (T := T0) (i := i0); auto.
  - apply ty_stack_let with (L := L1 \u L2 \u L3) (T := T) (i' := i); auto.
  - rewrite List.app_assoc. auto.
Qed.

Lemma pres_let_var : forall x u Fs', t = trm_var (avar_f x) -> Fs = (frame_let u :: Fs')%list ->
    goal (open x u, Fs', Sigma).
Proof.
  intros. subst t Fs. inversion Hst; subst.
  forwards Hn: eff_var_inv He. subst effs'.
  apply goal_empty with (D' := D) (Es' := (E :: Es)%list) (effss' := ((effs'0 ++ effs0) :: effss)%list).
  apply ty_config_c with (T := T0) (i := i'); auto.
  - eapply subst_trm; eauto.
  - eapply eff_subst; eauto.
  - eapply init_subst; eauto. apply init_var_inv in Hit. auto.
Qed.


Lemma pres_return : forall x y Fs', t = trm_var (avar_f y) -> Fs = (frame_ret x :: Fs')%list ->
    goal (trm_var (avar_f x), Fs', Sigma).
Proof.
  intros. subst t Fs. forwards Hn: eff_var_inv He. subst effs'. simpl in Hc.
  inversion Hst; subst.
  (* free *)
  - apply goal_empty with (D' := D) (Es' := (E :: Es)%list) (effss' := ((nil ++ effs) :: effss)%list).
    apply ty_config_c with (T := T0) (i := free); auto. constructor.
  (* committed *)
  - match goal with Hs : ty_stack _ _ Es _ _ committed _ _, Hix : _ ⸴ _ ⸴ _ ⊢i trm_var (avar_f x) ∶ free |- _ => rename Hs into Hs2; rename Hix into Hix2 end.
    forwards (E2 & Es2 & e2 & es2 & HEs & Hes): ty_stack_nonempty Hs2. subst.
    inversion Hc; subst. 
    forwards (Ha & Hf & Hfs): fsh_inv Hfsh.
    forwards (Hx & Hxin): init_var_free (init_var_inv Hix2).
    assert (HD : forall z k, z \notin dom E -> binds z k D -> binds z k (D & commit_env E))
      by (intros; apply binds_commit_ext_out; auto).
    apply goal_empty with (D' := D & commit_env E) (Es' := (E2 :: Es2)%list)
                          (effss' := ((nil ++ e2) :: es2)%list).
    apply ty_config_c with (T := T0) (i := committed); auto.
    + unfold inert_inits. intros z k Hb. apply binds_commit_ext in Hb.
      destruct Hb as [[_ Hk]|[_ Hb]]; auto. eapply Hd; eauto.
    + apply fsh_commit_lower; auto.
      * intros z Hz. forwards (e & He'): in_dom_binds Hz.
        forwards (Hfx & itm & Hb & Hfi): Hf He'. inversion Hfi; subst.
        match goal with Hfd : free_heap_defs _ _ _ _ |- _ => destruct Hfd as (Hb1 & Hb2 & Hp) end.
        exists T1 hds. splits; auto.
        forwards Heq: binds_functional He' Hb2. subst e.
        match goal with Hco0 : eff_ctx_corr_one E nil |- _ => rename Hco0 into Hco end.
        destruct (heap_defs_effs z hds) as [|ef efs] eqn:Heqe; auto.
        forwards Hin: Hco He' ef. { rewrite in_from_list. simpl. auto. }
        rewrite in_from_list in Hin. simpl in Hin. false.
      * intros z Hz. forwards Hfr: free_sub_heap_dom_free Hf Hz. eapply binds_in_dom; eauto.
    + eapply ty_stack_weaken; eauto.
      * apply ctx_incl_refl.
      * intros. apply binds_commit_ext_committed; auto.
      * intros z k Hz Hb. apply HD; auto. intro Hc'. apply (Ha z Hc'). auto.
      * apply dom_le_refl.
    + constructor.
    + apply init_commit. apply commit_var. apply binds_concat_right. apply binds_commit_env_in; auto.
Qed.

Lemma pres_sel : forall x a y T1 hds, t = trm_sel (avar_f x) a ->
    binds x (item_obj T1 hds) Sigma -> labels_has hds (heap_def_trm a (Some y)) ->
    goal (trm_var (avar_f y), Fs, Sigma).
Proof.
  intros. subst t.
  forwards (x0 & S & U' & Ex & Hx & Hsub): inv_sel Ht. inversion Ex; subst x0.
  forwards (V & R & Hb & Hr & Hcomp & HSV & HVU): canon_fld Hi Hx.
  forwards (hds' & Hbs & Hty): hc_bnd Hhc Hb.
  forwards Heq: binds_functional H0 Hbs. inversion Heq; subst.
  forwards (D0 & Hc0 & Ht0): hds_has_inv Hty H1.
  forwards (W & EW & Hy): hd_trm_inv Ht0. subst D0.
  destruct Hr as [ls Hr].
  forwards HVW: comp_unique (record_typ_open 0 x Hr) Hcomp Hc0; auto. inversion HVW; subst W.
  forwards (Hic & Hxc): init_sel_inv Hit. subst i.
  forwards Hn: eff_sel_inv He. subst effs'.
  forwards (_ & _ & Hwc): fsh_wch Hfsh.
  forwards Hci: Hwc Hxc Hbs. inversion Hci; subst.
  match goal with Hcds : committed_heap_defs _ _ |- _ => forwards Hcd: committed_defs_in Hcds (labels_has_in H1) end. inversion Hcd; subst.
  apply goal_empty with (D' := D) (Es' := (E :: Es)%list) (effss' := ((nil ++ effs) :: effss)%list).
  apply ty_config_c with (T := T) (i := committed); auto.
  - eapply ty_sub; [apply Hy; auto|]. eapply subtyp_trans; eauto.
  - constructor.
  - apply init_commit. apply commit_var. auto.
Qed.

Lemma pres_app : forall f a T0 t0, t = trm_app (avar_f f) (avar_f a) ->
    binds f (item_lit (lit_fun T0 t0)) Sigma ->
    goal (open a t0, Fs, Sigma).
Proof.
  intros. subst t.
  forwards (x & z & S & U' & Ex & Ez & Hf & Ha & Hsub): inv_app Ht.
  inversion Ex; subst x. inversion Ez; subst z.
  forwards (L & S' & U'' & Hb & HSS & HUU): canon_all Hi Hf.
  forwards (t1 & L2 & Hbl & Hbody): hc_all Hhc Hb.
  forwards Heq: binds_functional H0 Hbl. inversion Heq; subst.
  forwards (Hic & Hfc & Hac): init_app_inv Hit. subst i.
  forwards Hn: eff_app_inv He. subst effs'.
  forwards (_ & _ & Hwc): fsh_wch Hfsh.
  forwards Hci: Hwc Hfc H0. inversion Hci; subst.
  match goal with Hl : _ ⸴ _ ⊢c lit_fun _ _ |- _ => inversion Hl; subst end.
  assert (Ha' : G ⊢ trm_var (avar_f a) ∶ S') by (eapply ty_sub; eauto).
  apply goal_empty with (D' := D) (Es' := (E :: Es)%list) (effss' := ((nil ++ effs) :: effss)%list).
  apply ty_config_c with (T := T) (i := committed); auto.
  - eapply ty_sub; [eapply subst_trm_open; eauto|].
    eapply subtyp_trans; [|eauto]. eapply subst_subtyp_open; eauto.
  - constructor.
  - apply init_commit. eapply commit_subst; eauto.
Qed.


Lemma in_from_list_app : forall {A} (l1 l2 : list A) x,
    x \in from_list (l1 ++ l2) <-> x \in from_list l1 \/ x \in from_list l2.
Proof. intros. rewrite !in_from_list. apply List.in_app_iff. Qed.

Lemma pres_asn : forall x a y Sigma', t = trm_asn (avar_f x) a (avar_f y) ->
    heap_update Sigma x a y Sigma' -> goal (trm_var (avar_f y), Fs, Sigma').
Proof.
  intros x a y Sigma' Et Hup. subst t.
  forwards (x0 & y0 & S & U' & Ex & Ey & Hx & Hy & Hsub): inv_asn Ht.
  inversion Ex; subst x0. inversion Ey; subst y0.
  forwards (V & R & Hb & Hr & Hcomp & HSV & HVU): canon_fld Hi Hx.
  destruct Hup as (T1 & hds & hds' & S1 & S2 & HS & Hx2 & Hu & HS').
  assert (Hbx : binds x (item_obj T1 hds) Sigma) by (rewrite HS; apply binds_middle_eq; auto).
  forwards (hds0 & Hbs & Hty): hc_bnd Hhc Hb.
  forwards Heq: binds_functional Hbx Hbs.
  assert (T1 = R /\ hds = hds0) as [? ?] by (inversion Heq; auto). subst T1 hds0. clear Heq.
  destruct Hr as [ls Hr].
  assert (Hty' : G ⊢ hds' ∶ open x R).
  { eapply defs_update_typ; eauto. intros V' Hc'.
    forwards HVV: comp_unique (record_typ_open 0 x Hr) Hcomp Hc'; auto. inversion HVV; subst.
    eapply ty_sub; eauto. }
  assert (Hdom : dom Sigma' = dom Sigma) by (rewrite HS, HS'; apply dom_middle_change).
  assert (Hbz : forall z v, z <> x -> (binds z v Sigma' <-> binds z v Sigma))
    by (intros; rewrite HS, HS'; split; apply binds_middle_change; auto).
  assert (Hbx' : binds x (item_obj R hds') Sigma') by (rewrite HS'; apply binds_middle_eq; auto).
  assert (Hhc' : heap_correspond G Sigma').
  { destruct Hhc as [Hd1 Hd2]. split.
    - rewrite Hdom; auto.
    - intros z Hz. destruct (classicT (z = x)).
      + subst z. eapply ty_item_obj_s; eauto.
      + forwards Hiz: Hd2 Hz. inversion Hiz; subst.
        * eapply ty_item_lit_s; eauto. apply Hbz; auto.
        * eapply ty_item_obj_s; eauto. apply Hbz; auto. }
  forwards Hia: init_asn_inv Hit.
  forwards Hea: eff_asn_inv He.
  forwards (Ha & Hf & Hfs): fsh_inv Hfsh.
  assert (Hxc : binds x committed D \/ x \in dom E).
  { destruct Hia as [(_ & (ix & Hix) & _)|(_ & Hix & _)].
    - forwards Hc': init_var_cases Hix. destruct Hc' as [?|[? _]]; auto.
    - forwards (? & ?): init_var_free Hix. auto. }
  assert (Hyc : binds x committed D -> binds y committed D).
  { intros Hxc'. destruct Hia as [(_ & _ & ?)|(_ & Hix & _)]; auto.
    forwards (Hxf & _): init_var_free Hix. forwards Hcf: binds_functional Hxc' Hxf. discriminate. }
  assert (Hyw : well_pointed D E y).
  { destruct Hia as [(_ & _ & ?)|(_ & _ & Hiy)]; auto.
    forwards (? & ?): init_var_free Hiy. auto. }
  assert (Hyi : G ⸴ D ⸴ dom E ⊢i trm_var (avar_f y) ∶ i).
  { destruct Hia as [(? & _ & ?)|(? & _ & Hiy)]; subst i.
    - apply init_commit. apply commit_var. auto.
    - apply init_var_binds. auto. }
  assert (Hxl : x \notin list_dom_union Es).
  { intro Hc'. forwards Hxf: list_dom_union_free Hfs Hc'. destruct Hxc as [Hxc|Hxc].
    - forwards Hcf: binds_functional Hxc Hxf. discriminate.
    - apply (Ha x Hxc). auto. }
  assert (Hwc : forall itm, binds x itm Sigma' -> binds x committed D -> committed_heap_item G D itm).
  { intros itm Hbi Hxc'. forwards Heq: binds_functional Hbi Hbx'. subst itm.
    forwards (_ & _ & Hwc): fsh_wch Hfsh. forwards Hci: Hwc Hxc' Hbx. inversion Hci; subst.
    constructor. eapply committed_update; eauto. }
  forwards Hfs': fsh_change_at Hfs Hxl Hdom Hbz Hwc.
  assert (Hneq : forall z e eff, binds z e E -> eff \in from_list e -> z <> x -> eff <> (x, a)).
  { intros z e eff Hze Hin Hzx Heff. subst eff. forwards (Hfx & _): Hf Hze. forwards: Hfx Hin. auto. }
  assert (Hdrop : forall eff, eff \in from_list (effs' ++ effs) -> eff <> (x, a) -> eff \in from_list effs).
  { intros eff Hin Hne. rewrite in_from_list_app in Hin. destruct Hin as [Hin|Hin]; auto.
    destruct Hea; subst effs'; rewrite in_from_list in Hin; simpl in Hin; [false|].
    destruct Hin as [Hin|Hin]; [subst; false|false]. }
  inversion Hc; subst.
  match goal with Hco : eff_ctx_corr_one E _ |- _ => rename Hco into HcoE end.
  destruct (classicT (x \in dom E)) as [HxE|HxE].
  (* x is a free object of the current level *)
  - set (E' := E & x ~ heap_defs_effs x hds').
    assert (HdomE : forall z, z \in dom E -> z \in dom E')
      by (intros; unfold E'; rewrite dom_push, in_union; auto).
    forwards (ex & Hex): in_dom_binds HxE.
    forwards (Hfx & itmx & Hbix & Hfix): Hf Hex.
    forwards Heq: binds_functional Hbix Hbx. subst itmx. inversion Hfix; subst.
    match goal with Hfd : free_heap_defs _ _ _ _ |- _ => destruct Hfd as (Hbf & HbE & Hpt) end.
    forwards Heq: binds_functional Hex HbE. subst ex.
    apply goal_empty with (D' := D) (Es' := (E' :: Es)%list) (effss' := ((nil ++ effs) :: effss)%list).
    apply ty_config_c with (T := T) (i := i); auto.
    + constructor; auto.
      * unfold all_notin in *. intros z Hz. unfold E' in Hz.
        rewrite dom_push, in_union, in_singleton in Hz. destruct Hz; subst; auto.
      * unfold E'. apply free_sub_heap_add with (T := R); auto.
        -- intros z effs0 Hzx Hz. forwards (Hfz & itm & Hbi & Hfi): Hf Hz. split; auto.
           exists itm. split; auto. apply Hbz; auto.
        -- intros w Hw. forwards Hw': points_to_update Hu Hw.
           assert (Hwp : well_pointed D E w) by (destruct Hw' as [Hw'|Hw']; subst; auto).
           destruct Hwp as [?|[? ?]]; auto.
    + eapply ty_stack_weaken; eauto.
      * apply ctx_incl_refl.
      * constructor; auto. apply dom_le_refl.
    + apply ty_sub with (T := S); auto. apply subtyp_trans with (T := V); auto. apply subtyp_trans with (T := U'); auto.
    + constructor.
    + eapply init_weaken; eauto. apply ctx_incl_refl.
    + constructor; auto. unfold eff_ctx_corr_one. intros z e He' eff Hin.
      unfold E' in He'. apply binds_push_inv in He'. destruct He' as [[? ?]|[Hzx He']]; subst.
      * apply Hdrop.
        -- apply (HcoE x (heap_defs_effs x hds) Hex). rewrite in_from_list in *.
           eapply effs_update_sub; eauto.
        -- intro; subst eff. rewrite in_from_list in Hin. eapply effs_update_not_a; eauto.
      * apply Hdrop; eauto.
  (* x is committed *)
  - apply goal_empty with (D' := D) (Es' := (E :: Es)%list) (effss' := ((nil ++ effs) :: effss)%list).
    apply ty_config_c with (T := T) (i := i); auto.
    + constructor; auto. unfold free_sub_heap in *. intros z effs0 Hz.
      forwards (Hfz & itm & Hbi & Hfi): Hf Hz. split; auto. exists itm. split; auto.
      apply Hbz; auto. intro; subst. apply HxE. eapply binds_in_dom; eauto.
    + apply ty_sub with (T := S); auto. apply subtyp_trans with (T := V); auto. apply subtyp_trans with (T := U'); auto.
    + constructor.
    + constructor; auto. unfold eff_ctx_corr_one. intros z e He' eff Hin.
      apply Hdrop; eauto. eapply Hneq; eauto. intro; subst. apply HxE. eapply binds_in_dom; eauto.
Qed.


Lemma dom_facts : dom G = dom D /\ dom D = dom Sigma.
Proof. forwards (H1 & H2 & _): fsh_wch Hfsh. auto. Qed.

Lemma stack_extend : forall x T0 k, x # G -> x # D ->
    ty_stack (G & x ~ T0) (D & x ~ k) (E :: Es) Fs T i (effs :: effss) U.
Proof.
  intros. eapply ty_stack_weaken; eauto.
  - apply ctx_incl_push_fresh; auto.
  - intros. apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
  - intros. apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
  - apply dom_le_refl.
Qed.

Lemma inert_inits_push : forall x k, k = free \/ k = committed -> inert_inits (D & x ~ k).
Proof.
  unfold inert_inits. intros. apply binds_push_inv in H0. destruct H0 as [[? ?]|[? ?]]; subst; auto.
  eapply Hd; eauto.
Qed.

Lemma pres_let_lit : forall T0 l u x, t = trm_lit T0 l u -> x # Sigma ->
    goal (open x u, Fs, Sigma & x ~ item_lit l).
Proof.
  intros T0 l u x Et Hx. subst t.
  forwards (L1 & Hl & Hu): inv_llit Ht.
  forwards (L2 & Hcl & Hiu): init_llit_inv Hit.
  forwards (L3 & Heu): eff_llit_inv He.
  destruct dom_facts as [HGD HDS].
  assert (HxD : x # D) by (rewrite HDS; auto).
  assert (HxG : x # G) by (rewrite HGD; auto).
  exists (x ~ T0) (D & x ~ committed) (E :: Es)%list ((effs' ++ effs) :: effss)%list.
  apply ty_config_c with (T := T) (i := i); auto.
  - constructor; auto. eapply lit_inert; eauto.
  - apply inert_inits_push; auto.
  - apply hc_extend; auto. apply ty_item_lit_s with (T := T0) (l := l).
    + apply binds_push_eq.
    + apply binds_push_eq.
    + eapply weaken_lit; eauto. apply ctx_incl_push_fresh; auto.
  - apply fsh_extend; auto. intros _. constructor. eapply commit_lit_weaken; eauto.
    + apply ctx_incl_push_fresh; auto.
    + intros. apply binds_push_neq; auto. intro; subst. eapply binds_fresh_inv; eauto.
  - apply stack_extend; auto.
  - eapply rename_trm; eauto.
  - eapply eff_subst; eauto.
  - eapply init_rename_comm; eauto.
Qed.


Lemma pres_new : forall Ts is' T1 ds t0 x c ys avs, t = trm_new (avar_f c) avs -> x # Sigma ->
    binds c (item_lit (lit_con Ts is' T1 ds t0)) Sigma -> length ys = length_s Ts ->
    vars_of_avars ys avs ->
    goal (open_vars (x :: ys) t0, (frame_ret x :: Fs)%list,
          Sigma & x ~ item_obj (open_rec_vars 1 ys T1) (open_vars (x :: ys) (heap_defs_of_defs ds))).
Proof.
  intros Ts is' T1 ds t0 x c ys avs Et Hx Hbcl Hlen Hvys. subst t.
  forwards (c0 & Ts2 & is2 & U2 & xs & Ec & Hc2 & Havs & Hvx & Hsub): inv_new Ht.
  inversion Ec; subst c0.
  forwards Hbc: canon_con Hi Hc2.
  forwards (ds2 & t2 & Hbl & Hlt): hc_con Hhc Hbc.
  forwards Heq: binds_functional Hbcl Hbl.
  assert (Ts = Ts2 /\ is' = is2 /\ T1 = U2 /\ ds = ds2 /\ t0 = t2) as (? & ? & ? & ? & ?)
    by (inversion Heq; auto). subst Ts2 is2 U2 ds2 t2. clear Heq.
  forwards Exs: vars_of_avars_func Hvx Hvys. subst xs.
  forwards Hit1: inert_binds Hi Hbc. inversion Hit1; subst.
  match goal with Hrt : record_type T1 |- _ => rename Hrt into HrT1 end.
  set (B := typ_bnd (open_rec_vars 1 ys T1)).
  destruct dom_facts as [HGD HDS].
  assert (HxD : x # D) by (rewrite HDS; auto).
  assert (HxG : x # G) by (rewrite HGD; auto).
  inversion Hlt; subst.
  match goal with
  | Hd1 : forall x ys, _ -> _ -> _ ⊢ open_vars _ ds ∶ _,
    Hb1 : forall x ys, _ -> _ -> _ ⊢ open_vars _ t0 ∶ open_vars _ ?T' |- _ =>
    rename Hd1 into Hds; rename Hb1 into Hbody; rename T' into T''
  end.
  forwards (Hcd & Hcases): init_new_inv Hit.
  forwards (_ & _ & Hwc): fsh_wch Hfsh.
  forwards Hci: Hwc Hcd Hbcl. inversion Hci; subst.
  match goal with Hl : _ ⸴ _ ⊢c lit_con _ _ _ _ _ |- _ => inversion Hl; subst end.
  match goal with
  | He1 : forall x ys, _ -> fresh ?L1 _ _ -> has_effs _ _,
    Hi1 : forall x ys, _ -> fresh ?L1 _ _ -> _ ⸴ _ ⸴ _ ⊢i _ ∶ ?ib |- _ =>
    rename He1 into Heffs; rename Hi1 into Hinit; rename L1 into Lc; rename ib into ib
  end.

  forwards Hn: eff_new_inv He. subst effs'.
  set (LL := L \u Lc \u dom G \u fv_ctx G \u dom D \u fv_typ T1 \u fv_typs Ts \u fv_trm t0 \u
             fv_defs ds \u fv_typ T'' \u \{x} \u from_list ys).
  destruct (pick_freshes LL (length_s Ts)) as (x' & ys' & Hlen' & Hfr). rewrite <- Hlen' in Hfr.
  forwards (Hx'LL & Hx'ys' & Hys'LL): fresh_cons_inv Hfr.
  assert (Hfr2 : fresh (LL \u \{x'}) (length ys') ys') by (destruct Hfr; auto).
  assert (HfL : fresh L (S (length ys')) (x' :: ys')).
  { apply fresh_sub with (L2 := LL); auto. intros. unfold LL. rewrite !in_union. auto 20. }
  assert (HfLc : fresh Lc (S (length ys')) (x' :: ys')).
  { apply fresh_sub with (L2 := LL); auto. intros. unfold LL. rewrite !in_union. auto 20. }
  set (f := ren_list (x' :: ys') (x :: ys)).
  assert (Hout : forall z, z \in LL -> f z = z).
  { intros. apply ren_list_out. rewrite from_list_cons, notin_union, notin_singleton. split.
    - intro; subst; auto.
    - intro Hc'. apply (Hys'LL z Hc'); auto. }
  assert (Hfx : fixes_out f (from_list (x' :: ys'))) by apply ren_list_fixes.
  assert (Hmap : List.map f (x' :: ys') = (x :: ys)%list).
  { apply ren_list_map with (L := LL) (n := S (length ys')); auto. simpl. congruence. }
  assert (Hfix : forall X, (forall z, z \in fv_typ X -> z \in LL) -> rn_typ f X = X).
  { intros. apply rn_typ_fix. unfold fixes. auto. }
  assert (HfT1 : rn_typ f T1 = T1) by (apply Hfix; intros; unfold LL; rewrite !in_union; auto 20).
  assert (HfT'' : rn_typ f T'' = T'') by (apply Hfix; intros; unfold LL; rewrite !in_union; auto 20).
  assert (Hft0 : rn_trm f t0 = t0)
    by (apply rn_trm_fix; unfold fixes; intros; apply Hout; unfold LL; rewrite !in_union; auto 20).
  assert (Hfds : rn_defs f ds = ds)
    by (apply rn_defs_fix; unfold fixes; intros; apply Hout; unfold LL; rewrite !in_union; auto 20).
  assert (Hfz : forall z, z <> x' -> f z = ren_list ys' ys z) by (intros; unfold f; simpl; case_if; auto).
  assert (Hfx' : f x' = x) by (unfold f; simpl; case_if; auto).
  assert (HlenTs : length ys' = length (to_list Ts)) by auto.
  assert (HM : ty_morph f (G & ys' ~** to_list Ts & x' ~ open_vars (x' :: ys') T1) (G & x ~ B)).
  { unfold ty_morph. intros w S Hw. apply binds_push_inv in Hw. destruct Hw as [[Ew ES]|[Hwx Hw]]; [subst w S|].
    - rewrite Hfx'. rewrite (rn_open_vars_typ f (x' :: ys') 0 T1), Hmap, HfT1.
      rewrite open_vars_cons_typ. apply ty_rec_elim. apply ty_var. apply binds_push_eq.
    - apply binds_concat_inv in Hw. destruct Hw as [Hw|[Hwn Hw]].
      + rewrite Hfz by auto.
        assert (HS : rn_typ f S = S).
        { apply Hfix. intros z Hz. forwards Hin: (@singles_in_values typ) HlenTs Hw.
          unfold LL. rewrite !in_union. repeat (first [solve [left; eapply in_to_list_fv; eauto] | right]). }
        rewrite HS.
        apply (@singles_ren typ (fun y T => G & x ~ B ⊢ trm_var (avar_f y) ∶ T) ys' (to_list Ts) ys
                 (LL \u \{x'}) (length ys')); auto.
        apply ty_avars_forall2 with (avs := avs); auto. eapply weaken_avars; eauto. apply ctx_incl_push_fresh; auto.
      + assert (Hwf : f w = w).
        { apply Hout. unfold LL. rewrite !in_union. eauto 20 using binds_in_dom. }
        assert (HS : rn_typ f S = S).
        { apply Hfix. intros z Hz. destruct (classicT (z \in fv_ctx G)).
          - unfold LL. rewrite !in_union. auto 20.
          - forwards Hn': fv_ctx_binds Hw n. false. }
        rewrite Hwf, HS. apply ty_var. apply binds_push_neq; auto.
        intro Ewx. rewrite Ewx in Hw. apply HxG. eapply binds_in_dom; eauto. }

  forwards Hbt: morph_trm (Hbody x' ys' Hlen' HfL) Hfx HM.
  rewrite (rn_open_vars_trm f (x' :: ys') 0 t0), (rn_open_vars_typ f (x' :: ys') 0 T''),
    Hmap, Hft0, HfT'' in Hbt.
  set (hds0 := open_vars (x :: ys) (heap_defs_of_defs ds)).
  assert (Hhds : G & x ~ B ⊢ hds0 ∶ open x (open_rec_vars 1 ys T1)).
  { unfold hds0. rewrite open_vars_hdefs, <- open_vars_cons_typ.
    pose proof (ty_defs_rn (Hds x' ys' Hlen' HfL) f (G & x ~ B)) as Hd2.
    rewrite (rn_open_vars_defs f (x' :: ys') 0 ds), (rn_open_vars_typ f (x' :: ys') 0 T1),
      Hmap, Hfds, HfT1 in Hd2.
    eapply ty_defs_to_heap; eauto. }
  forwards (E0 & HE0 & HeqE0): Heffs x' ys' Hlen' HfLc.
  assert (HE1 : ⊢e open_vars (x :: ys) t0 ∶ List.map (rn_eff f) E0).
  { assert (Eq : open_vars (x :: ys) t0 = rn_trm f (open_vars (x' :: ys') t0))
      by (rewrite (rn_open_vars_trm f (x' :: ys') 0 t0), Hmap, Hft0; auto).
    rewrite Eq. apply (eff_morph HE0 Hfx). }
  assert (HE1eq : from_list (def_eff x ds) = from_list (List.map (rn_eff f) E0)).
  { rewrite <- Hfx' at 1. rewrite <- def_eff_map. apply from_list_map_eq. auto. }
  assert (Hhe : heap_defs_effs x hds0 = def_eff x ds)
    by (unfold hds0; rewrite open_vars_hdefs, hdefs_effs, def_eff_open_vars; auto).
  assert (Hhc' : heap_correspond (G & x ~ B) (Sigma & x ~ item_obj (open_rec_vars 1 ys T1) hds0)).
  { apply hc_extend; auto. apply ty_item_obj_s with (U := open_rec_vars 1 ys T1) (hds := hds0); auto;
    apply binds_push_eq. }
  assert (Hi' : inert (G & x ~ B)).
  { constructor; auto. constructor. apply record_type_open_vars; auto. }
  assert (Hxl : x \notin list_dom_union Es).
  { intro Hc'. forwards (_ & _ & Hfs): fsh_inv Hfsh. forwards Hxf: list_dom_union_free Hfs Hc'.
    apply HxD. eapply binds_in_dom; eauto. }
  assert (Hpt : heap_defs_points_to hds0 = \{})
    by (unfold hds0; rewrite open_vars_hdefs; apply hdefs_points_to).
  assert (Hlenis : length ys' = length is') by (rewrite H5; auto).
  assert (Hxsub : G & x ~ B ⊢ trm_var (avar_f x) ∶ T).
  { eapply ty_sub. apply ty_var. apply binds_push_eq. eapply weaken_subtyp; eauto.
    apply ctx_incl_push_fresh; auto. }
  assert (HCm : forall P : var -> init_typ -> Prop,
             (forall y k, P y k -> k = committed -> binds y committed (D & x ~ free)) ->
             List.Forall2 P ys is' ->
             c_morph f (D & ys' ~** is' & x' ~ free) (D & x ~ free)).
  { intros P HP HF. unfold c_morph. intros z Hz.
    apply binds_push_inv in Hz. destruct Hz as [[? Hfc]|[Hzx Hz]]; [discriminate|].
    apply binds_concat_inv in Hz. destruct Hz as [Hz|[Hzn Hz]].
    - rewrite Hfz by auto. eapply HP; eauto.
      apply (@singles_ren init_typ P ys' is' ys (LL \u \{x'}) (length ys')); auto.
    - assert (Hzf : f z = z) by (apply Hout; unfold LL; rewrite !in_union; eauto 20 using binds_in_dom).
      rewrite Hzf. apply binds_push_neq; auto. intro Ezx. rewrite Ezx in Hz. apply HxD.
      eapply binds_in_dom; eauto. }
  assert (HVm : forall vs', x \in vs' ->
             List.Forall2 (fun y k => init_var (D & x ~ free) vs' y k) ys is' ->
             v_morph f (D & ys' ~** is' & x' ~ free) (from_list ys' \u \{x'}) (D & x ~ free) vs').
  { intros vs' Hxv HF. unfold v_morph. intros z k Hz Hb.
    apply binds_push_inv in Hb. destruct Hb as [[Ez Ek]|[Hzx Hb]].
    - subst z k. rewrite Hfx'. apply init_var_of_binds; auto.
    - rewrite in_union, in_singleton in Hz. destruct Hz as [Hz|Hz]; [|false].
      apply binds_concat_inv in Hb. destruct Hb as [Hb|[Hbn Hb]].
      + rewrite Hfz by auto.
        apply (@singles_ren init_typ (fun y k => init_var (D & x ~ free) vs' y k) ys' is' ys
                 (LL \u \{x'}) (length ys')); auto.
      + false. apply Hbn. rewrite dom_singles_rev; auto. }

  assert (HxDE : forall E0, free_sub_heap E0 Sigma D -> x \notin dom E0).
  { intros E1 HE1' Hc'. forwards Hxf: free_sub_heap_dom_free HE1' Hc'. apply HxD.
    eapply binds_in_dom; eauto. }
  forwards (_ & HfE & Hfs): fsh_inv Hfsh.
  destruct Hcases as [(Hif & Ts3 & is3 & T3 & Hc3 & Hinits)|(Hic & Ts3 & is3 & T3 & Hc3 & Hacu & Hcavs)];
    subst i; forwards Hbc3: canon_con Hi Hc3; forwards Heq3: binds_functional Hbc Hbc3;
    assert (is3 = is') by (inversion Heq3; auto); subst is3; clear Heq3.
  (* the new object is free *)
  - set (E' := E & x ~ heap_defs_effs x hds0).
    assert (HdE' : forall z, z \in dom E -> z \in dom E')
      by (intros; unfold E'; rewrite dom_push, in_union; auto).
    assert (HxE' : x \in dom E') by (unfold E'; rewrite dom_push, in_union, in_singleton; auto).
    assert (HC : c_morph f (D & ys' ~** is' & x' ~ free) (D & x ~ free)).
    { apply HCm with (P := fun y k => init_var D (dom E) y k).
      - intros y k Hyk Ek. subst k. forwards Hyc: init_var_committed Hyk.
        apply binds_push_neq; auto. intro Eyx. rewrite Eyx in Hyc. apply HxD. eapply binds_in_dom; eauto.
      - eapply inits_forall2; eauto. }
    assert (HV : v_morph f (D & ys' ~** is' & x' ~ free) (from_list ys' \u \{x'}) (D & x ~ free) (dom E')).
    { apply HVm; auto. eapply List.Forall2_impl; [|eapply inits_forall2; eauto].
      intros y k Hyk. eapply init_var_weaken; eauto. apply ctx_incl_push_fresh; auto. }
    assert (Hib : G & x ~ B ⸴ D & x ~ free ⸴ dom E' ⊢i open_vars (x :: ys) t0 ∶ i0).
    { assert (Eq : open_vars (x :: ys) t0 = rn_trm f (open_vars (x' :: ys') t0))
        by (rewrite (rn_open_vars_trm f (x' :: ys') 0 t0), Hmap, Hft0; auto).
      rewrite Eq. apply (init_morph (Hinit x' ys' Hlen' HfLc) Hfx HM HC HV). }
    inversion Hc as [|? ? ? ? Hctail HcoE].
    exists (x ~ B) (D & x ~ free) (E' :: Es)%list ((List.map (rn_eff f) E0 ++ effs) :: effss)%list.
    apply ty_config_c with (T := open_vars (x :: ys) T'') (i := i0); auto.
    + apply inert_inits_push; auto.
    + unfold E'. apply fsh_add_top with (T := open_rec_vars 1 ys T1); try apply binds_push_eq; auto.
      apply fsh_extend; auto. intros; discriminate.
    + apply ty_stack_ret_free with (T := T); auto.
      * eapply ty_stack_weaken; eauto.
        -- apply ctx_incl_push_fresh; auto.
        -- intros z Hz. apply binds_push_neq; auto. intro Ez. rewrite Ez in Hz. apply HxD.
           eapply binds_in_dom; eauto.
        -- intros z k _ Hz. apply binds_push_neq; auto. intro Ez. rewrite Ez in Hz. apply HxD.
           eapply binds_in_dom; eauto.
        -- constructor; auto. apply dom_le_refl.
      * apply init_var_binds. apply init_var_of_binds; auto.
    + constructor; auto. unfold eff_ctx_corr_one. intros z e Hze eff Hin.
      unfold E' in Hze. apply binds_push_inv in Hze. destruct Hze as [[Ez Ee]|[Hzx Hze]].
      * subst e. rewrite Hhe, HE1eq in Hin. rewrite in_from_list_app. auto.
      * rewrite in_from_list_app. right. forwards Hin': HcoE Hze Hin. simpl in Hin'. auto.
  (* the new object is committed: a new level *)
  - set (Ex := x ~ heap_defs_effs x hds0).
    assert (HxEx : x \in dom Ex) by (unfold Ex; rewrite dom_single, in_singleton; auto).
    assert (HF : List.Forall2 (fun y k => binds y committed D /\ (k = committed \/ k = unspecified)) ys is').
    { apply forall2_of_foralls.
      - rewrite Hlen. auto.
      - eapply commit_avars_forall; eauto.
      - apply all_comm_unspec_forall; auto. }
    assert (HC : c_morph f (D & ys' ~** is' & x' ~ free) (D & x ~ free)).
    { apply HCm with (P := fun y k => binds y committed D /\ (k = committed \/ k = unspecified)); auto.
      intros y k [Hyc _] _. apply binds_push_neq; auto. intro Eyx. rewrite Eyx in Hyc. apply HxD.
      eapply binds_in_dom; eauto. }
    assert (HV : v_morph f (D & ys' ~** is' & x' ~ free) (from_list ys' \u \{x'}) (D & x ~ free) (dom Ex)).
    { apply HVm; auto. eapply List.Forall2_impl; [|apply HF].
      intros y k [Hyc Hk]. apply init_var_sub with (i' := committed).
      - apply init_var_commit. apply binds_push_neq; auto. intro Eyx. rewrite Eyx in Hyc. apply HxD.
        eapply binds_in_dom; eauto.
      - destruct Hk as [Hk|Hk]; rewrite Hk; constructor. }
    assert (Hib : G & x ~ B ⸴ D & x ~ free ⸴ dom Ex ⊢i open_vars (x :: ys) t0 ∶ i0).
    { assert (Eq : open_vars (x :: ys) t0 = rn_trm f (open_vars (x' :: ys') t0))
        by (rewrite (rn_open_vars_trm f (x' :: ys') 0 t0), Hmap, Hft0; auto).
      rewrite Eq. apply (init_morph (Hinit x' ys' Hlen' HfLc) Hfx HM HC HV). }
    exists (x ~ B) (D & x ~ free) (Ex :: E :: Es)%list
           ((List.map (rn_eff f) E0 ++ nil) :: effs :: effss)%list.
    apply ty_config_c with (T := open_vars (x :: ys) T'') (i := i0); auto.
    + apply inert_inits_push; auto.
    + unfold Ex. apply fsh_push_level with (T := open_rec_vars 1 ys T1); try apply binds_push_eq; auto.
      * apply fsh_extend; auto. intros; discriminate.
      * simpl. rewrite notin_union. split; auto.
    + apply ty_stack_ret_committed with (T := T); auto.
      * eapply ty_stack_weaken; eauto.
        -- apply ctx_incl_push_fresh; auto.
        -- intros z Hz. apply binds_push_neq; auto. intro Ez. rewrite Ez in Hz. apply HxD.
           eapply binds_in_dom; eauto.
        -- intros z k _ Hz. apply binds_push_neq; auto. intro Ez. rewrite Ez in Hz. apply HxD.
           eapply binds_in_dom; eauto.
        -- apply dom_le_refl.
      * apply init_var_binds. apply init_var_of_binds; auto.
    + constructor.
      * simpl in Hc. auto.
      * unfold eff_ctx_corr_one. intros z e Hze eff Hin. unfold Ex in Hze.
        apply binds_single_inv in Hze. destruct Hze as [Ez Ee]. subst e.
        rewrite Hhe, HE1eq in Hin. rewrite in_from_list_app. auto.
Qed.

End Pres.


Theorem preservation : forall Gamma Delta ℰs effss c c' U,
    ty_config Gamma Delta ℰs effss c U ->
    c ↦ c' ->
    exists Gamma' Delta' ℰs' effss', ty_config (Gamma & Gamma') Delta' ℰs' effss' c' U.
Proof.
  introv Hty Hred. inversion Hty; subst. inversion Hred; subst.
  - eapply pres_sel; eauto.
  - eapply pres_asn; eauto.
  - eapply pres_app; eauto.
  - eapply pres_let_lit; eauto.
  - eapply pres_new; eauto.
  - eapply pres_return; eauto.
  - eapply pres_let_var; eauto.
  - eapply pres_let_sta; eauto.
Qed.

Lemma hd_dec_trm : forall G (hd : heap_def) m V, G ⊢ hd ∶d dec_trm m V V ->
    exists o, hd = heap_def_trm m o.
Proof. intros. inversion H; subst; eauto. Qed.

Theorem progress: forall Gamma Delta ℰs Es t s Sigma T,
    ty_config Gamma Delta ℰs Es (t ; s; Sigma) T ->
    answer (t; s; Sigma) \/
    exists s' Sigma' t', (t; s; Sigma) ↦ (t'; s'; Sigma').
Proof.
  introv Hty. inversion Hty as [G D Sg E Es' Fs t' T' i U effs' effs effss Hi Hd Hhc Hfsh Hst Ht He Hit Hc];
    subst. clear Hty.
  destruct t.
  (* var *)
  - destruct a as [n|x].
    + false. eapply ty_var_b_false; eauto.
    + destruct s as [|F s'].
      * left. constructor.
      * right. destruct F as [u|y].
        -- exists s' Sigma (open x u). apply red_let_var.
        -- exists s' Sigma (trm_var (avar_f y)). apply red_return.
  (* sel *)
  - right. forwards (x & S & U' & Ex & Hx & Hsub): inv_sel Ht. subst a.
    forwards (V & R & Hb & Hr & Hcomp & HSV & HVU): canon_fld Hi Hx.
    forwards (hds & Hbs & Hty): hc_bnd Hhc Hb.
    forwards (hd & Hh & Hhd): hds_has Hty Hcomp.
    forwards (o & Eo): hd_dec_trm Hhd. subst hd.
    forwards (Hic & Hxc): init_sel_inv Hit.
    forwards (_ & _ & Hwc): fsh_wch Hfsh.
    forwards Hci: Hwc Hxc Hbs. inversion Hci; subst.
    match goal with Hcds : committed_heap_defs _ _ |- _ =>
      forwards Hcd: committed_defs_in Hcds (labels_has_in Hh) end.
    inversion Hcd; subst.
    exists s Sigma (trm_var (avar_f x0)). eapply red_sel; eauto.
  (* app *)
  - right. forwards (x & z & S & U' & Ex & Ez & Hf & Ha & Hsub): inv_app Ht. subst a a0.
    forwards (L & S' & U'' & Hb & HSS & HUU): canon_all Hi Hf.
    forwards (t1 & L2 & Hbl & Hbody): hc_all Hhc Hb.
    exists s Sigma (open z t1). eapply red_app; eauto.
  (* let *)
  - right. do 3 eexists. apply red_let_sta.
  (* lit *)
  - right. destruct (var_fresh (dom Sigma)) as [x Hx].
    do 3 eexists. apply red_let_lit with (x := x). auto.
  (* asn *)
  - right. forwards (x & y & S & U' & Ex & Ey & Hx & Hy & Hsub): inv_asn Ht. subst a a0.
    forwards (V & R & Hb & Hr & Hcomp & HSV & HVU): canon_fld Hi Hx.
    forwards (hds & Hbs & Hty): hc_bnd Hhc Hb.
    forwards (hd & Hh & Hhd): hds_has Hty Hcomp.
    forwards (o & Eo): hd_dec_trm Hhd. subst hd.
    forwards (hds' & Hu): defs_update_exists y Hh.
    destruct (@binds_split item Sigma x (item_obj R hds) Hbs) as (S1 & S2 & ES & Hx2).
    exists s (S1 & x ~ item_obj R hds' & S2) (trm_var (avar_f y)).
    apply red_asn. exists R hds hds' S1 S2. splits; auto.
  (* new *)
  - right. forwards (c & Ts & is' & U' & xs & Ec & Hc' & Havs & Hvx & Hsub): inv_new Ht. subst a.
    forwards Hbc: canon_con Hi Hc'.
    forwards (ds & t0 & Hbl & Hlt): hc_con Hhc Hbc.
    destruct (var_fresh (dom Sigma \u fv (open_rec_vars 1 xs ds : defs))) as [x Hx].
    notin_split.
    exists (frame_ret x :: s)%list
           (Sigma & x ~ item_obj (open_rec_vars 1 xs U') (open_vars (x :: xs) (heap_defs_of_defs ds)))
           (open_vars (x :: xs) t0).
    eapply red_new; eauto.
    rewrite (vars_of_avars_len Hvx). eapply ty_avars_len; eauto.
Qed.
