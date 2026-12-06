Set Implicit Arguments.

Require Import Coq.Program.Equality List String.

Require Import Sequences.

Require Import Definitions Lookup Reduction PreciseTyping TightTyping.

Close Scope string_scope.

(* ===== Infra ===== *)

(** * Free variables *)

Definition fv_avar (a: avar) : vars :=
  match a with
  | avar_b _ => \{}
  | avar_f x => \{x}
  end.

Definition fv_path (p: path) : vars :=
  match p with
  | p_sel a _ => fv_avar a
  end.

Fixpoint fv_typ (T: typ) : vars :=
  match T with
  | typ_top        => \{}
  | typ_bot        => \{}
  | typ_rcd D      => fv_dec D
  | T1 ∧ T2        => fv_typ T1 \u fv_typ T2
  | p ↓ L          => fv_path p
  | μ T            => fv_typ T
  | ∀(T1) T2       => fv_typ T1 \u fv_typ T2
  | {{ p }}        => fv_path p
  end
with fv_dec (D: dec) : vars :=
  match D with
  | { A >: T <: U } => fv_typ T \u fv_typ U
  | { a ⦂ T } => fv_typ T
  end.

Fixpoint fv_trm (t: trm) : vars :=
  match t with
  | trm_val v      => fv_val v
  | trm_path p     => fv_path p
  | trm_app p q    => fv_path p \u fv_path q
  | trm_let t1 t2  => fv_trm t1 \u fv_trm t2
  end
with fv_val (v: val) : vars :=
  match v with
  | ν(T) ds => fv_typ T \u fv_defs ds
  | λ(T) e  => fv_typ T \u fv_trm e
  end
with fv_def (d: def) : vars :=
  match d with
  | def_typ _ T => fv_typ T
  | def_trm _ t => fv_defrhs t
  end
with fv_defs (ds: defs) : vars :=
  match ds with
  | defs_nil => \{}
  | defs_cons tl d => fv_defs tl \u fv_def d
  end
with fv_defrhs (t: def_rhs) : vars :=
  match t with
  | defp p => fv_path p
  | defv v => fv_val v
  end.

Definition fv_ctx_types (G: ctx) : vars := fv_in_values (fun T => fv_typ T) G.

Ltac gather_vars :=
  let A := gather_vars_with (fun x : vars => x) in
  let B := gather_vars_with (fun x : var => \{ x }) in
  let C := gather_vars_with (fun x : ctx => (dom x) \u (fv_ctx_types x)) in
  let D := gather_vars_with (fun x : sta => dom x) in
  let E := gather_vars_with (fun x : avar => fv_avar x) in
  let F := gather_vars_with (fun x : path => fv_path x) in
  let G := gather_vars_with (fun x : trm => fv_trm x) in
  let H := gather_vars_with (fun x : val => fv_val x) in
  let I := gather_vars_with (fun x : def => fv_def x) in
  let J := gather_vars_with (fun x : defs => fv_defs x) in
  let K := gather_vars_with (fun x : typ => fv_typ x) in
  let L := gather_vars_with (fun x : dec => fv_dec x) in
  let M := gather_vars_with (fun x : def_rhs => fv_defrhs x) in
  constr:(A \u B \u C \u D \u E \u F \u G \u H \u I \u J \u K \u L \u M).

Ltac pick_fresh x :=
  let L := gather_vars in (pick_fresh_gen L x).

Tactic Notation "apply_fresh" constr(T) "as" ident(x) :=
  apply_fresh_base T gather_vars x.

(** * Induction schemes *)

Scheme typ_mut := Induction for typ Sort Prop
with dec_mut := Induction for dec Sort Prop.
Combined Scheme typ_mutind from typ_mut, dec_mut.

Scheme trm_mut := Induction for trm Sort Prop
with val_mut := Induction for val Sort Prop
with def_mut := Induction for def Sort Prop
with defs_mut := Induction for defs Sort Prop
with defrhs_mut := Induction for def_rhs Sort Prop.
Combined Scheme trm_mutind from trm_mut, val_mut, def_mut, defs_mut, defrhs_mut.

Scheme ts_ty_trm_mut := Induction for ty_trm Sort Prop
with ts_ty_def_mut := Induction for ty_def Sort Prop
with ts_ty_defs_mut := Induction for ty_defs Sort Prop
with ts_subtyp := Induction for subtyp Sort Prop.
Combined Scheme ts_mutind from ts_ty_trm_mut, ts_ty_def_mut, ts_ty_defs_mut, ts_subtyp.

Scheme rcd_dec_mut := Induction for record_dec Sort Prop
with rcd_typ_mut := Induction for record_typ Sort Prop
with inert_typ_mut := Induction for inert_typ Sort Prop.
Combined Scheme rcd_mutind from rcd_dec_mut, rcd_typ_mut, inert_typ_mut.

Scheme repl_typ_mut := Induction for repl_typ Sort Prop
with repl_dec_mut := Induction for repl_dec Sort Prop.
Combined Scheme repl_mutind from repl_typ_mut, repl_dec_mut.

Hint Constructors ty_trm ty_def ty_defs subtyp repl_typ repl_dec record_dec record_typ inert_typ inert : core.

(** * Paths *)

Definition named_path (p: path) := exists x bs, p = p_sel (avar_f x) bs.

Lemma sel_fields_nil : forall p, p •• nil = p.
Proof. intros [a bs]. reflexivity. Qed.

Lemma sel_fields_cons : forall p a bs, p •• (a :: bs) = (p •• bs) • a.
Proof. intros [x cs] a bs. reflexivity. Qed.

Lemma sel_fields_app : forall p bs cs, (p •• bs) •• cs = p •• (cs ++ bs).
Proof. intros [x ds] bs cs. simpl. rewrite app_assoc. reflexivity. Qed.

Lemma sel_field_to_fields : forall p a, p • a = p •• (a :: nil).
Proof. intros [x cs] a. reflexivity. Qed.

Lemma sel_field_inj : forall p q a b, p • a = q • b -> p = q /\ a = b.
Proof.
  intros [x cs] [y ds] a b H. simpl in H. inversion H. auto.
Qed.
Arguments sel_field_inj {p q a b}.

Lemma sel_fields_inj : forall p q bs, p •• bs = q •• bs -> p = q.
Proof.
  intros [x cs] [y ds] bs H. simpl in H. inversion H.
  apply app_inv_head in H2. subst. auto.
Qed.

Lemma named_sel : forall p a, named_path p -> named_path (p • a).
Proof. intros p a [x [bs ->]]. exists x (a :: bs). auto. Qed.

Lemma named_sels : forall p bs, named_path p -> named_path (p •• bs).
Proof. intros p bs [x [cs ->]]. exists x (bs ++ cs). auto. Qed.

(** * Substitution *)

Definition subst_path (z: var) (u: path) (p: path) : path :=
  match p with
  | p_sel (avar_f x) bs => If x = z then u •• bs else p
  | p_sel (avar_b _) _ => p
  end.

Fixpoint subst_typ (z: var) (u: path) (T: typ) : typ :=
  match T with
  | typ_top        => typ_top
  | typ_bot        => typ_bot
  | typ_rcd D      => typ_rcd (subst_dec z u D)
  | T1 ∧ T2        => subst_typ z u T1 ∧ subst_typ z u T2
  | p ↓ L          => subst_path z u p ↓ L
  | μ T            => μ (subst_typ z u T)
  | ∀(T1) T2       => ∀(subst_typ z u T1) subst_typ z u T2
  | {{ p }}        => {{ subst_path z u p }}
  end
with subst_dec (z: var) (u: path) (D: dec) : dec :=
  match D with
  | { A >: T <: U } => { A >: subst_typ z u T <: subst_typ z u U }
  | { a ⦂ T } => { a ⦂ subst_typ z u T }
  end.

Fixpoint subst_trm (z: var) (u: path) (t: trm) : trm :=
  match t with
  | trm_val v      => trm_val (subst_val z u v)
  | trm_path p     => trm_path (subst_path z u p)
  | trm_app p q    => trm_app (subst_path z u p) (subst_path z u q)
  | trm_let t1 t2  => trm_let (subst_trm z u t1) (subst_trm z u t2)
  end
with subst_val (z: var) (u: path) (v: val) : val :=
  match v with
  | ν(T) ds => ν(subst_typ z u T) subst_defs z u ds
  | λ(T) e  => λ(subst_typ z u T) subst_trm z u e
  end
with subst_def (z: var) (u: path) (d: def) : def :=
  match d with
  | def_typ A T => def_typ A (subst_typ z u T)
  | def_trm a t => def_trm a (subst_defrhs z u t)
  end
with subst_defs (z: var) (u: path) (ds: defs) : defs :=
  match ds with
  | defs_nil => defs_nil
  | defs_cons tl d => defs_cons (subst_defs z u tl) (subst_def z u d)
  end
with subst_defrhs (z: var) (u: path) (t: def_rhs) : def_rhs :=
  match t with
  | defp p => defp (subst_path z u p)
  | defv v => defv (subst_val z u v)
  end.

Definition subst_ctx (z: var) (u: path) (G: ctx) : ctx := map (subst_typ z u) G.

Lemma subst_path_sel : forall z u p a,
    subst_path z u (p • a) = (subst_path z u p) • a.
Proof.
  intros z u [[n | x] bs] a; simpl; auto.
  case_if; auto. destruct u; auto.
Qed.

Lemma subst_path_sels : forall z u p bs,
    subst_path z u (p •• bs) = (subst_path z u p) •• bs.
Proof.
  intros z u [[n | x] cs] bs; simpl; auto.
  case_if; auto. rewrite sel_fields_app. auto.
Qed.

Lemma subst_path_fresh : forall z u p, z \notin fv_path p -> subst_path z u p = p.
Proof.
  intros z u [[n | x] bs] H; simpl in *; auto.
  case_if; auto. subst. false. apply H. apply in_singleton_self.
Qed.

Lemma subst_path_named : forall z u p, named_path u -> named_path p -> named_path (subst_path z u p).
Proof.
  intros z u p Hu [x [bs ->]]. simpl. case_if.
  - apply~ named_sels.
  - eexists; eauto.
Qed.

(** ** Substitution of a fresh variable *)

Lemma subst_fresh_typ_dec: forall z u,
    (forall T, z \notin fv_typ T -> subst_typ z u T = T) /\
    (forall D, z \notin fv_dec D -> subst_dec z u D = D).
Proof.
  intros. apply typ_mutind; intros; simpl in *; auto;
  repeat match goal with
         | H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H
         end;
  repeat match goal with
         | H: _ -> _ = _ |- _ => rewrite H; auto
         end;
  try rewrite subst_path_fresh; auto.
Qed.

Lemma subst_fresh_typ : forall z u T, z \notin fv_typ T -> subst_typ z u T = T.
Proof. intros. apply* subst_fresh_typ_dec. Qed.

Lemma subst_fresh_trm_all: forall z u,
    (forall t, z \notin fv_trm t -> subst_trm z u t = t) /\
    (forall v, z \notin fv_val v -> subst_val z u v = v) /\
    (forall d, z \notin fv_def d -> subst_def z u d = d) /\
    (forall ds, z \notin fv_defs ds -> subst_defs z u ds = ds) /\
    (forall t, z \notin fv_defrhs t -> subst_defrhs z u t = t).
Proof.
  intros. apply trm_mutind; intros; simpl in *; auto;
  repeat match goal with
         | H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H
         end;
  repeat match goal with
         | H: _ -> _ = _ |- _ => rewrite H; auto
         end;
  repeat rewrite subst_fresh_typ; auto;
  repeat rewrite subst_path_fresh; auto.
Qed.

(** ** Substitution commutes with variable opening *)

Lemma subst_open_commute_path : forall z u y k p,
    y <> z -> named_path u ->
    subst_path z u (open_rec_path k y p) = open_rec_path k y (subst_path z u p).
Proof.
  intros z u y k [[n | x] bs] Hyz [w [cs ->]]; simpl.
  - case_if; simpl; auto. case_if; auto.
  - case_if; simpl; auto.
Qed.

Lemma subst_open_commute_typ_dec: forall z u y, y <> z -> named_path u ->
    (forall T k, subst_typ z u (open_rec_typ k y T) = open_rec_typ k y (subst_typ z u T)) /\
    (forall D k, subst_dec z u (open_rec_dec k y D) = open_rec_dec k y (subst_dec z u D)).
Proof.
  intros. apply typ_mutind; intros; simpl; f_equal*;
  apply* subst_open_commute_path.
Qed.

Lemma subst_open_commute_typ: forall z u y T, y <> z -> named_path u ->
    subst_typ z u (open_typ y T) = open_typ y (subst_typ z u T).
Proof. intros. apply* subst_open_commute_typ_dec. Qed.

Lemma subst_open_commute_trm_all: forall z u y, y <> z -> named_path u ->
    (forall t k, subst_trm z u (open_rec_trm k y t) = open_rec_trm k y (subst_trm z u t)) /\
    (forall v k, subst_val z u (open_rec_val k y v) = open_rec_val k y (subst_val z u v)) /\
    (forall d k, subst_def z u (open_rec_def k y d) = open_rec_def k y (subst_def z u d)) /\
    (forall ds k, subst_defs z u (open_rec_defs k y ds) = open_rec_defs k y (subst_defs z u ds)) /\
    (forall t k, subst_defrhs z u (open_rec_defrhs k y t) = open_rec_defrhs k y (subst_defrhs z u t)).
Proof.
  intros. apply trm_mutind; intros; simpl; f_equal*;
  try apply* subst_open_commute_path; apply* subst_open_commute_typ_dec.
Qed.

Lemma subst_open_commute_trm: forall z u y t, y <> z -> named_path u ->
    subst_trm z u (open_trm y t) = open_trm y (subst_trm z u t).
Proof. intros. apply* subst_open_commute_trm_all. Qed.

Lemma subst_open_commute_defs: forall z u y ds, y <> z -> named_path u ->
    subst_defs z u (open_defs y ds) = open_defs y (subst_defs z u ds).
Proof. intros. apply* subst_open_commute_trm_all. Qed.

(** ** Substitution commutes with path opening *)

Lemma subst_open_p_commute_path : forall z u k p q,
    named_path u ->
    subst_path z u (open_rec_path_p k p q) = open_rec_path_p k (subst_path z u p) (subst_path z u q).
Proof.
  intros z u k [a bs] [[n | x] cs] [w [ds ->]];
  destruct a as [m | y]; simpl; repeat (case_if; simpl; subst); auto;
  rewrite app_assoc; auto.
Qed.

Lemma subst_open_p_commute_typ_dec: forall z u p, named_path u ->
    (forall T k, subst_typ z u (open_rec_typ_p k p T) = open_rec_typ_p k (subst_path z u p) (subst_typ z u T)) /\
    (forall D k, subst_dec z u (open_rec_dec_p k p D) = open_rec_dec_p k (subst_path z u p) (subst_dec z u D)).
Proof.
  intros. apply typ_mutind; intros; simpl; f_equal*;
  apply* subst_open_p_commute_path.
Qed.

Lemma subst_open_p_commute_typ: forall z u p T, named_path u ->
    subst_typ z u (open_typ_p p T) = open_typ_p (subst_path z u p) (subst_typ z u T).
Proof. intros. apply* subst_open_p_commute_typ_dec. Qed.

Lemma subst_open_p_commute_trm_all: forall z u p, named_path u ->
    (forall t k, subst_trm z u (open_rec_trm_p k p t) = open_rec_trm_p k (subst_path z u p) (subst_trm z u t)) /\
    (forall v k, subst_val z u (open_rec_val_p k p v) = open_rec_val_p k (subst_path z u p) (subst_val z u v)) /\
    (forall d k, subst_def z u (open_rec_def_p k p d) = open_rec_def_p k (subst_path z u p) (subst_def z u d)) /\
    (forall ds k, subst_defs z u (open_rec_defs_p k p ds) = open_rec_defs_p k (subst_path z u p) (subst_defs z u ds)) /\
    (forall t k, subst_defrhs z u (open_rec_defrhs_p k p t) = open_rec_defrhs_p k (subst_path z u p) (subst_defrhs z u t)).
Proof.
  intros. apply trm_mutind; intros; simpl; f_equal*;
  try apply* subst_open_p_commute_path; apply* subst_open_p_commute_typ_dec.
Qed.

Lemma subst_open_p_commute_defs: forall z u p ds, named_path u ->
    subst_defs z u (open_defs_p p ds) = open_defs_p (subst_path z u p) (subst_defs z u ds).
Proof. intros. apply* subst_open_p_commute_trm_all. Qed.

(** ** Substitution after opening with the same variable *)

Lemma subst_intro_path : forall z u k p,
    z \notin fv_path p ->
    subst_path z u (open_rec_path k z p) = open_rec_path_p k u p.
Proof.
  intros z u k [[n | x] bs] H; simpl in *.
  - case_if; simpl.
    + case_if. destruct u; reflexivity.
    + destruct u; auto.
  - case_if.
    + subst. false. apply H. apply in_singleton_self.
    + destruct u; auto.
Qed.

Lemma subst_intro_typ_dec: forall z u,
    (forall T k, z \notin fv_typ T -> subst_typ z u (open_rec_typ k z T) = open_rec_typ_p k u T) /\
    (forall D k, z \notin fv_dec D -> subst_dec z u (open_rec_dec k z D) = open_rec_dec_p k u D).
Proof.
  intros. apply typ_mutind; intros; simpl in *;
  repeat match goal with
         | H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H
         end;
  f_equal*; apply* subst_intro_path.
Qed.

Lemma subst_intro_typ: forall z u T, z \notin fv_typ T ->
    subst_typ z u (open_typ z T) = open_typ_p u T.
Proof. intros. apply* subst_intro_typ_dec. Qed.

Lemma subst_intro_trm_all: forall z u,
    (forall t k, z \notin fv_trm t -> subst_trm z u (open_rec_trm k z t) = open_rec_trm_p k u t) /\
    (forall v k, z \notin fv_val v -> subst_val z u (open_rec_val k z v) = open_rec_val_p k u v) /\
    (forall d k, z \notin fv_def d -> subst_def z u (open_rec_def k z d) = open_rec_def_p k u d) /\
    (forall ds k, z \notin fv_defs ds -> subst_defs z u (open_rec_defs k z ds) = open_rec_defs_p k u ds) /\
    (forall t k, z \notin fv_defrhs t -> subst_defrhs z u (open_rec_defrhs k z t) = open_rec_defrhs_p k u t).
Proof.
  intros. apply trm_mutind; intros; simpl in *;
  repeat match goal with
         | H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H
         end;
  f_equal*; try apply* subst_intro_path; apply* subst_intro_typ_dec.
Qed.

Lemma subst_intro_trm: forall z u t, z \notin fv_trm t ->
    subst_trm z u (open_trm z t) = open_trm_p u t.
Proof. intros. apply* subst_intro_trm_all. Qed.

Lemma subst_intro_defs: forall z u ds, z \notin fv_defs ds ->
    subst_defs z u (open_defs z ds) = open_defs_p u ds.
Proof. intros. apply* subst_intro_trm_all. Qed.

(** ** Opening with a variable path is opening with the variable *)

Lemma open_var_path : forall x k p,
    open_rec_path_p k (pvar x) p = open_rec_path k x p.
Proof.
  intros x k [[n | y] bs]; simpl; auto.
  case_if; auto. rewrite app_nil_r. auto.
Qed.

Lemma open_var_typ_dec: forall x,
    (forall T k, open_rec_typ_p k (pvar x) T = open_rec_typ k x T) /\
    (forall D k, open_rec_dec_p k (pvar x) D = open_rec_dec k x D).
Proof.
  intros. apply typ_mutind; intros; simpl; f_equal*; apply open_var_path.
Qed.

Lemma open_var_typ: forall x T, open_typ_p (pvar x) T = open_typ x T.
Proof. intros. apply open_var_typ_dec. Qed.

Lemma open_var_trm_all: forall x,
    (forall t k, open_rec_trm_p k (pvar x) t = open_rec_trm k x t) /\
    (forall v k, open_rec_val_p k (pvar x) v = open_rec_val k x v) /\
    (forall d k, open_rec_def_p k (pvar x) d = open_rec_def k x d) /\
    (forall ds k, open_rec_defs_p k (pvar x) ds = open_rec_defs k x ds) /\
    (forall t k, open_rec_defrhs_p k (pvar x) t = open_rec_defrhs k x t).
Proof.
  intros. apply trm_mutind; intros; simpl; f_equal*;
  try apply open_var_path; apply open_var_typ_dec.
Qed.

Lemma open_var_trm: forall x t, open_trm_p (pvar x) t = open_trm x t.
Proof. intros. apply open_var_trm_all. Qed.

Lemma open_var_defs: forall x ds, open_defs_p (pvar x) ds = open_defs x ds.
Proof. intros. apply open_var_trm_all. Qed.

(** ** Injectivity of opening with a fresh variable *)

Lemma open_fresh_inj_path : forall z k p1 p2,
    z \notin fv_path p1 -> z \notin fv_path p2 ->
    open_rec_path k z p1 = open_rec_path k z p2 -> p1 = p2.
Proof.
  intros z k [[n1 | x1] bs1] [[n2 | x2] bs2] H1 H2 Heq; simpl in *;
  repeat case_if; inversion Heq; subst; auto;
  false; [apply H2 | apply H1]; apply in_singleton_self.
Qed.

Lemma open_fresh_inj_typ_dec : forall z,
    (forall T1 T2 k, z \notin fv_typ T1 -> z \notin fv_typ T2 ->
                open_rec_typ k z T1 = open_rec_typ k z T2 -> T1 = T2) /\
    (forall D1 D2 k, z \notin fv_dec D1 -> z \notin fv_dec D2 ->
                open_rec_dec k z D1 = open_rec_dec k z D2 -> D1 = D2).
Proof.
  intros. apply typ_mutind; intros;
  match goal with
  | H: open_rec_typ _ _ _ = open_rec_typ _ _ ?T |- _ => destruct T; simpl in H; inversion H
  | H: open_rec_dec _ _ _ = open_rec_dec _ _ ?D |- _ => destruct D; simpl in H; inversion H
  end;
  simpl in *; subst; auto;
  repeat match goal with
         | H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H
         end;
  f_equal; eauto using open_fresh_inj_path.
Qed.

Lemma open_fresh_inj_typ : forall z T1 T2 k,
    z \notin fv_typ T1 -> z \notin fv_typ T2 ->
    open_rec_typ k z T1 = open_rec_typ k z T2 -> T1 = T2.
Proof. intros. apply* open_fresh_inj_typ_dec. Qed.

(** ** Labels and definitions under opening/substitution *)

Lemma get_def_open_p : forall l k p ds,
    get_def l (open_rec_defs_p k p ds) = option_map (open_rec_def_p k p) (get_def l ds).
Proof.
  intros l k p ds. induction ds; simpl; auto.
  destruct d; simpl; repeat case_if; auto.
Qed.

Lemma label_open_def_p : forall k p d, label_of_def (open_rec_def_p k p d) = label_of_def d.
Proof. intros. destruct d; auto. Qed.

Lemma label_subst_def : forall z u d, label_of_def (subst_def z u d) = label_of_def d.
Proof. intros. destruct d; auto. Qed.

Lemma get_def_subst : forall l z u ds,
    get_def l (subst_defs z u ds) = option_map (subst_def z u) (get_def l ds).
Proof.
  intros l z u ds. induction ds; simpl; auto.
  destruct d; simpl; repeat case_if; auto.
Qed.

Lemma defs_hasnt_subst : forall z u ds l,
    defs_hasnt ds l -> defs_hasnt (subst_defs z u ds) l.
Proof.
  unfold defs_hasnt. intros. rewrite get_def_subst. rewrite H. auto.
Qed.

(** ** Replacement and substitution / opening *)

Lemma repl_subst : forall z u, named_path u ->
    (forall p q T T', repl_typ p q T T' ->
                 repl_typ (subst_path z u p) (subst_path z u q) (subst_typ z u T) (subst_typ z u T')) /\
    (forall p q D D', repl_dec p q D D' ->
                 repl_dec (subst_path z u p) (subst_path z u q) (subst_dec z u D) (subst_dec z u D')).
Proof.
  intros z u Hu. apply repl_mutind; intros; simpl; eauto;
  repeat rewrite subst_path_sels; eauto.
Qed.

Lemma open_p_named_path : forall k u p,
    named_path p -> open_rec_path_p k u p = p.
Proof.
  intros k [a cs] p [x [bs ->]]. reflexivity.
Qed.

Lemma open_p_sels_named : forall k u p bs,
    named_path p -> open_rec_path_p k u (p •• bs) = p •• bs.
Proof.
  intros. apply open_p_named_path. apply* named_sels.
Qed.

Lemma repl_open_p : forall u,
    (forall p q T T', repl_typ p q T T' -> named_path p -> named_path q -> forall k,
                 repl_typ p q (open_rec_typ_p k u T) (open_rec_typ_p k u T')) /\
    (forall p q D D', repl_dec p q D D' -> named_path p -> named_path q -> forall k,
                 repl_dec p q (open_rec_dec_p k u D) (open_rec_dec_p k u D')).
Proof.
  intros u. apply repl_mutind; intros; simpl; eauto;
  repeat rewrite open_p_sels_named; eauto.
Qed.

Lemma repl_open_var : forall y p q T T' k,
    repl_typ p q T T' -> named_path p -> named_path q ->
    repl_typ p q (open_rec_typ k y T) (open_rec_typ k y T').
Proof.
  intros. rewrite <- !(proj1 (open_var_typ_dec y)). apply* repl_open_p.
Qed.

Lemma repl_swap_all :
    (forall p q T T', repl_typ p q T T' -> repl_typ q p T' T) /\
    (forall p q D D', repl_dec p q D D' -> repl_dec q p D' D).
Proof. apply repl_mutind; intros; eauto. Qed.

Lemma repl_swap : forall p q T T', repl_typ p q T T' -> repl_typ q p T' T.
Proof. intros. apply* repl_swap_all. Qed.

Lemma repl_mid_all : forall s,
    (forall p q T T', repl_typ p q T T' -> exists T'', repl_typ p s T T'' /\ repl_typ s q T'' T') /\
    (forall p q D D', repl_dec p q D D' -> exists D'', repl_dec p s D D'' /\ repl_dec s q D'' D').
Proof.
  intros s. apply repl_mutind; intros;
  try solve [
    match goal with
    | H: exists _, _ |- exists _, _ =>
      destruct H as [X [? ?]]; eexists; split; eauto
    end].
  - exists (s •• bs ↓ A). eauto.
  - exists {{ s •• bs }}. eauto.
Qed.

Lemma repl_mid : forall s p q T T', repl_typ p q T T' -> exists T'', repl_typ p s T T'' /\ repl_typ s q T'' T'.
Proof. intros. apply* repl_mid_all. Qed.

Lemma repl_same_all :
    (forall p q T T', repl_typ p q T T' -> p = q -> T = T') /\
    (forall p q D D', repl_dec p q D D' -> p = q -> D = D').
Proof. apply repl_mutind; intros; subst; f_equal; auto. Qed.

Lemma repl_same : forall p T T', repl_typ p p T T' -> T = T'.
Proof. intros. apply* repl_same_all. Qed.

Lemma repl_sngl_self : forall p q, repl_typ p q {{ p }} {{ q }}.
Proof. intros. pose proof (rsngl p q nil) as H. rewrite !sel_fields_nil in H. exact H. Qed.

(* ===== Typing ===== *)

(** * Weakening *)

Lemma weaken_rules:
  (forall G t T, G ⊢ t : T -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
                                    G1 & G2 & G3 ⊢ t : T) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
                                    x; bs; G1 & G2 & G3 ⊢ d : D) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
                                    x; bs; G1 & G2 & G3 ⊢ ds :: T) /\
  (forall G T U, G ⊢ T <: U -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
                                    G1 & G2 & G3 ⊢ T <: U).
Proof.
  apply ts_mutind; intros; subst; eauto using binds_weaken.
  - apply_fresh ty_all_intro as z. assert (z \notin L) by auto.
    rewrite <- concat_assoc. apply H; auto; rewrite concat_assoc; auto.
  - apply_fresh ty_new_intro as z. assert (z \notin L) by auto.
    rewrite <- concat_assoc. apply H; auto; rewrite concat_assoc; auto.
  - apply_fresh ty_let as z; eauto. assert (z \notin L) by auto.
    rewrite <- concat_assoc. apply H0; auto; rewrite concat_assoc; auto.
  - apply_fresh subtyp_all as z; eauto. assert (z \notin L) by auto.
    rewrite <- concat_assoc. apply H0; auto; rewrite concat_assoc; auto.
Qed.

Lemma weaken_ty_trm : forall G1 G2 t T,
    G1 ⊢ t : T -> ok (G1 & G2) -> G1 & G2 ⊢ t : T.
Proof.
  intros. assert (G1 & G2 = G1 & G2 & empty) as Heq by (rewrite concat_empty_r; auto).
  rewrite Heq. apply* weaken_rules. rewrite concat_empty_r. auto. rewrite* <- Heq.
Qed.

Lemma weaken_subtyp : forall G1 G2 T U,
    G1 ⊢ T <: U -> ok (G1 & G2) -> G1 & G2 ⊢ T <: U.
Proof.
  intros. assert (G1 & G2 = G1 & G2 & empty) as Heq by (rewrite concat_empty_r; auto).
  rewrite Heq. apply* weaken_rules. rewrite concat_empty_r. auto. rewrite* <- Heq.
Qed.

Lemma weaken_ty_defs : forall x bs G1 G2 ds T,
    x; bs; G1 ⊢ ds :: T -> ok (G1 & G2) -> x; bs; G1 & G2 ⊢ ds :: T.
Proof.
  intros. assert (G1 & G2 = G1 & G2 & empty) as Heq by (rewrite concat_empty_r; auto).
  rewrite Heq. apply* weaken_rules. rewrite concat_empty_r. auto. rewrite* <- Heq.
Qed.

Lemma weaken_ty_def : forall x bs G1 G2 d D,
    x; bs; G1 ⊢ d : D -> ok (G1 & G2) -> x; bs; G1 & G2 ⊢ d : D.
Proof.
  intros. assert (G1 & G2 = G1 & G2 & empty) as Heq by (rewrite concat_empty_r; auto).
  rewrite Heq. apply* weaken_rules. rewrite concat_empty_r. auto. rewrite* <- Heq.
Qed.

(** * Narrowing *)

Lemma binds_middle_change : forall (A: Type) G1 G2 x (S1 S2: A) y T,
    binds y T (G1 & x ~ S1 & G2) -> y <> x -> ok (G1 & x ~ S2 & G2) ->
    binds y T (G1 & x ~ S2 & G2).
Proof.
  intros. apply binds_weaken; auto. apply* binds_subst.
Qed.

Lemma narrow_rules:
  (forall G t T, G ⊢ t : T -> forall G1 G2 x S1 S2, G = G1 & x ~ S1 & G2 -> ok G ->
     G1 & x ~ S2 & G2 ⊢ tvar x : S1 -> G1 & x ~ S2 & G2 ⊢ t : T) /\
  (forall y bs G d D, y; bs; G ⊢ d : D -> forall G1 G2 x S1 S2, G = G1 & x ~ S1 & G2 -> ok G ->
     G1 & x ~ S2 & G2 ⊢ tvar x : S1 -> y; bs; G1 & x ~ S2 & G2 ⊢ d : D) /\
  (forall y bs G ds T, y; bs; G ⊢ ds :: T -> forall G1 G2 x S1 S2, G = G1 & x ~ S1 & G2 -> ok G ->
     G1 & x ~ S2 & G2 ⊢ tvar x : S1 -> y; bs; G1 & x ~ S2 & G2 ⊢ ds :: T) /\
  (forall G T U, G ⊢ T <: U -> forall G1 G2 x S1 S2, G = G1 & x ~ S1 & G2 -> ok G ->
     G1 & x ~ S2 & G2 ⊢ tvar x : S1 -> G1 & x ~ S2 & G2 ⊢ T <: U).
Proof.
  apply ts_mutind; intros; subst; eauto.
  - destruct (classicT (x = x0)) as [-> | Hne].
    + lets Heq: (binds_middle_eq_inv b H0). subst. auto.
    + constructor. apply* binds_middle_change. apply* ok_middle_change.
  - apply_fresh ty_all_intro as z. assert (z \notin L) by auto.
    rewrite <- concat_assoc. eapply H; eauto; rewrite concat_assoc; auto.
    apply weaken_ty_trm; auto. apply ok_push; auto. apply* ok_middle_change.
  - apply_fresh ty_new_intro as z. assert (z \notin L) by auto.
    rewrite <- concat_assoc. eapply H; eauto; rewrite concat_assoc; auto.
    apply weaken_ty_trm; auto. apply ok_push; auto. apply* ok_middle_change.
  - apply_fresh ty_let as z; eauto. assert (z \notin L) by auto.
    rewrite <- concat_assoc. eapply H0; eauto; rewrite concat_assoc; auto.
    apply weaken_ty_trm; auto. apply ok_push; auto. apply* ok_middle_change.
  - apply_fresh subtyp_all as z; eauto. assert (z \notin L) by auto.
    rewrite <- concat_assoc. eapply H0; eauto; rewrite concat_assoc; auto.
    apply weaken_ty_trm; auto. apply ok_push; auto. apply* ok_middle_change.
Qed.

Lemma narrow_typing : forall G x S1 S2 t T,
    G & x ~ S1 ⊢ t : T -> ok (G & x ~ S1) -> G ⊢ S2 <: S1 -> G & x ~ S2 ⊢ t : T.
Proof.
  intros. rewrite <- (concat_empty_r (G & x ~ S2)).
  destruct narrow_rules as [Hn _]. eapply Hn with (S1 := S1); try rewrite concat_empty_r; eauto.
  apply ty_sub with S2; auto. apply weaken_subtyp; auto.
  destruct (ok_push_inv H0). apply* ok_push.
Qed.

Lemma narrow_subtyping : forall G x S1 S2 T U,
    G & x ~ S1 ⊢ T <: U -> ok (G & x ~ S1) -> G ⊢ S2 <: S1 -> G & x ~ S2 ⊢ T <: U.
Proof.
  intros. rewrite <- (concat_empty_r (G & x ~ S2)).
  destruct narrow_rules as [_ [_ [_ Hn]]]. eapply Hn with (S1 := S1); try rewrite concat_empty_r; eauto.
  apply ty_sub with S2; auto. apply weaken_subtyp; auto.
  destruct (ok_push_inv H0). apply* ok_push.
Qed.

Lemma narrow_ty_defs_var : forall G x S1 S2 y bs ds T,
    y; bs; G & x ~ S1 ⊢ ds :: T -> ok (G & x ~ S1) -> G & x ~ S2 ⊢ tvar x : S1 ->
    y; bs; G & x ~ S2 ⊢ ds :: T.
Proof.
  intros. rewrite <- (concat_empty_r (G & x ~ S2)).
  destruct narrow_rules as [_ [_ [Hn _]]]. eapply Hn with (S1 := S1); try rewrite concat_empty_r; eauto.
Qed.

(** * Paths typed are named *)

Lemma typed_path_named : forall G t T, G ⊢ t : T -> forall p, t = trm_path p -> named_path p.
Proof.
  intros G t T H. induction H; intros p0 Heq; inversion Heq; clear Heq; subst; eauto.
  - eexists; eauto.
  - apply* named_sel.
  - match goal with
    | IH: forall p, trm_path (?q • ?a) = trm_path p -> named_path p |- named_path ?q =>
      destruct (IH _ eq_refl) as [x [bs Hp]]; destruct q as [b cs]; simpl in Hp;
      inversion Hp; subst; exists x cs; auto
    end.
  - apply* named_sel.
Qed.

(** * Substitution *)

Lemma tight_bounds_subst : forall z u,
    (forall T, tight_bounds T -> tight_bounds (subst_typ z u T)) /\
    (forall D, tight_bounds_dec D -> tight_bounds_dec (subst_dec z u D)).
Proof.
  intros. apply typ_mutind; intros; simpl in *; auto.
  - destruct H1; auto.
  - subst. auto.
Qed.

Lemma subst_ctx_push : forall z u G x T,
    subst_ctx z u (G & x ~ T) = subst_ctx z u G & x ~ subst_typ z u T.
Proof. intros. unfold subst_ctx. rewrite map_push. auto. Qed.

Ltac subst_spec :=
  repeat match goal with
  | H: forall G3 G4, ?G1 & ?z ~ ?S & ?G2 = G3 & ?z ~ ?S & G4 -> _ |- _ =>
    specialize (H _ _ eq_refl ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))
  end.

Lemma subst_rules: forall z u S,
  (forall G t T, G ⊢ t : T -> forall G1 G2, G = G1 & z ~ S & G2 -> ok G ->
     (forall y U, binds y U G1 -> z \notin fv_typ U) -> named_path u ->
     G1 ⊢ trm_path u : subst_typ z u S ->
     G1 & subst_ctx z u G2 ⊢ subst_trm z u t : subst_typ z u T) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> forall G1 G2, G = G1 & z ~ S & G2 -> ok G ->
     (forall y U, binds y U G1 -> z \notin fv_typ U) -> named_path u ->
     G1 ⊢ trm_path u : subst_typ z u S ->
     forall x' bs', subst_path z u (p_sel (avar_f x) bs) = p_sel (avar_f x') bs' ->
     x'; bs'; G1 & subst_ctx z u G2 ⊢ subst_def z u d : subst_dec z u D) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> forall G1 G2, G = G1 & z ~ S & G2 -> ok G ->
     (forall y U, binds y U G1 -> z \notin fv_typ U) -> named_path u ->
     G1 ⊢ trm_path u : subst_typ z u S ->
     forall x' bs', subst_path z u (p_sel (avar_f x) bs) = p_sel (avar_f x') bs' ->
     x'; bs'; G1 & subst_ctx z u G2 ⊢ subst_defs z u ds :: subst_typ z u T) /\
  (forall G T U, G ⊢ T <: U -> forall G1 G2, G = G1 & z ~ S & G2 -> ok G ->
     (forall y U, binds y U G1 -> z \notin fv_typ U) -> named_path u ->
     G1 ⊢ trm_path u : subst_typ z u S ->
     G1 & subst_ctx z u G2 ⊢ subst_typ z u T <: subst_typ z u U).
Proof.
  intros z u S.
  assert (Hok: forall G1 G2, ok (G1 & z ~ S & G2) -> ok (G1 & subst_ctx z u G2)).
  { intros. apply ok_concat_map. apply* ok_remove. }
  apply ts_mutind; intros; subst; subst_spec; simpl in *.
  - (* ty_var *)
    destruct (binds_middle_inv b) as [Hb | [[Hn [Heq HT]] | [Hn [Hne Hb]]]].
    + assert (x <> z). { intro. subst. lets: (ok_middle_inv_r H0). apply (binds_fresh_inv Hb H). }
      case_if. constructor. apply binds_concat_right. unfold subst_ctx. apply* binds_map.
    + subst. case_if. rewrite sel_fields_nil. apply weaken_ty_trm; auto.
    + case_if. rewrite subst_fresh_typ; eauto. constructor. apply* binds_concat_left_ok.
  - (* ty_all_intro *)
    apply_fresh ty_all_intro as y. assert (y \notin L) by auto.
    assert (Hyz: y <> z) by auto.
    rewrite <- subst_open_commute_trm; auto. rewrite <- subst_open_commute_typ; auto.
    rewrite <- concat_assoc, <- subst_ctx_push. apply H; auto; try solve [rewrite concat_assoc; auto]; try solve [rewrite concat_assoc; apply* ok_push]; simpl; case_if; auto.
  - (* ty_all_elim *)
    rewrite subst_open_p_commute_typ; auto. eapply ty_all_elim; eauto.
  - (* ty_new_intro *)
    apply_fresh ty_new_intro as y. assert (y \notin L) by auto.
    assert (Hyz: y <> z) by auto.
    rewrite <- subst_open_commute_defs; auto. rewrite <- subst_open_commute_typ; auto.
    rewrite <- concat_assoc, <- subst_ctx_push. apply H; auto; try solve [rewrite concat_assoc; auto]; try solve [rewrite concat_assoc; apply* ok_push]; simpl; case_if; auto.
  - (* ty_new_elim *)
    rewrite subst_path_sel. apply ty_new_elim. auto.
  - (* ty_rcd_intro *)
    rewrite subst_path_sel in H. apply ty_rcd_intro. auto.
  - (* ty_let *)
    apply_fresh ty_let as y; eauto. assert (y \notin L) by auto.
    assert (Hyz: y <> z) by auto.
    rewrite <- subst_open_commute_trm; auto.
    rewrite <- concat_assoc, <- subst_ctx_push. apply H0; auto; try solve [rewrite concat_assoc; auto]; try solve [rewrite concat_assoc; apply* ok_push]; simpl; case_if; auto.
  - (* ty_sngl *)
    eapply ty_sngl; eauto.
  - (* ty_path_elim *)
    rewrite subst_path_sel in *. repeat rewrite subst_path_sel. eapply ty_path_elim; eauto.
  - (* ty_rec_intro *)
    apply ty_rec_intro. rewrite <- subst_open_p_commute_typ; auto.
  - (* ty_rec_elim *)
    rewrite subst_open_p_commute_typ; auto.
  - (* ty_and_intro *)
    apply ty_and_intro; auto.
  - (* ty_sub *)
    eapply ty_sub; eauto.
  - (* ty_def_typ *)
    constructor.
  - (* ty_def_all *)
    constructor. auto.
  - (* ty_def_new *)
    assert (Heq: subst_path z u (p_sel (avar_f x) (b::bs)) = p_sel (avar_f x') (b::bs')).
    { change (p_sel (avar_f x) (b::bs)) with ((p_sel (avar_f x) bs) • b). rewrite subst_path_sel.
      change (subst_path z u (p_sel (avar_f x) bs)) with (If x = z then u •• bs else p_sel (avar_f x) bs).
      rewrite H5. reflexivity. }
    pose proof (H x' (b :: bs') Heq) as H'.
    rewrite subst_open_p_commute_defs, subst_open_p_commute_typ, Heq in H'; auto.
    eapply ty_def_new with (p := p_sel (avar_f x') bs'); eauto.
    apply (tight_bounds_subst z u). auto.
  - (* ty_def_path *)
    eapply ty_def_path; eauto.
  - (* ty_defs_one *)
    constructor. eauto.
  - (* ty_defs_cons *)
    constructor; eauto. rewrite label_subst_def. apply* defs_hasnt_subst.
  - apply subtyp_top.
  - apply subtyp_bot.
  - apply subtyp_refl.
  - eapply subtyp_trans; eauto.
  - apply subtyp_and11.
  - apply subtyp_and12.
  - apply subtyp_and2; auto.
  - apply subtyp_fld; auto.
  - apply subtyp_typ; auto.
  - (* subtyp_sngl_pq *)
    eapply subtyp_sngl_pq; eauto. apply* repl_subst.
  - (* subtyp_sngl_qp *)
    eapply subtyp_sngl_qp; eauto. apply* repl_subst.
  - eapply subtyp_sel2; eauto.
  - eapply subtyp_sel1; eauto.
  - (* subtyp_all *)
    apply_fresh subtyp_all as y; eauto. assert (y \notin L) by auto.
    assert (Hyz: y <> z) by auto.
    rewrite <- !subst_open_commute_typ; auto.
    rewrite <- concat_assoc, <- subst_ctx_push. apply H0; auto; try solve [rewrite concat_assoc; auto]; try solve [rewrite concat_assoc; apply* ok_push]; simpl; case_if; auto.
Qed.

(** * Free variables of opened types *)

Lemma fv_open_path : forall z x k p,
    z \notin fv_path p -> z <> x -> z \notin fv_path (open_rec_path k x p).
Proof.
  intros z x k [[n | y] bs] H1 H2; simpl in *; auto. case_if; simpl; auto.
Qed.

Lemma fv_open_typ_dec : forall z x,
    (forall T k, z \notin fv_typ T -> z <> x -> z \notin fv_typ (open_rec_typ k x T)) /\
    (forall D k, z \notin fv_dec D -> z <> x -> z \notin fv_dec (open_rec_dec k x D)).
Proof.
  intros. apply typ_mutind; intros; simpl in *; auto;
  repeat match goal with
         | H: _ \notin _ \u _ |- _ => apply notin_union in H; destruct H
         end;
  try apply notin_union; try split; eauto using fv_open_path.
Qed.

Lemma fv_open_typ : forall z x T, z \notin fv_typ T -> z <> x -> z \notin fv_typ (open_typ x T).
Proof. intros. apply* fv_open_typ_dec. Qed.

(** * Simple forms of substitution and renaming *)

Lemma subst_ty_trm : forall G z S u t T,
    G & z ~ S ⊢ t : T -> ok (G & z ~ S) ->
    (forall y U, binds y U G -> z \notin fv_typ U) ->
    G ⊢ trm_path u : subst_typ z u S ->
    G ⊢ subst_trm z u t : subst_typ z u T.
Proof.
  intros. assert (named_path u) by (eapply typed_path_named; eauto).
  destruct (subst_rules z u S) as [Hs _].
  specialize (Hs _ _ _ H G empty). rewrite concat_empty_r in Hs.
  unfold subst_ctx in Hs. rewrite map_empty, concat_empty_r in Hs. auto.
Qed.

Lemma subst_ty_defs : forall G z S u x bs ds T x' bs',
    x; bs; G & z ~ S ⊢ ds :: T -> ok (G & z ~ S) ->
    (forall y U, binds y U G -> z \notin fv_typ U) ->
    G ⊢ trm_path u : subst_typ z u S ->
    subst_path z u (p_sel (avar_f x) bs) = p_sel (avar_f x') bs' ->
    x'; bs'; G ⊢ subst_defs z u ds :: subst_typ z u T.
Proof.
  intros. assert (named_path u) by (eapply typed_path_named; eauto).
  destruct (subst_rules z u S) as [_ [_ [Hs _]]].
  specialize (Hs _ _ _ _ _ H G empty). rewrite concat_empty_r in Hs.
  unfold subst_ctx in Hs. rewrite map_empty, concat_empty_r in Hs. auto.
Qed.

Lemma binds_fresh_cond : forall G x T z,
    z \notin fv_ctx_types G -> z \notin fv_typ T ->
    (forall y U, binds y U (G & x ~ T) -> z \notin fv_typ U).
Proof.
  intros. apply binds_push_inv in H1. destruct H1 as [[-> ->] | [_ Hb]]; auto.
  eapply fv_in_values_binds; eauto.
Qed.

Lemma rename_trm : forall L G T u U x,
    (forall z, z \notin L -> G & z ~ T ⊢ open_trm z u : U) ->
    ok G -> x # G ->
    G & x ~ T ⊢ open_trm x u : U.
Proof.
  intros. pick_fresh z. assert (z \notin L) by auto.
  assert (Hz: G & x ~ T & z ~ T ⊢ open_trm z u : U).
  { apply (proj1 weaken_rules) with (G := G & z ~ T); auto.
    all: repeat apply ok_push; auto. }
  lets Hs: (@subst_ty_trm (G & x ~ T) z T (pvar x) _ _ Hz).
  rewrite subst_intro_trm, open_var_trm, (@subst_fresh_typ z (pvar x) U), (@subst_fresh_typ z (pvar x) T) in Hs; auto.
  apply Hs; auto. all: repeat apply ok_push; auto. apply binds_fresh_cond; auto.
Qed.

Lemma rename_defs : forall L G T ds x,
    (forall z, z \notin L -> z; nil; G & z ~ open_typ z T ⊢ open_defs z ds :: open_typ z T) ->
    ok G -> x # G ->
    x; nil; G & x ~ open_typ x T ⊢ open_defs x ds :: open_typ x T.
Proof.
  intros. pick_fresh z. assert (z \notin L) by auto.
  assert (Hz: z; nil; G & x ~ open_typ x T & z ~ open_typ z T ⊢ open_defs z ds :: open_typ z T).
  { apply (proj1 (proj2 (proj2 weaken_rules))) with (G := G & z ~ open_typ z T); auto.
    all: repeat apply ok_push; auto. }
  lets Hs: (@subst_ty_defs (G & x ~ open_typ x T) z (open_typ z T) (pvar x) z nil _ _ x nil Hz).
  rewrite subst_intro_defs, open_var_defs, subst_intro_typ, open_var_typ in Hs; auto.
  apply Hs; try solve [repeat apply ok_push; auto]; try solve [apply binds_fresh_cond; auto; apply fv_open_typ; auto];
    try solve [rewrite subst_intro_typ, open_var_typ; auto]; try solve [simpl; case_if; auto].
Qed.

(** * Precise value typing and inversion lemmas *)

Inductive ty_val_p : ctx -> val -> typ -> Prop :=
| tvp_lam: forall L G T t U,
    (forall z, z \notin L -> G & z ~ T ⊢ open_trm z t : open_typ z U) ->
    ty_val_p G (λ(T) t) (∀(T) U)
| tvp_new: forall L G T ds,
    (forall z, z \notin L -> z; nil; G & z ~ open_typ z T ⊢ open_defs z ds :: open_typ z T) ->
    ty_val_p G (ν(T) ds) (μ T).

Hint Constructors ty_val_p : core.

Lemma ty_val_p_typing : forall G v T, ty_val_p G v T -> G ⊢ trm_val v : T.
Proof. intros. inversion H; subst; eauto. Qed.

Lemma ty_val_inv : forall G v T, G ⊢ trm_val v : T ->
    exists T0, ty_val_p G v T0 /\ G ⊢ T0 <: T.
Proof.
  intros. dependent induction H; eauto.
  destruct (IHty_trm _ eq_refl) as [T0 [? ?]]. eauto.
Qed.

Lemma ty_app_inv : forall G p q T, G ⊢ trm_app p q : T ->
    exists S U, G ⊢ trm_path p : ∀(S) U /\ G ⊢ trm_path q : S /\ G ⊢ open_typ_p q U <: T.
Proof.
  intros. dependent induction H; eauto 6.
  destruct (IHty_trm _ _ eq_refl) as [S0 [U0 [? [? ?]]]]. eauto 7.
Qed.

Lemma ty_let_inv : forall G t u T, G ⊢ trm_let t u : T -> ok G ->
    exists L U, G ⊢ t : U /\ forall x, x \notin L -> G & x ~ U ⊢ open_trm x u : T.
Proof.
  intros. dependent induction H; eauto.
  destruct (IHty_trm _ _ eq_refl H1) as [L [U0 [? ?]]].
  exists (L \u dom G) U0. split; auto. intros.
  apply ty_sub with T; auto. apply weaken_subtyp; auto.
Qed.

Lemma fresh_ctx_binds : forall G z y U, z \notin fv_ctx_types G -> binds y U G -> z \notin fv_typ U.
Proof. intros. apply (fv_in_values_binds (fun T => fv_typ T) H0). auto. Qed.

(* ===== Precise ===== *)

Hint Constructors precise_typing2 precise_flow : core.

(** * Record types *)

Inductive comp : typ -> typ -> Prop :=
| comp_refl: forall T, comp T T
| comp_and1: forall U T1 T2, comp U T1 -> comp U (T1 ∧ T2)
| comp_and2: forall U T1 T2, comp U T2 -> comp U (T1 ∧ T2).

Hint Constructors comp : core.

Lemma comp_and_inv : forall U1 U2 R, comp (U1 ∧ U2) R -> comp U1 R /\ comp U2 R.
Proof.
  intros. remember (U1 ∧ U2) as U. induction H; subst; auto.
  - destruct* IHcomp.
  - destruct* IHcomp.
Qed.

Lemma record_comp_shape : forall R ls U, record_typ R ls -> comp U R ->
    (exists D, U = typ_rcd D /\ record_dec D /\ label_of_dec D \in ls) \/ (exists U1 U2, U = U1 ∧ U2).
Proof.
  intros R ls U Hr. gen U. induction Hr; intros U Hc.
  - inversion Hc; subst. left. eexists; splits*. apply in_singleton_self.
  - inversion Hc; subst.
    + right. eauto.
    + destruct (IHHr _ H4) as [[D' [-> [? ?]]] | ?]; auto.
      left. eexists; splits*. rewrite in_union. auto.
    + inversion H4; subst. left. eexists; splits*. rewrite in_union. right. apply in_singleton_self.
Qed.

Lemma record_comp_rcd : forall R ls D, record_typ R ls -> comp (typ_rcd D) R ->
    record_dec D /\ label_of_dec D \in ls.
Proof.
  intros. destruct (record_comp_shape H H0) as [[D' [Heq [? ?]]] | [? [? Heq]]]; inversion Heq; subst; auto.
Qed.

Lemma record_unique : forall R ls D1 D2, record_typ R ls ->
    comp (typ_rcd D1) R -> comp (typ_rcd D2) R -> label_of_dec D1 = label_of_dec D2 -> D1 = D2.
Proof.
  intros R ls D1 D2 Hr. gen D1 D2. induction Hr; intros D1 D2 Hc1 Hc2 Hl.
  - inversion Hc1; inversion Hc2; subst; auto.
  - subst l.
    assert (HD: forall D', comp (typ_rcd D') (T ∧ typ_rcd D) -> comp (typ_rcd D') T \/ D' = D).
    { intros D' Hc. inversion Hc; subst; auto. right. match goal with H: comp _ (typ_rcd _) |- _ => inversion H; auto end. }
    destruct (HD _ Hc1) as [Hc1' | ->]; destruct (HD _ Hc2) as [Hc2' | ->]; eauto.
    all: first [ lets [_ Hin]: (record_comp_rcd Hr Hc1'); false; rewrite Hl in Hin; auto
               | lets [_ Hin]: (record_comp_rcd Hr Hc2'); false; rewrite <- Hl in Hin; auto ].
Qed.

(** ** Opening preserves record types *)

Lemma label_open_dec_p : forall k p D, label_of_dec (open_rec_dec_p k p D) = label_of_dec D.
Proof. intros. destruct D; auto. Qed.

Lemma label_open_dec : forall k x D, label_of_dec (open_rec_dec k x D) = label_of_dec D.
Proof. intros. destruct D; auto. Qed.

Lemma open_record_all : forall p,
    (forall D, record_dec D -> forall k, record_dec (open_rec_dec_p k p D)) /\
    (forall T ls, record_typ T ls -> forall k, record_typ (open_rec_typ_p k p T) ls) /\
    (forall T, inert_typ T -> forall k, inert_typ (open_rec_typ_p k p T)).
Proof.
  intros p. apply rcd_mutind; intros; simpl; eauto.
  - constructor. auto. rewrite label_open_dec_p. auto.
  - constructor; auto. rewrite label_open_dec_p. auto.
Qed.

Lemma open_record_typ : forall p T ls, record_typ T ls -> record_typ (open_typ_p p T) ls.
Proof. intros. apply* open_record_all. Qed.

Lemma open_inert_typ : forall p T, inert_typ T -> inert_typ (open_typ_p p T).
Proof. intros. apply* open_record_all. Qed.

(** ** Un-opening record types *)

Lemma unopen_record_var : forall z,
    (forall D', record_dec D' -> forall D k, D' = open_rec_dec k z D -> z \notin fv_dec D -> record_dec D) /\
    (forall T' ls, record_typ T' ls -> forall T k, T' = open_rec_typ k z T -> z \notin fv_typ T -> record_typ T ls) /\
    (forall T', inert_typ T' -> forall T k, T' = open_rec_typ k z T -> z \notin fv_typ T -> inert_typ T).
Proof.
  intros z. apply rcd_mutind; intros.
  - destruct D; simpl in H; inversion H; subst. simpl in H0.
    apply notin_union in H0. destruct H0.
    lets: (@open_fresh_inj_typ _ _ _ _ H0 H1 H4). subst. constructor.
  - destruct D; simpl in H0; inversion H0; subst. simpl in H1. constructor. eauto.
  - destruct D; simpl in H; inversion H; subst. match goal with Hx: {{ _ }} = _ ?U |- _ => destruct U; inversion Hx end. apply rd_trm_sngl.
  - destruct T; simpl in H0; inversion H0; subst. constructor; eauto.
    rewrite label_open_dec. auto.
  - destruct T0; simpl in H1; inversion H1; subst. simpl in H2.
    apply notin_union in H2. destruct H2.
    match goal with Hx: typ_rcd _ = _ ?U |- _ => destruct U; inversion Hx end; subst. constructor; eauto.
    rewrite label_open_dec. auto.
  - destruct T0; simpl in H; inversion H; subst. constructor.
  - destruct T0; simpl in H0; inversion H0; subst. simpl in H1. econstructor; eauto.
Qed.

Lemma unopen_record_p : forall p,
    (forall D', record_dec D' -> forall D k, D' = open_rec_dec_p k p D -> tight_bounds_dec D -> record_dec D) /\
    (forall T' ls, record_typ T' ls -> forall T k, T' = open_rec_typ_p k p T -> tight_bounds T -> record_typ T ls) /\
    (forall T', inert_typ T' -> forall T k, T' = open_rec_typ_p k p T -> tight_bounds T -> inert_typ T).
Proof.
  intros p. apply rcd_mutind; intros.
  - destruct D; simpl in H; inversion H; subst. simpl in H0. subst. constructor.
  - destruct D; simpl in H0; inversion H0; subst. simpl in H1. constructor. eauto.
  - destruct D; simpl in H; inversion H; subst. match goal with Hx: {{ _ }} = _ ?U |- _ => destruct U; inversion Hx end. apply rd_trm_sngl.
  - destruct T; simpl in H0; inversion H0; subst. constructor; eauto.
    rewrite label_open_dec_p. auto.
  - destruct T0; simpl in H1; inversion H1; subst. simpl in H2. destruct H2.
    match goal with Hx: typ_rcd _ = _ ?U |- _ => destruct U; inversion Hx end; subst. constructor; eauto.
    rewrite label_open_dec_p. auto.
  - destruct T0; simpl in H; inversion H; subst. constructor.
  - destruct T0; simpl in H0; inversion H0; subst. simpl in H1. econstructor; eauto.
Qed.

(** ** Typed definitions have record types *)

Definition defs_labels_ok ds ls := forall l, l \in ls -> ~ defs_hasnt ds l.

Lemma ty_defs_record_all :
  (forall G t T, G ⊢ t : T -> True) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> record_dec D /\ label_of_def d = label_of_dec D) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> exists ls, record_typ T ls /\ defs_labels_ok ds ls) /\
  (forall G T U, G ⊢ T <: U -> True).
Proof.
  apply ts_mutind; intros; auto.
  - destruct H as [ls [Hr _]]. split; auto. apply rd_trm. apply inert_typ_bnd with ls.
    apply (proj1 (proj2 (unopen_record_p (p • b)))) with (T' := open_typ_p (p • b) T) (k := 0); auto.
  - destruct H as [? ?]. exists \{label_of_dec D}. split. constructor*.
    intros l Hl. rewrite in_singleton in Hl. subst. unfold defs_hasnt. simpl.
    rewrite H0. case_if. discriminate.
  - destruct H as [ls [Hr Hls]]. destruct H0 as [Hrd Hlab]. exists (ls \u \{label_of_dec D}).
    split.
    + apply rt_cons; auto. intro Hin. apply (Hls _ Hin). rewrite <- Hlab. auto.
    + intros l Hl. unfold defs_hasnt. simpl. case_if. discriminate.
      rewrite in_union in Hl. destruct Hl as [Hl | Hl].
      * apply* Hls.
      * rewrite in_singleton in Hl. false; apply C; rewrite Hlab; auto.
Qed.

Lemma ty_def_record : forall x bs G d D, x; bs; G ⊢ d : D ->
    record_dec D /\ label_of_def d = label_of_dec D.
Proof. intros. apply* ty_defs_record_all. Qed.

Lemma ty_defs_record : forall x bs G ds T, x; bs; G ⊢ ds :: T ->
    exists ls, record_typ T ls.
Proof. intros. destruct (proj1 (proj2 (proj2 ty_defs_record_all)) _ _ _ _ _ H) as [ls [? ?]]. eauto. Qed.

Lemma ty_val_p_inert : forall G v T, ty_val_p G v T -> inert_typ T.
Proof.
  intros. inversion H; subst; auto.
  pick_fresh z. assert (z \notin L) by auto.
  destruct (ty_defs_record (H0 z H1)) as [ls Hr].
  match goal with |- inert_typ (μ ?T) => apply inert_typ_bnd with ls; apply (proj1 (proj2 (unopen_record_var z))) with (T' := open_typ z T) (k := 0); auto end.
Qed.

(** ** Definitions in typed records *)

Lemma ty_defs_comp : forall x bs G ds T D, x; bs; G ⊢ ds :: T -> comp (typ_rcd D) T ->
    exists d, defs_has ds d /\ x; bs; G ⊢ d : D.
Proof.
  intros x bs G ds T D H. induction H as [x bs G d D0 Hd | x bs G d ds D0 T Hds IH Hd Hn]; intros Hc.
  - inversion Hc; subst. exists d. split; auto. unfold defs_has. simpl. case_if. auto.
  - inversion Hc as [ | ? ? ? Hc' | ? ? ? Hc']; subst.
    + destruct (IH Hc') as [d' [Hd' Ht']]. exists d'. split; auto.
      unfold defs_has in *. simpl. case_if; auto; unfold defs_hasnt in Hn; rewrite C in Hn; rewrite Hn in Hd'; discriminate.
    + inversion Hc'; subst. exists d. split; auto. unfold defs_has. simpl. case_if. auto.
Qed.

Lemma defs_has_open_p : forall k p ds d,
    defs_has (open_rec_defs_p k p ds) d -> exists d0, defs_has ds d0 /\ d = open_rec_def_p k p d0.
Proof.
  unfold defs_has. intros. rewrite get_def_open_p in H.
  destruct (get_def (label_of_def d) ds) eqn:E; inversion H; subst.
  exists d0. split; auto. rewrite label_open_def_p in E. auto.
Qed.

Lemma defs_has_functional : forall ds a t1 t2,
    defs_has ds {a := t1} -> defs_has ds {a := t2} -> t1 = t2.
Proof.
  unfold defs_has. simpl. intros. rewrite H in H0. inversion H0. auto.
Qed.

(** * Inert contexts *)

Lemma inert_ok : forall G, inert G -> ok G.
Proof. intros. induction H; auto. Qed.

Hint Resolve inert_ok : core.

Lemma binds_inert : forall G x T, inert G -> binds x T G -> inert_typ T.
Proof.
  intros. induction H.
  - false* binds_empty_inv.
  - apply binds_push_inv in H0. destruct H0 as [[-> ->] | [_ ?]]; auto.
Qed.

(** * Precise flow *)

Lemma pf_named : forall G p T U, G ⊢! p : T ⪼ U -> named_path p.
Proof.
  intros. induction H; auto.
  - exists x (@nil trm_label). auto.
  - apply* named_sel.
Qed.

Lemma sel_field_nil_neq : forall p a y, p • a <> p_sel y nil.
Proof. intros [z bs] a y H. inversion H. Qed.
Arguments sel_field_nil_neq {p a y}.
Ltac sel_nil_contra := match goal with Hx: _ • _ = p_sel _ nil |- _ => exact (False_ind _ (sel_field_nil_neq Hx)) end.

Lemma sel_field_cons_inv : forall p a y b bs, p • a = p_sel y (b :: bs) -> p = p_sel y bs /\ a = b.
Proof. intros [z cs] a y b bs H. inversion H. auto. Qed.

Lemma pf_inv_var : forall G x T U, G ⊢! pvar x : T ⪼ U -> binds x T G.
Proof.
  intros. dependent induction H; auto.
  sel_nil_contra.
Qed.
Arguments sel_field_cons_inv {p a y b bs}.

Lemma pf_inv_fld : forall G p a T U, G ⊢! p • a : T ⪼ U ->
    exists T', G ⊢! p : T' ⪼ typ_rcd {a ⦂ T}.
Proof.
  intros. remember (p • a) as q. induction H; subst; eauto.
  - destruct p. inversion Heqq.
  - destruct p as [y bs]. destruct p0 as [y' bs']. inversion Heqq. subst. eauto.
Qed.
Arguments pf_inv_fld {G p a T U}.

Definition sngl_typ T := exists q, T = {{ q }}.

Lemma pf_inert : forall G p T U, inert G -> G ⊢! p : T ⪼ U ->
    (inert_typ T \/ sngl_typ T) /\
    (U = T \/ exists T1 ls, T = μ T1 /\ record_typ (open_typ_p p T1) ls /\ comp U (open_typ_p p T1)).
Proof.
  intros G p T U Hi H. induction H.
  - split; auto. left. eapply binds_inert; eauto.
  - destruct (IHprecise_flow Hi) as [Hin [Heq | [T1 [ls [-> [Hr Hc]]]]]].
    + subst. destruct Hin as [Hin | [q Hq]]; [inversion Hin | discriminate].
    + destruct (record_comp_rcd Hr Hc) as [Hd _]. inversion Hd; subst; split; auto.
      right. eexists; eauto.
  - destruct (IHprecise_flow Hi) as [Hin [Heq | [T1 [ls [-> [Hr Hc]]]]]].
    + subst. split; auto. destruct Hin as [Hin | [q Hq]]; try discriminate.
      inversion Hin; subst. right. do 2 eexists. splits*. apply* open_record_typ.
    + destruct (record_comp_shape Hr Hc) as [[D [? _]] | [? [? ?]]]; discriminate.
  - destruct (IHprecise_flow Hi) as [Hin [Heq | [T1 [ls [-> [Hr Hc]]]]]].
    + subst. destruct Hin as [Hin | [q Hq]]; [inversion Hin | discriminate].
    + split; auto. right. do 2 eexists. splits*. exact (proj1 (comp_and_inv Hc)).
  - destruct (IHprecise_flow Hi) as [Hin [Heq | [T1 [ls [-> [Hr Hc]]]]]].
    + subst. destruct Hin as [Hin | [q Hq]]; [inversion Hin | discriminate].
    + split; auto. right. do 2 eexists. splits*. exact (proj2 (comp_and_inv Hc)).
Qed.

Lemma pf_T_unique : forall G, inert G -> forall x bs T1 T2 U1 U2,
    G ⊢! p_sel (avar_f x) bs : T1 ⪼ U1 -> G ⊢! p_sel (avar_f x) bs : T2 ⪼ U2 -> T1 = T2.
Proof.
  intros G Hi x bs. induction bs; intros.
  - lets H1: (pf_inv_var H). lets H2: (pf_inv_var H0). exact (binds_functional H1 H2).
  - change (p_sel (avar_f x) (a :: bs)) with ((p_sel (avar_f x) bs) • a) in *.
    destruct (pf_inv_fld H) as [T1' H1]. destruct (pf_inv_fld H0) as [T2' H2].
    lets Heq: (IHbs _ _ _ _ H1 H2). subst.
    destruct (pf_inert Hi H1) as [Hin1 [Heq1 | [S1 [ls1 [-> [Hr1 Hc1]]]]]].
    + subst. destruct Hin1 as [Hin | [q Hq]]; [inversion Hin | discriminate].
    + destruct (pf_inert Hi H2) as [_ [Heq2 | [S2 [ls2 [Heq2 [Hr2 Hc2]]]]]]; try discriminate.
      inversion Heq2; subst.
      lets: (record_unique Hr1 Hc1 Hc2 eq_refl). inversion H3. auto.
Qed.

Lemma pf_T_unique' : forall G p T1 T2 U1 U2, inert G ->
    G ⊢! p : T1 ⪼ U1 -> G ⊢! p : T2 ⪼ U2 -> T1 = T2.
Proof.
  intros. destruct (pf_named H0) as [x [bs ->]]. eapply pf_T_unique; eauto.
Qed.

Lemma pf_self : forall G p T U, G ⊢! p : T ⪼ U -> G ⊢! p : T ⪼ T.
Proof. intros. induction H; try assumption; eauto using pf_bind, pf_fld. Qed.

Lemma pf_sngl_T : forall G p T q, inert G -> G ⊢! p : T ⪼ {{ q }} -> T = {{ q }}.
Proof.
  intros. destruct (pf_inert H H0) as [_ [? | [T1 [ls [-> [Hr Hc]]]]]]; auto.
  destruct (record_comp_shape Hr Hc) as [[D [? _]] | [? [? ?]]]; discriminate.
Qed.

Lemma pf_U_sngl : forall G p q U, inert G -> G ⊢! p : {{ q }} ⪼ U -> U = {{ q }}.
Proof.
  intros. destruct (pf_inert H H0) as [_ [? | [T1 [ls [? _]]]]]; auto. discriminate.
Qed.

(** * Precise typing (⊢!!) *)

Definition typed G p := exists T, G ⊢!! p : T.

Lemma pt2_named : forall G p T, G ⊢!! p : T -> named_path p.
Proof. intros. induction H; eauto using pf_named, named_sel. Qed.

Lemma typed_named : forall G p, typed G p -> named_path p.
Proof. intros G p [T H]. apply* pt2_named. Qed.

Lemma typed_prefix : forall G p a, typed G (p • a) -> typed G p.
Proof.
  intros G p a [T H]. inversion H; subst.
  - destruct (pf_inv_fld H0) as [T' H']. exists (typ_rcd {a ⦂ T0}). eauto.
  - destruct p0 as [y bs]; destruct p as [y' bs']. inversion H0. subst. eexists. eauto.
Qed.

Lemma typed_prefixes : forall G p bs, typed G (p •• bs) -> typed G p.
Proof.
  intros G p bs. induction bs; intros.
  - rewrite sel_fields_nil in H. auto.
  - rewrite sel_fields_cons in H. apply typed_prefix in H. auto.
Qed.

Lemma pt2_sngl_det : forall G, inert G -> forall x bs q U,
    G ⊢!! p_sel (avar_f x) bs : {{ q }} -> G ⊢!! p_sel (avar_f x) bs : U -> U = {{ q }}.
Proof.
  intros G Hi x bs. induction bs; intros q U H1 H2.
  - inversion H1; subst.
    + lets Hs: (pf_sngl_T Hi H). subst. inversion H2; subst.
      * lets: (pf_T_unique' Hi H H0). subst. match goal with Hf: _ ⊢! _ : {{ _ }} ⪼ ?U |- ?U = _ => exact (pf_U_sngl Hi Hf) end.
      * sel_nil_contra.
    + sel_nil_contra.
  - assert (HR: forall q' T D, G ⊢!! p_sel (avar_f x) bs : {{ q' }} ->
                          G ⊢! p_sel (avar_f x) bs : T ⪼ typ_rcd D -> False).
    { intros. assert (G ⊢!! p_sel (avar_f x) bs : typ_rcd D) by eauto.
      lets: (IHbs _ _ H H3). discriminate. }
    inversion H1; subst.
    + lets Hs: (pf_sngl_T Hi H). subst.
      change (p_sel (avar_f x) (a :: bs)) with ((p_sel (avar_f x) bs) • a) in *.
      destruct (pf_inv_fld H) as [T' H']. inversion H2; subst.
      * lets: (pf_T_unique' Hi H H0). subst. match goal with Hf: _ ⊢! _ : {{ _ }} ⪼ ?U |- ?U = _ => exact (pf_U_sngl Hi Hf) end.
      * apply sel_field_cons_inv in H0. destruct H0; subst. false. eauto.
    + apply sel_field_cons_inv in H. destruct H; subst. inversion H2; subst.
      * change (p_sel (avar_f x) (a :: bs)) with ((p_sel (avar_f x) bs) • a) in *.
        destruct (pf_inv_fld H) as [T' H']. false. eauto.
      * apply sel_field_cons_inv in H. destruct H; subst.
        match goal with Ha: G ⊢!! p_sel (avar_f x) bs : {{ ?q1 }}, Hb: G ⊢!! p_sel (avar_f x) bs : {{ ?q2 }} |- _ => lets Heq: (IHbs _ _ Ha Hb); inversion Heq; subst; auto end.
Qed.

Lemma pt2_sngl_unique : forall G p q U, inert G ->
    G ⊢!! p : {{ q }} -> G ⊢!! p : U -> U = {{ q }}.
Proof.
  intros. destruct (pt2_named H0) as [x [bs ->]]. eapply pt2_sngl_det; eauto.
Qed.

Lemma pt2_sngl_no_flow : forall G p q T D, inert G ->
    G ⊢!! p : {{ q }} -> G ⊢! p : T ⪼ typ_rcd D -> False.
Proof.
  intros. assert (G ⊢!! p : typ_rcd D) by eauto.
  lets: (pt2_sngl_unique H H0 H2). discriminate.
Qed.

(** * Precise typing (⊢!!!) *)

Inductive precise_typing3 : ctx -> path -> typ -> Prop :=
| pt3: forall G p T,
    G ⊢!! p : T ->
    G ⊢!!! p : T
| pt3_sngl_trans: forall G p q T,
    G ⊢!! p : {{ q }} ->
    G ⊢!!! q : T ->
    G ⊢!!! p : T
where "G '⊢!!!' p ':' T" := (precise_typing3 G p T).

Hint Constructors precise_typing2 precise_typing3 precise_flow : core.

Lemma pt3_trans : forall G p q T, G ⊢!!! p : {{ q }} -> G ⊢!!! q : T -> G ⊢!!! p : T.
Proof.
  intros. remember {{ q }} as Q. induction H; subst; eauto.
Qed.

Lemma pt3_typed : forall G p T, G ⊢!!! p : T -> typed G p.
Proof. intros. inversion H; subst; eexists; eauto. Qed.

Lemma pt2_fld : forall G p a T, G ⊢!! p : typ_rcd {a ⦂ T} -> G ⊢!! p • a : T.
Proof. intros. inversion H; subst. eauto. Qed.

Lemma pt3_fld : forall G p a T, G ⊢!!! p : typ_rcd {a ⦂ T} -> G ⊢!!! p • a : T.
Proof.
  intros. remember (typ_rcd {a ⦂ T}) as R. induction H; subst.
  - apply pt3. apply* pt2_fld.
  - specialize (IHprecise_typing3 eq_refl). lets [U Hu]: (pt3_typed IHprecise_typing3).
    eapply pt3_sngl_trans; eauto.
Qed.

Lemma pt3_and : forall G p T U, G ⊢!!! p : T ∧ U -> G ⊢!!! p : T /\ G ⊢!!! p : U.
Proof.
  intros. remember (T ∧ U) as R. induction H; subst.
  - inversion H; subst. split; eauto.
  - destruct* IHprecise_typing3.
Qed.

Lemma pt2_lift : forall G p r bs, G ⊢!! p : {{ r }} -> typed G (r •• bs) ->
    G ⊢!! p •• bs : {{ r •• bs }}.
Proof.
  intros G p r bs. induction bs; intros.
  - rewrite !sel_fields_nil. auto.
  - rewrite !sel_fields_cons in *. destruct H0 as [U HU].
    eapply pt2_sngl_trans; eauto. apply IHbs; auto. eapply typed_prefix. eexists; eauto.
Qed.

Lemma pt3_lift : forall G p r bs, G ⊢!!! p : {{ r }} -> typed G (r •• bs) ->
    G ⊢!!! p •• bs : {{ r •• bs }}.
Proof.
  intros. remember {{ r }} as R. induction H; subst.
  - apply pt3. apply* pt2_lift.
  - specialize (IHprecise_typing3 eq_refl H0). lets Ht: (pt3_typed IHprecise_typing3).
    eapply pt3_sngl_trans; eauto. apply* pt2_lift.
Qed.

Lemma typed_fwd_step : forall G p r bs, inert G -> G ⊢!! p : {{ r }} -> typed G r ->
    typed G (p •• bs) -> typed G (r •• bs).
Proof.
  intros G p r bs Hi. induction bs; intros.
  - rewrite sel_fields_nil. auto.
  - rewrite sel_fields_cons in *. assert (typed G (r •• bs)).
    { apply* IHbs. apply* typed_prefix. }
    lets Hl: (pt2_lift bs H H2). destruct H1 as [U HU]. inversion HU; subst.
    + destruct (pf_inv_fld H1) as [T' H']. false. exact (pt2_sngl_no_flow Hi Hl H').
    + destruct (sel_field_inj H1) as [-> ->].
      lets Heq: (pt2_sngl_unique Hi Hl H3). inversion Heq; subst. eexists; eauto.
Qed.

Lemma typed_fwd : forall G p r bs, inert G -> G ⊢!!! p : {{ r }} -> typed G r ->
    typed G (p •• bs) -> typed G (r •• bs).
Proof.
  intros G p r bs Hi H0. intros. remember {{ r }} as R. induction H0; subst.
  - applys typed_fwd_step Hi; eauto.
  - apply IHprecise_typing3; auto. applys typed_fwd_step Hi; eauto. apply* pt3_typed.
Qed.

Lemma pt3_back : forall G p r U, inert G -> G ⊢!!! p : {{ r }} -> G ⊢!!! p : U ->
    ~ sngl_typ U -> G ⊢!!! r : U.
Proof.
  intros G p r U Hi H. gen U. remember {{ r }} as R. induction H; intros; subst.
  - inversion H0; subst.
    + lets: (pt2_sngl_unique Hi H H2). subst. false. apply H1. eexists; eauto.
    + lets Heq: (pt2_sngl_unique Hi H H2). inversion Heq. subst. auto.
  - inversion H1; subst.
    + lets: (pt2_sngl_unique Hi H H3). subst. false. apply H2. eexists; eauto.
    + lets Heq: (pt2_sngl_unique Hi H H3). inversion Heq. subst. auto.
Qed.

Lemma pt3_linear : forall G p a b, inert G -> G ⊢!!! p : {{ a }} -> G ⊢!!! p : {{ b }} ->
    a = b \/ G ⊢!!! a : {{ b }} \/ G ⊢!!! b : {{ a }}.
Proof.
  intros G p a b Hi H. remember {{ a }} as A. gen b. induction H; intros; subst.
  - inversion H0; subst.
    + lets Heq: (pt2_sngl_unique Hi H H1). inversion Heq; auto.
    + lets Heq: (pt2_sngl_unique Hi H H1). inversion Heq; subst. auto.
  - inversion H1; subst.
    + lets Heq: (pt2_sngl_unique Hi H H2). inversion Heq; subst. auto.
    + lets Heq: (pt2_sngl_unique Hi H H2). inversion Heq; subst. auto.
Qed.

Lemma pt3_nonsngl_end : forall G p U1 U2, inert G -> G ⊢!!! p : U1 -> G ⊢!!! p : U2 ->
    ~ sngl_typ U1 -> ~ sngl_typ U2 ->
    exists e T0, G ⊢! e : T0 ⪼ U1 /\ G ⊢! e : T0 ⪼ U2.
Proof.
  intros G p U1 U2 Hi H. gen U2. induction H as [G p T Hp | G p q T Hp Hq IH]; intros U2 H2 Hs1 Hs2.
  - inversion H2; subst.
    + inversion Hp; subst; [ | false; apply Hs1; eexists; eauto].
      match goal with Hb: G ⊢!! _ : U2 |- _ => inversion Hb; subst; [ | false; apply Hs2; eexists; eauto] end.
      match goal with Ha: G ⊢! _ : ?T1 ⪼ T, Hb: G ⊢! _ : ?T2 ⪼ U2 |- _ =>
        lets: (pf_T_unique' Hi Ha Hb); subst; eauto end.
    + match goal with Hb: G ⊢!! _ : {{ _ }} |- _ => lets: (pt2_sngl_unique Hi Hb Hp) end.
      subst. false. apply Hs1. eexists; eauto.
  - inversion H2; subst.
    + match goal with Hb: G ⊢!! _ : U2 |- _ => lets: (pt2_sngl_unique Hi Hp Hb) end.
      subst. false. apply Hs2. eexists; eauto.
    + match goal with Hb: G ⊢!! _ : {{ ?q' }}, Hc: G ⊢!!! ?q' : U2 |- _ =>
        lets Heq: (pt2_sngl_unique Hi Hp Hb); inversion Heq; subst; auto end.
Qed.

Lemma pt3_shape : forall G p U, inert G -> G ⊢!!! p : U ->
    inert_typ U \/ sngl_typ U \/ (exists D, U = typ_rcd D /\ record_dec D) \/ (exists U1 U2, U = U1 ∧ U2).
Proof.
  intros. induction H0; auto. inversion H0; subst.
  - destruct (pf_inert H H1) as [Hin [-> | [T1 [ls [-> [Hr Hc]]]]]].
    + destruct Hin; auto.
    + destruct (record_comp_shape Hr Hc) as [[D [-> [? _]]] | [? [? ->]]]; eauto 10.
  - right. left. eexists; eauto.
Qed.

Lemma pt3_not_bot : forall G p, inert G -> G ⊢!!! p : ⊥ -> False.
Proof.
  intros. destruct (pt3_shape H H0) as [Hs | [[q Hs] | [[D [Hs _]] | [? [? Hs]]]]];
  inversion Hs.
Qed.

Lemma pt3_not_sel : forall G p q A, inert G -> G ⊢!!! p : q ↓ A -> False.
Proof.
  intros. destruct (pt3_shape H H0) as [Hs | [[r Hs] | [[D [Hs _]] | [? [? Hs]]]]];
  inversion Hs.
Qed.

Lemma pt3_typ_tight : forall G p A S T, inert G -> G ⊢!!! p : typ_rcd {A >: S <: T} -> S = T.
Proof.
  intros. destruct (pt3_shape H H0) as [Hs | [[r Hs] | [[D [Hs Hd]] | [? [? Hs]]]]];
  inversion Hs; subst. inversion Hd. auto.
Qed.

Lemma pt3_typ_unique : forall G p A S1 S2, inert G ->
    G ⊢!!! p : typ_rcd {A >: S1 <: S1} -> G ⊢!!! p : typ_rcd {A >: S2 <: S2} -> S1 = S2.
Proof.
  intros. destruct (pt3_nonsngl_end H H0 H1) as [e [T0 [H2 H3]]];
  try solve [intros [q Hq]; discriminate].
  destruct (pf_inert H H2) as [Hin [Heq1 | [T1 [ls [-> [Hr Hc1]]]]]].
  - subst. destruct Hin as [Hin | [q Hq]]; [inversion Hin | discriminate].
  - destruct (pf_inert H H3) as [_ [Heq2 | [T2 [ls2 [Heq2 [Hr2 Hc2]]]]]]; try discriminate.
    inversion Heq2; subst. lets Heq: (record_unique Hr Hc1 Hc2 eq_refl). inversion Heq. auto.
Qed.

(** * Path aliasing *)

Definition reach G p q := p = q \/ G ⊢!!! p : {{ q }}.

Definition peq G p q := exists z, typed G z /\ reach G p z /\ reach G q z.

Lemma reach_trans : forall G p q r, reach G p q -> reach G q r -> reach G p r.
Proof.
  unfold reach. intros G p q r [-> | H1] [-> | H2]; auto. right. apply* pt3_trans.
Qed.

Lemma reach_linear : forall G p a b, inert G -> reach G p a -> reach G p b ->
    reach G a b \/ reach G b a.
Proof.
  unfold reach. intros G p a b Hi [-> | H1] [-> | H2]; auto.
  destruct (pt3_linear Hi H1 H2) as [-> | [? | ?]]; auto.
Qed.

Lemma reach_typed : forall G p q, reach G p q -> typed G q -> typed G p.
Proof. intros G p q [-> | H] Ht; auto. apply* pt3_typed. Qed.

Lemma peq_typed_l : forall G p q, peq G p q -> typed G p.
Proof. intros G p q [z [Hz [H1 H2]]]. apply* reach_typed. Qed.

Lemma peq_typed_r : forall G p q, peq G p q -> typed G q.
Proof. intros G p q [z [Hz [H1 H2]]]. apply* reach_typed. Qed.

Lemma peq_sym : forall G p q, peq G p q -> peq G q p.
Proof. intros G p q [z [Hz [H1 H2]]]. exists z. auto. Qed.

Lemma peq_refl : forall G p, typed G p -> peq G p p.
Proof. intros. exists p. unfold reach. auto. Qed.

Lemma peq_step : forall G p q, G ⊢!!! p : {{ q }} -> typed G q -> peq G p q.
Proof. intros. exists q. unfold reach. auto. Qed.

Lemma peq_trans : forall G p q r, inert G -> peq G p q -> peq G q r -> peq G p r.
Proof.
  intros G p q r Hi [z1 [Hz1 [H1 H2]]] [z2 [Hz2 [H3 H4]]].
  destruct (reach_linear Hi H2 H3) as [H | H].
  - exists z2. splits*. apply* reach_trans.
  - exists z1. splits*. apply* reach_trans.
Qed.

Lemma reach_sels : forall G p z bs, inert G -> reach G p z -> typed G z ->
    typed G (p •• bs) -> typed G (z •• bs) /\ reach G (p •• bs) (z •• bs).
Proof.
  intros. destruct H0 as [-> | H0].
  - split; auto. left; auto.
  - assert (typed G (z •• bs)) by (applys typed_fwd H; eauto). split; auto. right. apply* pt3_lift.
Qed.

Lemma peq_sels : forall G p q bs, inert G -> peq G p q -> typed G (q •• bs) ->
    peq G (p •• bs) (q •• bs).
Proof.
  intros G p q bs Hi [z [Hz [H1 H2]]] Ht.
  destruct (reach_sels bs Hi H2 Hz Ht) as [Hzt Hr2].
  exists (z •• bs). splits*.
  destruct H1 as [-> | H1]. left; auto. right. apply* pt3_lift.
Qed.

Lemma peq_sel : forall G p q a, inert G -> peq G p q -> typed G (q • a) ->
    peq G (p • a) (q • a).
Proof.
  intros. rewrite !sel_field_to_fields in *. applys peq_sels H; eauto.
Qed.

Lemma peq_nonsngl : forall G p q U, inert G -> peq G p q -> G ⊢!!! q : U -> ~ sngl_typ U ->
    G ⊢!!! p : U.
Proof.
  intros G p q U Hi [z [Hz [H1 H2]]] Hq Hs.
  assert (G ⊢!!! z : U). { destruct H2 as [-> | H2]; auto. applys pt3_back Hi; eauto. }
  destruct H1 as [-> | H1]; auto. apply* pt3_trans.
Qed.

Lemma peq_named_l : forall G p q, peq G p q -> named_path p.
Proof. intros. apply typed_named with G. apply* peq_typed_l. Qed.

Lemma peq_named_r : forall G p q, peq G p q -> named_path q.
Proof. intros. apply typed_named with G. apply* peq_typed_r. Qed.

(** * Precise typing implies general typing *)

Lemma pf_general : forall G p T U, G ⊢! p : T ⪼ U -> G ⊢ trm_path p : U.
Proof.
  intros. induction H; eauto.
Qed.

Lemma pt2_general : forall G p T, G ⊢!! p : T -> G ⊢ trm_path p : T.
Proof.
  intros. induction H; eauto using pf_general.
Qed.

Lemma pt3_general : forall G p T, G ⊢!!! p : T -> G ⊢ trm_path p : T.
Proof.
  intros. induction H; eauto using pt2_general.
Qed.

Lemma typed_general : forall G p, typed G p -> exists U, G ⊢ trm_path p : U.
Proof. intros G p [T H]. eexists. apply* pt2_general. Qed.

Lemma reach_general_sub : forall G G' p z T T', reach G p z -> typed G z ->
    repl_typ p z T T' -> ok (G & G') -> G & G' ⊢ T <: T'.
Proof.
  intros. destruct H as [-> | H].
  - rewrite (repl_same H1). auto.
  - destruct (typed_general H0) as [U HU].
    eapply subtyp_sngl_pq with (U := U); [apply weaken_ty_trm; auto; apply pt3_general; eauto | apply weaken_ty_trm; auto | auto].
Qed.

Lemma reach_general_sub' : forall G G' p z T T', reach G p z -> typed G z ->
    repl_typ z p T T' -> ok (G & G') -> G & G' ⊢ T <: T'.
Proof.
  intros. destruct H as [-> | H].
  - rewrite (repl_same H1). auto.
  - destruct (typed_general H0) as [U HU].
    eapply subtyp_sngl_qp with (U := U); [apply weaken_ty_trm; auto; apply pt3_general; eauto | apply weaken_ty_trm; auto | auto].
Qed.

Lemma peq_general_sub : forall G G' p q T T', peq G p q ->
    repl_typ p q T T' -> ok (G & G') -> G & G' ⊢ T <: T'.
Proof.
  intros G G' p q T T' [z [Hz [H1 H2]]] Hr Hok.
  destruct (repl_mid z Hr) as [T'' [Hr1 Hr2]].
  apply subtyp_trans with T''.
  - applys reach_general_sub H1 Hz Hr1 Hok.
  - applys reach_general_sub' H2 Hz Hr2 Hok.
Qed.

(* ===== Invert ===== *)

Hint Constructors precise_typing2 precise_flow precise_typing3 : core.

(** * Tight subtyping *)

Inductive subtyp_t : ctx -> typ -> typ -> Prop :=
| st_top: forall G T, G ⊢# T <: ⊤
| st_bot: forall G T, G ⊢# ⊥ <: T
| st_refl: forall G T, G ⊢# T <: T
| st_trans: forall G S T U, G ⊢# S <: T -> G ⊢# T <: U -> G ⊢# S <: U
| st_and11: forall G T U, G ⊢# T ∧ U <: T
| st_and12: forall G T U, G ⊢# T ∧ U <: U
| st_and2: forall G S T U, G ⊢# S <: T -> G ⊢# S <: U -> G ⊢# S <: T ∧ U
| st_fld: forall G a T U, G ⊢# T <: U -> G ⊢# typ_rcd {a ⦂ T} <: typ_rcd {a ⦂ U}
| st_typ: forall G A S1 T1 S2 T2, G ⊢# S2 <: S1 -> G ⊢# T1 <: T2 ->
    G ⊢# typ_rcd {A >: S1 <: T1} <: typ_rcd {A >: S2 <: T2}
| st_sngl: forall G p q T T', peq G p q -> repl_typ p q T T' -> G ⊢# T <: T'
| st_sel2: forall G p A T, G ⊢!!! p : typ_rcd {A >: T <: T} -> G ⊢# T <: p ↓ A
| st_sel1: forall G p A T, G ⊢!!! p : typ_rcd {A >: T <: T} -> G ⊢# p ↓ A <: T
| st_all: forall L G S1 T1 S2 T2, G ⊢# S2 <: S1 ->
    (forall x, x \notin L -> G & x ~ S2 ⊢ open_typ x T1 <: open_typ x T2) ->
    G ⊢# ∀(S1) T1 <: ∀(S2) T2
where "G '⊢#' T '<:' U" := (subtyp_t G T U).

Hint Constructors subtyp_t : core.

Lemma peq_general_sub0 : forall G p q T T', peq G p q ->
    repl_typ p q T T' -> ok G -> G ⊢ T <: T'.
Proof.
  intros. rewrite <- (concat_empty_r G). apply* peq_general_sub. rewrite* concat_empty_r.
Qed.

Lemma tight_to_general : forall G T U, G ⊢# T <: U -> ok G -> G ⊢ T <: U.
Proof.
  intros G T U H Hok. induction H; eauto.
  - apply* peq_general_sub0.
  - eapply subtyp_sel2. apply* pt3_general.
  - eapply subtyp_sel1. apply* pt3_general.
Qed.

(** * Invertible typing *)

Inductive ty_inv (G: ctx) : path -> typ -> Prop :=
| ti_prec: forall p T, G ⊢!!! p : T -> ty_inv G p T
| ti_top: forall p T, ty_inv G p T -> ty_inv G p ⊤
| ti_and: forall p T U, ty_inv G p T -> ty_inv G p U -> ty_inv G p (T ∧ U)
| ti_fld: forall p a T U, ty_inv G p (typ_rcd {a ⦂ T}) -> G ⊢# T <: U ->
    ty_inv G p (typ_rcd {a ⦂ U})
| ti_typ: forall p A S1 T1 S2 T2, ty_inv G p (typ_rcd {A >: S1 <: T1}) ->
    G ⊢# S2 <: S1 -> G ⊢# T1 <: T2 -> ty_inv G p (typ_rcd {A >: S2 <: T2})
| ti_all: forall L p S1 T1 S2 T2, ty_inv G p (∀(S1) T1) -> G ⊢# S2 <: S1 ->
    (forall x, x \notin L -> G & x ~ S2 ⊢ open_typ x T1 <: open_typ x T2) ->
    ty_inv G p (∀(S2) T2)
| ti_sel: forall p q A T, ty_inv G p T -> G ⊢!!! q : typ_rcd {A >: T <: T} -> ty_inv G p (q ↓ A)
| ti_repl: forall p q r T T', ty_inv G p T -> peq G q r -> repl_typ q r T T' -> ty_inv G p T'
| ti_rcd: forall p a T, ty_inv G (p • a) T -> ty_inv G p (typ_rcd {a ⦂ T})
| ti_bnd: forall p T, ty_inv G p (open_typ_p p T) -> ty_inv G p (μ T).

Hint Constructors ty_inv : core.

Section Inv.

Context (G : ctx).
Context (Hi : inert G).

Lemma ti_typed : forall p T, ty_inv G p T -> typed G p.
Proof.
  intros. induction H; eauto using pt3_typed, typed_prefix.
Qed.

Lemma ti_bot : forall p, ty_inv G p ⊥ -> False.
Proof.
  intros. remember ⊥ as B. induction H; subst; try discriminate.
  - applys pt3_not_bot Hi; eauto.
  - inversion H1.
Qed.

Lemma ti_and_inv : forall p T U, ty_inv G p (T ∧ U) -> ty_inv G p T /\ ty_inv G p U.
Proof.
  intros. remember (T ∧ U) as X. gen T U. induction H; intros; subst; try discriminate.
  - destruct (pt3_and H). auto.
  - inversion HeqX. subst. auto.
  - inversion H1; subst.
    + destruct (IHty_inv _ _ eq_refl). eauto.
    + destruct (IHty_inv _ _ eq_refl). eauto.
Qed.

Lemma ti_sel_inv : forall p q A T, ty_inv G p (q ↓ A) ->
    G ⊢!!! q : typ_rcd {A >: T <: T} -> ty_inv G p T.
Proof.
  intros. remember (q ↓ A) as X. gen q. induction H; intros; subst; try discriminate.
  - false. applys pt3_not_sel Hi; eauto.
  - inversion HeqX. subst. lets: (pt3_typ_unique Hi H0 H1). subst. auto.
  - inversion H1; subst. apply* IHty_inv.
    applys peq_nonsngl Hi H2.
    + applys peq_sels Hi; eauto. apply* pt3_typed.
    + intros [? ?]. discriminate.
Qed.

Lemma ti_sub : forall S U, G ⊢# S <: U -> forall p, ty_inv G p S -> ty_inv G p U.
Proof.
  intros S U H. remember G as G' eqn:HG in H. revert HG. induction H; intros HG p0 Hp; subst; eauto.
  - false. exact (ti_bot Hp).
  - exact (proj1 (ti_and_inv Hp)).
  - exact (proj2 (ti_and_inv Hp)).
  - apply* ti_sel_inv.
Qed.

Lemma ti_fld_elim : forall p a T, ty_inv G p (typ_rcd {a ⦂ T}) -> ty_inv G (p • a) T.
Proof.
  intros. remember (typ_rcd {a ⦂ T}) as X. gen T. induction H; intros; subst; try discriminate.
  - apply ti_prec. apply* pt3_fld.
  - inversion HeqX. subst. match goal with Hs: G ⊢# _ <: _ |- _ => eapply ti_sub; [exact Hs | eauto] end.
  - inversion H1; subst. inversion H6; subst. eauto.
  - inversion HeqX. subst. auto.
Qed.

(** ** Singleton inversion *)

Lemma ti_sngl_inv : forall p q, ty_inv G p {{ q }} -> typed G q ->
    exists r, G ⊢!!! p : {{ r }} /\ (r = q \/ peq G r q).
Proof.
  intros. remember {{ q }} as X. gen q. induction H; intros; subst; try discriminate.
  - eauto.
  - inversion H1; subst.
    assert (peq G (q •• bs) (r •• bs)) by (applys peq_sels Hi; eauto).
    destruct (IHty_inv (q •• bs)) as [r' [Hr' Hor]]; auto.
    + apply* peq_typed_l.
    + exists r'. split; auto. right. destruct Hor as [-> | ?]; auto. applys peq_trans Hi; eauto.
Qed.

Lemma ti_sngl_peq : forall p q, ty_inv G p {{ q }} -> typed G q -> peq G p q.
Proof.
  intros. destruct (ti_sngl_inv H H0) as [r [Hr [-> | Hp]]].
  - apply* peq_step.
  - applys peq_trans Hi; eauto. apply* peq_step. apply* peq_typed_l.
Qed.

(** ** Closure under replacement in opened types *)

Inductive rstar : typ -> typ -> Prop :=
| rs_refl: forall T, rstar T T
| rs_step: forall q r T1 T2 T3, peq G q r -> repl_typ q r T1 T2 -> rstar T2 T3 -> rstar T1 T3.

Hint Constructors rstar : core.

Lemma rstar_trans : forall T1 T2 T3, rstar T1 T2 -> rstar T2 T3 -> rstar T1 T3.
Proof. intros. induction H; eauto. Qed.

Lemma ti_rstar : forall p T T', rstar T T' -> ty_inv G p T -> ty_inv G p T'.
Proof. intros. induction H; eauto. Qed.

Ltac rstar_cong C :=
  intros; match goal with H: rstar _ _ |- _ => induction H end; [apply rs_refl | eapply rs_step; [eassumption | apply C; eassumption | eassumption]].

Lemma rstar_and1 : forall T1 T2 U, rstar T1 T2 -> rstar (T1 ∧ U) (T2 ∧ U).
Proof. rstar_cong rand1. Qed.
Lemma rstar_and2 : forall T1 T2 U, rstar T1 T2 -> rstar (U ∧ T1) (U ∧ T2).
Proof. rstar_cong rand2. Qed.
Lemma rstar_bnd : forall T1 T2, rstar T1 T2 -> rstar (μ T1) (μ T2).
Proof. rstar_cong rbnd. Qed.
Lemma rstar_all1 : forall T1 T2 U, rstar T1 T2 -> rstar (∀(T1) U) (∀(T2) U).
Proof. rstar_cong rall1. Qed.
Lemma rstar_all2 : forall T1 T2 U, rstar T1 T2 -> rstar (∀(U) T1) (∀(U) T2).
Proof. rstar_cong rall2. Qed.
Lemma rstar_trm : forall a T1 T2, rstar T1 T2 -> rstar (typ_rcd {a ⦂ T1}) (typ_rcd {a ⦂ T2}).
Proof.
  intros. induction H; auto. eapply rs_step; eauto.
Qed.
Lemma rstar_typ1 : forall A T1 T2 U, rstar T1 T2 ->
    rstar (typ_rcd {A >: T1 <: U}) (typ_rcd {A >: T2 <: U}).
Proof.
  intros. induction H; auto. eapply rs_step; eauto.
Qed.
Lemma rstar_typ2 : forall A T1 T2 U, rstar T1 T2 ->
    rstar (typ_rcd {A >: U <: T1}) (typ_rcd {A >: U <: T2}).
Proof.
  intros. induction H; auto. eapply rs_step; eauto.
Qed.

Lemma open_path_cases : forall k q r p,
    open_rec_path_p k q p = open_rec_path_p k r p \/
    exists bs, open_rec_path_p k q p = q •• bs /\ open_rec_path_p k r p = r •• bs.
Proof.
  intros k [a cs] [b ds] [[n | x] bs]; simpl; auto.
  case_if; auto. right. exists bs. auto.
Qed.

Lemma rstar_open : forall q r, peq G q r ->
    (forall T k, rstar (open_rec_typ_p k q T) (open_rec_typ_p k r T)) /\
    (forall D k, rstar (typ_rcd (open_rec_dec_p k q D)) (typ_rcd (open_rec_dec_p k r D))).
Proof.
  intros q r Hp. apply typ_mutind; intros; simpl; auto.
  - eapply rstar_trans. apply rstar_and1. eauto. apply rstar_and2. eauto.
  - destruct (open_path_cases k q r p) as [-> | [bs [-> ->]]]; auto. eauto.
  - apply* rstar_bnd.
  - eapply rstar_trans. apply rstar_all1. eauto. apply rstar_all2. eauto.
  - destruct (open_path_cases k q r p) as [-> | [bs [-> ->]]]; auto. eauto.
  - eapply rstar_trans. apply rstar_typ1. eauto. apply rstar_typ2. eauto.
  - apply* rstar_trm.
Qed.

Lemma ti_open_peq : forall p q r T, peq G q r ->
    ty_inv G p (open_typ_p q T) -> ty_inv G p (open_typ_p r T).
Proof.
  intros. apply ti_rstar with (open_typ_p q T); auto. apply (proj1 (rstar_open H)).
Qed.

(** ** Singleton transitivity *)

Lemma ti_path_elim : forall p q a, ty_inv G p {{ q }} -> typed G (q • a) ->
    ty_inv G (p • a) {{ q • a }}.
Proof.
  intros. assert (typed G q) by apply* typed_prefix.
  destruct (ti_sngl_inv H H1) as [r [Hr Hor]].
  assert (typed G (r • a)).
  { destruct Hor as [-> | Hp]; auto. apply peq_typed_l with (q • a). applys peq_sel Hi; eauto. }
  assert (G ⊢!!! p • a : {{ r • a }}).
  { rewrite !sel_field_to_fields in *. apply* pt3_lift. }
  destruct Hor as [-> | Hp]; auto.
  apply ti_repl with (q := r • a) (r := q • a) (T := {{ r • a }}); auto.
  - applys peq_sel Hi; eauto.
  - apply repl_sngl_self.
Qed.

Lemma ti_sngl_trans : forall q T, ty_inv G q T -> forall p, ty_inv G p {{ q }} -> ty_inv G p T.
Proof.
  intros q T H. induction H; intros p0 Hp0; eauto.
  - (* precise *)
    assert (Htq: typed G p) by apply* pt3_typed.
    destruct (ti_sngl_inv Hp0 Htq) as [r [Hr [-> | Hpr]]].
    + apply ti_prec. apply* pt3_trans.
    + destruct (classic (sngl_typ T)) as [[t ->] | Hns].
      * destruct Hpr as [z [Hz [Hrz Hpz]]].
        assert (Hpt: reach G p t) by (right; auto).
        destruct (reach_linear Hi Hpz Hpt) as [Hzt | Htz].
        -- apply ti_prec. assert (reach G r t) by apply* reach_trans.
           destruct H0 as [-> | ?]; auto. apply* pt3_trans.
        -- destruct Htz as [-> | Htz].
           ++ apply ti_prec. destruct Hrz as [-> | ?]; auto. apply* pt3_trans.
           ++ assert (Hzr: G ⊢!!! p0 : {{ z }}).
              { destruct Hrz as [-> | ?]; auto. apply* pt3_trans. }
              apply ti_repl with (q := z) (r := t) (T := {{ z }}); auto.
              ** apply peq_sym. apply* peq_step.
              ** apply repl_sngl_self.
      * apply ti_prec. apply* pt3_trans. applys peq_nonsngl Hi Hpr H Hns.
  - (* rcd *)
    apply ti_rcd. apply IHty_inv. apply* ti_path_elim. apply* ti_typed.
  - (* bnd *)
    apply ti_bnd. assert (peq G p p0).
    { apply peq_sym. apply* ti_sngl_peq. apply* ti_typed. }
    apply* ti_open_peq.
Qed.

Lemma pt3_bnd : forall p T, G ⊢!!! p : μ T -> ty_inv G p (open_typ_p p T).
Proof.
  intros p T H. remember G as G' eqn:HG in H. remember (μ T) as X. revert HG HeqX.
  induction H; intros HG HX; subst.
  - inversion H; subst. eauto.
  - specialize (IHprecise_typing3 eq_refl eq_refl).
    assert (ty_inv G p (open_typ_p q T)) by (apply ti_sngl_trans with q; eauto).
    apply ti_open_peq with q; auto.
    apply peq_sym. apply peq_step; auto. apply pt3_typed with (μ T); auto.
Qed.

Lemma ti_bnd_elim : forall p T, ty_inv G p (μ T) -> ty_inv G p (open_typ_p p T).
Proof.
  intros. remember (μ T) as X. gen T. induction H; intros; subst; try discriminate.
  - apply* pt3_bnd.
  - inversion H1; subst. specialize (IHty_inv _ eq_refl). eapply ti_repl; eauto.
    apply* repl_open_p. apply* peq_named_l. apply* peq_named_r.
  - inversion HeqX. subst. auto.
Qed.

(** ** Inversion for type members and functions *)

Lemma ti_typ_inv : forall p A S U, ty_inv G p (typ_rcd {A >: S <: U}) ->
    exists T, G ⊢!!! p : typ_rcd {A >: T <: T} /\ G ⊢# S <: T /\ G ⊢# T <: U.
Proof.
  intros. remember (typ_rcd {A >: S <: U}) as X. gen S U.
  induction H; intros; subst; try discriminate.
  - lets: (pt3_typ_tight Hi H). subst. eauto.
  - inversion HeqX. subst. destruct (IHty_inv _ _ eq_refl) as [T' [? [? ?]]]. exists T'. split; auto. split; eapply st_trans; eauto.
  - inversion H1; subst. inversion H6; subst.
    + destruct (IHty_inv _ _ eq_refl) as [T' [? [? ?]]]. exists T'. split; auto. split; auto.
      apply st_trans with T1; auto. apply st_sngl with r q; [apply peq_sym; auto | apply repl_swap; auto].
    + destruct (IHty_inv _ _ eq_refl) as [T' [? [? ?]]]. exists T'. splits*.
Qed.

Lemma ti_all_inv : forall p S T, ty_inv G p (∀(S) T) ->
    exists L S' T', G ⊢!!! p : ∀(S') T' /\ G ⊢ S <: S' /\
               (forall y, y \notin L -> G & y ~ S ⊢ open_typ y T' <: open_typ y T).
Proof.
  intros. remember (∀(S) T) as X. gen S T.
  induction H; intros; subst; try discriminate.
  - match goal with Hp: G ⊢!!! _ : ∀(?S) ?T |- _ => exists (dom G) S T; splits; auto end.
  - inversion HeqX. subst. destruct (IHty_inv _ _ eq_refl) as [L' [S' [T' [Hp [Hs Hb]]]]].
    match goal with Hst: G ⊢# _ <: _, Hbody: forall x, x \notin ?L0 -> _ |- _ =>
      exists (L0 \u L' \u dom G) S' T'; splits; auto;
      [ apply subtyp_trans with S1; auto; apply* tight_to_general
      | intros y Hy; apply subtyp_trans with (open_typ y T1);
        [ apply narrow_subtyping with S1; auto; apply* tight_to_general | apply Hbody; auto ] ]
    end.
  - match goal with Hr: repl_typ _ _ _ (∀(_) _) |- _ => inversion Hr; subst end.
    + destruct (IHty_inv _ _ eq_refl) as [L' [S' [T' [Hp [Hs Hb]]]]].
      assert (G ⊢ S <: T1). { match goal with Hp: peq G ?q ?r, Hr: repl_typ ?q ?r T1 S |- _ => apply peq_general_sub0 with r q; [apply peq_sym; exact Hp | apply repl_swap; exact Hr | auto] end. }
      exists (L' \u dom G) S' T'. splits; auto. apply subtyp_trans with T1; auto.
      intros. apply narrow_subtyping with T1; auto.
    + destruct (IHty_inv _ _ eq_refl) as [L' [S' [T' [Hp [Hs Hb]]]]].
      exists (L' \u dom G) S' T'. splits; auto. intros.
      apply subtyp_trans with (open_typ y T1); auto. apply* peq_general_sub.
      apply* repl_open_var. apply* peq_named_l. apply* peq_named_r.
Qed.

End Inv.

(** * General to tight *)

Lemma general_to_tight_all :
  (forall G t T, G ⊢ t : T -> inert G -> forall p, t = trm_path p -> ty_inv G p T) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> True) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> True) /\
  (forall G T U, G ⊢ T <: U -> inert G -> G ⊢# T <: U).
Proof.
  apply ts_mutind; intros; auto; try discriminate;
  try match goal with H: trm_path _ = trm_path ?b |- _ => inversion H; subst b end;
  try match goal with Hi: inert _ |- _ =>
    repeat match goal with
    | H: inert _ -> forall p, trm_path _ = trm_path p -> _ |- _ => specialize (H Hi _ eq_refl)
    | H: inert _ -> _ ⊢# _ <: _ |- _ => specialize (H Hi)
    end end.
  - apply ti_prec. apply pt3. eapply pt2. apply pf_bind; auto.
  - eapply ti_fld_elim; eauto.
  - apply ti_rcd; auto.
  - eapply ti_sngl_trans; eauto.
  - eapply ti_path_elim; eauto. eapply ti_typed; eauto.
  - apply ti_bnd; auto.
  - eapply ti_bnd_elim; eauto.
  - eapply ti_sub; eauto.
  - eapply st_trans; eauto.
  - eapply st_sngl; eauto. eapply ti_sngl_peq; eauto. eapply ti_typed; eauto.
  - match goal with Hr: repl_typ ?a ?b _ _ |- _ => apply st_sngl with a b; auto end.
    apply peq_sym. eapply ti_sngl_peq; eauto. eapply ti_typed; eauto.
  - match goal with Hi: inert _, H: ty_inv _ _ (typ_rcd {_ >: _ <: _}) |- _ =>
      destruct (ti_typ_inv Hi H) as [T' [? [? ?]]] end. eapply st_trans; eauto.
  - match goal with Hi: inert _, H: ty_inv _ _ (typ_rcd {_ >: _ <: _}) |- _ =>
      destruct (ti_typ_inv Hi H) as [T' [? [? ?]]] end. eapply st_trans; [eapply st_sel1; eauto | auto].
  - apply_fresh st_all as z; auto.
Qed.

Lemma general_to_inv : forall G p T, inert G -> G ⊢ trm_path p : T -> ty_inv G p T.
Proof. intros. apply* general_to_tight_all. Qed.

Lemma general_to_tight : forall G T U, inert G -> G ⊢ T <: U -> G ⊢# T <: U.
Proof. intros. apply* general_to_tight_all. Qed.

Lemma general_typed : forall G p T, inert G -> G ⊢ trm_path p : T -> typed G p.
Proof. intros. apply ti_typed with T. apply* general_to_inv. Qed.

Lemma general_all_inv : forall G p S T, inert G -> G ⊢ trm_path p : ∀(S) T ->
    exists L S' T', G ⊢!!! p : ∀(S') T' /\ G ⊢ S <: S' /\
               (forall y, y \notin L -> G & y ~ S ⊢ open_typ y T' <: open_typ y T).
Proof. intros. apply* ti_all_inv. apply* general_to_inv. Qed.

(** * Invertible typing for values *)

Inductive ty_vinv (G: ctx) : val -> typ -> Prop :=
| tv_prec: forall v T, ty_val_p G v T -> ty_vinv G v T
| tv_top: forall v T, ty_vinv G v T -> ty_vinv G v ⊤
| tv_and: forall v T U, ty_vinv G v T -> ty_vinv G v U -> ty_vinv G v (T ∧ U)
| tv_all: forall L v S1 T1 S2 T2, ty_vinv G v (∀(S1) T1) -> G ⊢# S2 <: S1 ->
    (forall x, x \notin L -> G & x ~ S2 ⊢ open_typ x T1 <: open_typ x T2) ->
    ty_vinv G v (∀(S2) T2)
| tv_sel: forall v q A T, ty_vinv G v T -> G ⊢!!! q : typ_rcd {A >: T <: T} -> ty_vinv G v (q ↓ A)
| tv_repl: forall v q r T T', ty_vinv G v T -> peq G q r -> repl_typ q r T T' -> ty_vinv G v T'.

Hint Constructors ty_vinv : core.

Section VInv.

Context (G : ctx).
Context (Hi : inert G).

Lemma tv_bot : forall v, ty_vinv G v ⊥ -> False.
Proof.
  intros. remember ⊥ as B. induction H; subst; try discriminate.
  - inversion H.
  - inversion H1.
Qed.

Lemma tv_rcd : forall v D, ty_vinv G v (typ_rcd D) -> False.
Proof.
  intros. remember (typ_rcd D) as B. gen D. induction H; intros; subst; try discriminate.
  - inversion H.
  - inversion H1; subst. eauto.
Qed.

Lemma tv_and_inv : forall v T U, ty_vinv G v (T ∧ U) -> ty_vinv G v T /\ ty_vinv G v U.
Proof.
  intros. remember (T ∧ U) as X. gen T U. induction H; intros; subst; try discriminate.
  - inversion H.
  - inversion HeqX. subst. auto.
  - inversion H1; subst.
    + destruct (IHty_vinv _ _ eq_refl). eauto.
    + destruct (IHty_vinv _ _ eq_refl). eauto.
Qed.

Lemma tv_sel_inv : forall v q A T, ty_vinv G v (q ↓ A) ->
    G ⊢!!! q : typ_rcd {A >: T <: T} -> ty_vinv G v T.
Proof.
  intros. remember (q ↓ A) as X. gen q. induction H; intros; subst; try discriminate.
  - inversion H.
  - inversion HeqX. subst. lets: (pt3_typ_unique Hi H0 H1). subst. auto.
  - inversion H1; subst. apply* IHty_vinv.
    applys peq_nonsngl Hi H2.
    + applys peq_sels Hi; eauto. apply* pt3_typed.
    + intros [? ?]. discriminate.
Qed.

Lemma tv_sub : forall S U, G ⊢# S <: U -> forall v, ty_vinv G v S -> ty_vinv G v U.
Proof.
  intros S U H. remember G as G' eqn:HG in H. revert HG. induction H; intros HG v Hv; subst; eauto.
  - false. exact (tv_bot Hv).
  - exact (proj1 (tv_and_inv Hv)).
  - exact (proj2 (tv_and_inv Hv)).
  - false. exact (tv_rcd Hv).
  - false. exact (tv_rcd Hv).
  - eapply tv_sel_inv; eauto.
Qed.

Lemma tv_lambda_inv : forall v S T, ty_vinv G v (∀(S) T) ->
    exists L S0 t, v = λ(S0) t /\ G ⊢ S <: S0 /\
              (forall y, y \notin L -> G & y ~ S ⊢ open_trm y t : open_typ y T).
Proof.
  intros. remember (∀(S) T) as X. gen S T.
  induction H; intros; subst; try discriminate.
  - match goal with Hv: ty_val_p _ _ _ |- _ => inversion Hv; subst end.
    match goal with Hb: forall z : var, z \notin ?L -> _ |- exists _ _ _, λ(?S) ?t = _ /\ _ => exists L S t; splits; auto end.
  - inversion HeqX. subst. destruct (IHty_vinv _ _ eq_refl) as [L' [S0 [t [-> [Hs Hb]]]]].
    match goal with Hst: G ⊢# _ <: _, Hbody: forall x, x \notin ?L0 -> _ |- _ =>
      exists (L0 \u L' \u dom G) S0 t; splits; auto;
      [ apply subtyp_trans with S1; auto; apply* tight_to_general
      | intros y Hy; apply ty_sub with (open_typ y T1);
        [ apply narrow_typing with S1; auto; apply* tight_to_general | apply Hbody; auto ] ]
    end.
  - match goal with Hr: repl_typ _ _ _ (∀(_) _) |- _ => inversion Hr; subst end.
    + destruct (IHty_vinv _ _ eq_refl) as [L' [S0 [t [-> [Hs Hb]]]]].
      assert (G ⊢ S <: T1). { match goal with Hp: peq G ?q ?r, Hr: repl_typ ?q ?r T1 S |- _ => apply peq_general_sub0 with r q; [apply peq_sym; exact Hp | apply repl_swap; exact Hr | auto] end. }
      exists (L' \u dom G) S0 t. splits; auto. apply subtyp_trans with T1; auto.
      intros. apply narrow_typing with T1; auto.
    + destruct (IHty_vinv _ _ eq_refl) as [L' [S0 [t [-> [Hs Hb]]]]].
      exists (L' \u dom G) S0 t. splits; auto. intros.
      apply ty_sub with (open_typ y T1); auto. apply* peq_general_sub.
      apply* repl_open_var. apply* peq_named_l. apply* peq_named_r.
Qed.

End VInv.

Lemma general_to_vinv : forall G v T, inert G -> G ⊢ trm_val v : T -> ty_vinv G v T.
Proof.
  intros. dependent induction H0; eauto.
  apply tv_sub with T; auto. apply* general_to_tight.
Qed.

Lemma general_lambda_inv : forall G v S T, inert G -> G ⊢ trm_val v : ∀(S) T ->
    exists L S0 t, v = λ(S0) t /\ G ⊢ S <: S0 /\
              (forall y, y \notin L -> G & y ~ S ⊢ open_trm y t : open_typ y T).
Proof. intros. apply* tv_lambda_inv. apply* general_to_vinv. Qed.

(* ===== Canonical ===== *)

Hint Constructors precise_typing2 precise_flow precise_typing3 : core.

(** * Store typing invariant *)

Inductive wt_store : ctx -> sta -> Prop :=
| wts_empty : wt_store empty empty
| wts_push : forall G γ x T v,
    wt_store G γ -> x # G -> x # γ -> ty_val_p G v T ->
    wt_store (G & x ~ T) (γ & x ~ v).

Hint Constructors wt_store : core.

Lemma wt_store_dom : forall G γ, wt_store G γ -> dom G = dom γ.
Proof.
  intros. induction H. rewrite !dom_empty; auto. rewrite !dom_push. rewrite* IHwt_store.
Qed.

Lemma wt_store_ok : forall G γ, wt_store G γ -> ok G.
Proof. intros. induction H; auto. Qed.

Lemma wt_store_inert : forall G γ, wt_store G γ -> inert G.
Proof.
  intros. induction H; auto. constructor; auto. apply* ty_val_p_inert.
Qed.

Lemma wt_store_well_typed : forall G γ, wt_store G γ -> γ ⫶ G.
Proof.
  intros. induction H; constructor; auto. apply* ty_val_p_typing.
Qed.

Definition val_info G x T v :=
  (exists S U, T = ∀(S) U /\ G ⊢ trm_val v : T) \/
  (exists T' ds, T = μ T' /\ v = ν(T') ds /\
            x; nil; G ⊢ open_defs_p (pvar x) ds :: open_typ_p (pvar x) T').

Lemma wt_store_binds : forall G γ x T, wt_store G γ -> binds x T G ->
    exists v, binds x v γ /\ val_info G x T v.
Proof.
  intros G γ x T H. gen x T. induction H; intros y U Hb.
  - false* binds_empty_inv.
  - assert (Hok: ok (G & x ~ T)) by (apply ok_push; auto; apply* wt_store_ok).
    apply binds_push_inv in Hb. destruct Hb as [[-> ->] | [Hne Hb]].
    + exists v. split; auto. inversion H2; subst.
      * left. do 2 eexists. split; eauto. apply weaken_ty_trm; auto. apply* ty_val_p_typing.
      * right. do 2 eexists. splits; eauto.
        rewrite open_var_defs, open_var_typ.
        apply narrow_ty_defs_var with (open_typ x T0).
        -- apply* rename_defs; apply* wt_store_ok.
        -- apply ok_push; auto.
        -- rewrite <- open_var_typ. apply ty_rec_elim. auto.
    + destruct (IHwt_store _ _ Hb) as [v' [Hv Hi]]. exists v'. split; auto.
      destruct Hi as [[S [U' [-> Ht]]] | [T' [ds [-> [-> Ht]]]]].
      * left. do 2 eexists. split; eauto. apply weaken_ty_trm; auto.
      * right. do 2 eexists. splits; eauto. apply weaken_ty_defs; auto.
Qed.

(** * Lookup *)

Lemma lookup_defv_inv : forall γ v r, lookup_step γ (defv v) r -> False.
Proof. intros. inversion H. Qed.

Lemma star_lookup_trans : forall γ a b c,
    star (lookup_step γ) a b -> star (lookup_step γ) b c -> star (lookup_step γ) a c.
Proof.
  intros. induction H; auto. eapply star_step; eauto.
Qed.

Lemma lookup_lift : forall γ r1 r2, star (lookup_step γ) r1 r2 ->
    forall p q a, r1 = defp p -> r2 = defp q -> star (lookup_step γ) (defp (p • a)) (defp (q • a)).
Proof.
  intros γ r1 r2 H. induction H; intros p q a' H1 H2; subst.
  - inversion H2; subst. apply star_refl.
  - destruct b as [p' | v].
    + eapply star_step. apply lookup_sel_p. eauto. apply* IHstar.
    + inversion H0; subst. inversion H1.
Qed.

Lemma lookup_det : forall γ r r1 r2, lookup_step γ r r1 -> lookup_step γ r r2 -> r1 = r2.
Proof.
  intros γ r r1 r2 H. gen r2. induction H; intros r2 H2; inversion H2; subst;
  try match goal with Hx: _ • _ = p_sel _ nil |- _ => destruct (sel_field_nil_neq Hx) end;
  try match goal with Hx: p_sel _ nil = _ • _ |- _ => symmetry in Hx; destruct (sel_field_nil_neq Hx) end;
  try match goal with Hx: _ • _ = _ • _ |- _ => destruct (sel_field_inj Hx) as [? ?]; subst end.
  all: try solve [f_equal; eapply binds_functional; eassumption].
  all: match goal with IH: forall r2, lookup_step _ (defp ?p) r2 -> _ = r2, Hl: lookup_step _ (defp ?p) _ |- _ =>
         specialize (IH _ Hl); inversion IH; subst;
         solve [auto | f_equal; eapply defs_has_functional; eassumption] end.
Qed.

Lemma lookup_star_val_unique : forall γ r v1 v2,
    star (lookup_step γ) r (defv v1) -> star (lookup_step γ) r (defv v2) -> v1 = v2.
Proof.
  intros γ r v1 v2 H. remember (defv v1) as R. gen v2. induction H; intros; subst.
  - inversion H; subst; auto. false. eapply lookup_defv_inv; eauto.
  - inversion H1; subst.
    + false. eapply lookup_defv_inv; eauto.
    + lets: (lookup_det H H2). subst. auto.
Qed.

(** * Canonical forms *)

Lemma ty_def_trm_inv : forall x bs G a r a' U, x; bs; G ⊢ {a := r} : {a' ⦂ U} ->
  a = a' /\
  ((exists S V v, U = ∀(S) V /\ r = defv v /\ G ⊢ trm_val v : U) \/
   (exists T ds, U = μ T /\ r = defv (ν(T) ds) /\
      x; (a :: bs); G ⊢ open_defs_p (p_sel (avar_f x) bs) • a ds :: open_typ_p (p_sel (avar_f x) bs) • a T) \/
   (exists q V, U = {{ q }} /\ r = defp q /\ G ⊢ trm_path q : V)).
Proof.
  intros. inversion H; subst; split; auto.
  - left. eauto 6.
  - right. left. eauto 6.
  - right. right. eauto.
Qed.

Definition rhs_ok G p T r :=
  (exists S U v, T = ∀(S) U /\ r = defv v /\ G ⊢ trm_val v : T) \/
  (exists T' ds x bs, T = μ T' /\ r = defv (ν(T') ds) /\ p = p_sel (avar_f x) bs /\
                 x; bs; G ⊢ open_defs_p p ds :: open_typ_p p T') \/
  (exists q U, T = {{ q }} /\ r = defp q /\ G ⊢ trm_path q : U).

Lemma cf_flow : forall G γ p T U, wt_store G γ -> G ⊢! p : T ⪼ U ->
    exists r, γ ⟦ p ⤳ r ⟧ /\ rhs_ok G p T r.
Proof.
  intros G γ p T U Hs H. assert (Hi: inert G) by apply* wt_store_inert.
  induction H; auto.
  - destruct (wt_store_binds Hs H0) as [v [Hb Hv]]. exists (defv v). split. constructor*.
    destruct Hv as [[S [U' [-> Ht]]] | [T' [ds [-> [-> Ht]]]]].
    + left. eauto 6.
    + right. left. do 4 eexists. splits*.
  - destruct (IHprecise_flow Hs Hi) as [r [Hl Hr]].
    destruct (pf_inert Hi H) as [Hin [Heq | [T1 [ls [-> [Hrec Hc]]]]]].
    + subst. destruct Hin as [Hin | [q Hq]]; [inversion Hin | discriminate].
    + destruct Hr as [[S [U' [v [Heq _]]]] | [[T' [ds [x [bs [Heq [-> [-> Hds]]]]]]] | [q [U' [Heq _]]]]];
        try discriminate.
      inversion Heq; subst.
      destruct (ty_defs_comp Hds Hc) as [d [Hd Htd]].
      destruct (defs_has_open_p _ _ _ Hd) as [d0 [Hd0 ->]].
      destruct d0 as [A0 T0 | a0 t0]; simpl in Htd.
      { inversion Htd. }
      destruct (ty_def_trm_inv Htd) as [-> Hcases].
      exists (open_defrhs_p (p_sel (avar_f x) bs) t0). split.
      { eapply lookup_sel_v; eauto. }
      unfold open_defrhs_p. unfold rhs_ok.
      destruct Hcases as [[S [V [v [-> [-> Ht]]]]] | [[T2 [ds2 [-> [-> Ht]]]] | [q [V [-> [-> Ht]]]]]].
      * left. eauto 6.
      * right. left. do 4 eexists. splits; eauto. auto.
      * right. right. eauto.
Qed.

Lemma cf_sngl : forall G γ p q, wt_store G γ -> G ⊢!! p : {{ q }} ->
    star (lookup_step γ) (defp p) (defp q).
Proof.
  intros G γ p q Hs H. assert (Hi: inert G) by apply* wt_store_inert.
  remember {{ q }} as Q. gen q. induction H; intros; subst.
  - lets: (pf_sngl_T Hi H). subst. destruct (cf_flow Hs H) as [r [Hl Hr]].
    destruct Hr as [[S [U' [v [Heq _]]]] | [[T' [ds [x [bs [Heq _]]]]] | [q' [U' [Heq [-> _]]]]]];
      inversion Heq; subst.
    eapply star_step; eauto. apply star_refl.
  - inversion HeqQ; subst. eapply lookup_lift; eauto.
Qed.

Lemma cf_lambda : forall G γ p S T, wt_store G γ -> G ⊢!!! p : ∀(S) T ->
    exists v, star (lookup_step γ) (defp p) (defv v) /\ G ⊢ trm_val v : ∀(S) T.
Proof.
  intros G γ p S T Hs H. assert (Hi: inert G) by apply* wt_store_inert.
  remember (∀(S) T) as X. induction H; subst.
  - inversion H; subst.
    destruct (pf_inert Hi H0) as [_ [Heq | [T1 [ls [-> [Hrec Hc]]]]]].
    + subst. destruct (cf_flow Hs H0) as [r [Hl Hr]].
      destruct Hr as [[S' [U' [v [Heq [-> Ht]]]]] | [[T' [ds [x [bs [Heq _]]]]] | [q' [U' [Heq _]]]]];
        inversion Heq; subst.
      exists v. split; auto. eapply star_step; eauto. apply star_refl.
    + destruct (record_comp_shape Hrec Hc) as [[D [? _]] | [? [? ?]]]; discriminate.
  - destruct (IHprecise_typing3 Hs eq_refl Hi) as [v [Hl Ht]]. exists v. split; auto.
    eapply star_lookup_trans; eauto. eapply cf_sngl; eauto.
Qed.

Lemma canonical_lambda : forall G γ p S T, wt_store G γ -> G ⊢ trm_path p : ∀(S) T ->
    exists L S' t, star (lookup_step γ) (defp p) (defv (λ(S') t)) /\ G ⊢ S <: S' /\
              (forall y, y \notin L -> G & y ~ S ⊢ open_trm y t : open_typ y T).
Proof.
  intros. assert (Hi: inert G) by apply* wt_store_inert.
  destruct (general_all_inv Hi H0) as [L1 [S1 [T1 [Hp [Hs Hb]]]]].
  destruct (cf_lambda H Hp) as [v [Hl Hv]].
  destruct (general_lambda_inv Hi Hv) as [L2 [S0 [t [-> [Hs' Hb']]]]].
  exists (L1 \u L2 \u dom G) S0 t. splits; auto.
  - apply subtyp_trans with S1; auto.
  - intros y Hy. apply ty_sub with (open_typ y T1); auto.
    apply narrow_typing with S1; auto.
Qed.

(** * Well-formedness *)

Lemma wf_extend : forall G x T γ, wt_store (G & x ~ T) γ -> wf G -> x # G -> wf (G & x ~ T).
Proof.
  intros. apply wfe_push; auto. intros bs q Hf.
  assert (Hi: inert (G & x ~ T)) by apply* wt_store_inert.
  destruct (cf_flow H Hf) as [r [Hl Hr]].
  destruct Hr as [[S' [U' [v [Heq _]]]] | [[T' [ds [y [cs [Heq _]]]]] | [q' [U' [Heq [-> Ht]]]]]];
    inversion Heq; subst.
  apply* general_typed.
Qed.

(* ===== Final ===== *)

(** * Progress *)

Lemma progress : forall G γ t T, wt_store G γ -> G ⊢ t : T ->
    norm_form t \/ exists γ' t', (γ, t) ⟼ (γ', t').
Proof.
  intros G γ t T Hs H. assert (Hok: ok G) by apply* wt_store_ok. gen T.
  induction t; intros T H.
  - left. constructor.
  - right. destruct (ty_app_inv H) as [S [U [Hp [Hq _]]]].
    destruct (canonical_lambda Hs Hp) as [L [S' [t [Hl _]]]].
    exists γ (open_trm_p p0 t). eapply red_app; eauto.
  - right. destruct (ty_let_inv H Hok) as [L [U [Ht1 Hb]]].
    destruct (IHt1 _ Ht1) as [Hn | [γ' [t' Hst]]].
    + inversion Hn; subst.
      * exists γ (open_trm_p p t2). apply red_let_path.
      * destruct (var_fresh (dom γ)) as [x Hx].
        exists (γ & x ~ v) (open_trm x t2). apply* red_let_val.
    + exists γ' (trm_let t' t2). apply* red_let_tgt.
  - left. constructor.
Qed.

(** * Preservation *)

Lemma preservation_gen : forall s s', s ⟼ s' ->
    forall γ t γ' t', s = (γ, t) -> s' = (γ', t') ->
    forall G T, wt_store G γ -> wf G -> G ⊢ t : T ->
    exists G', wt_store (G & G') γ' /\ wf (G & G') /\ G & G' ⊢ t' : T.
Proof.
  intros s s' H. induction H; intros γ1 t1 γ2 t2 Heq1 Heq2 G U0 Hs Hwf Ht;
  inversion Heq1; inversion Heq2; subst; clear Heq1 Heq2;
  assert (Hok: ok G) by apply* wt_store_ok.
  - (* red_app *)
    exists (@empty typ). rewrite concat_empty_r. splits; auto.
    destruct (ty_app_inv Ht) as [S [U [Hq [Hp Hsub]]]].
    destruct (canonical_lambda Hs Hq) as [L [S' [t' [Hl [Hs' Hb]]]]].
    lets Heq: (lookup_star_val_unique H Hl). inversion Heq; subst.
    pick_fresh y. assert (y \notin L) by auto.
    lets Hy: (Hb y H0).
    lets Hsub2: (@subst_ty_trm G y S p _ _ Hy).
    rewrite subst_intro_trm, subst_intro_typ in Hsub2; auto.
    apply ty_sub with (open_typ_p p U); auto. apply Hsub2.
    + apply* ok_push.
    + intros. eapply fresh_ctx_binds; eauto. notin_solve.
    + rewrite subst_fresh_typ; auto.
  - (* red_let_val *)
    destruct (ty_let_inv Ht Hok) as [L [U [Hv Hb]]].
    destruct (ty_val_inv Hv) as [T0 [Hp Hsub]].
    assert (HxG: x # G). { rewrite* (wt_store_dom Hs). }
    assert (Hs': wt_store (G & x ~ T0) (γ1 & x ~ v)) by auto.
    exists (x ~ T0). splits.
    + auto.
    + apply* wf_extend.
    + apply narrow_typing with U; auto; try apply* rename_trm; try apply* ok_push.
  - (* red_let_path *)
    exists (@empty typ). rewrite concat_empty_r. splits; auto.
    destruct (ty_let_inv Ht Hok) as [L [U [Hp Hb]]].
    pick_fresh z. assert (z \notin L) by auto.
    lets Hz: (Hb z H).
    lets Hsub2: (@subst_ty_trm G z U p _ _ Hz).
    rewrite subst_intro_trm, (@subst_fresh_typ z p U0), (@subst_fresh_typ z p U) in Hsub2; auto. apply Hsub2.
    + apply* ok_push.
    + intros. eapply fresh_ctx_binds; eauto. notin_solve.
    + auto.
  - (* red_let_tgt *)
    destruct (ty_let_inv Ht Hok) as [L [U [Ht0 Hb]]].
    destruct (IHred _ _ _ _ eq_refl eq_refl _ _ Hs Hwf Ht0) as [G' [Hs' [Hwf' Ht0']]].
    exists G'. splits; auto.
    assert (Hok': ok (G & G')) by apply* wt_store_ok.
    apply_fresh ty_let as z; eauto. assert (z \notin L) by auto.
    apply (proj1 weaken_rules) with (G := G & z ~ U); auto.
Qed.

Lemma preservation : forall γ t γ' t' G T, (γ, t) ⟼ (γ', t') ->
    wt_store G γ -> wf G -> G ⊢ t : T ->
    exists G', wt_store (G & G') γ' /\ wf (G & G') /\ G & G' ⊢ t' : T.
Proof. intros. eapply preservation_gen; eauto. Qed.

(** * Safety *)

Lemma star_snoc : forall (A: Type) (R: A -> A -> Prop) a b c, star R a b -> R b c -> star R a c.
Proof.
  intros. induction H.
  - eapply star_step; eauto. apply star_refl.
  - eapply star_step; eauto.
Qed.

Lemma safety_diverge : forall t T,
    ~ (exists γ u G, (empty, t) ⟼* (γ, u) /\ norm_form u /\ G ⊢ u : T /\ γ ⫶ G /\ wf G /\ inert G) ->
    forall s, (exists γ u G, s = (γ, u) /\ (empty, t) ⟼* (γ, u) /\ wt_store G γ /\ wf G /\ G ⊢ u : T) ->
    infseq red s.
Proof.
  intros t T Hno. cofix CH. intros s [γ [u [G [-> [Hr [Hs [Hw Hu]]]]]]].
  destruct (progress Hs Hu) as [Hn | [γ' [u' Hst]]].
  - exfalso. apply Hno. exists γ u G. splits; auto.
    + apply* wt_store_well_typed.
    + apply* wt_store_inert.
  - apply infseq_step with (γ', u'); auto.
    apply CH. destruct (preservation Hst Hs Hw Hu) as [G' [Hs' [Hw' Hu']]].
    exists γ' u' (G & G'). splits; auto. eapply star_snoc; eauto.
Qed.

Theorem safety_main t T :
  empty ⊢ t : T ->
  infseq red (empty, t) \/
  (exists γ u G, (empty, t) ⟼* (γ, u) /\
            norm_form u /\
            G ⊢ u : T /\
            γ ⫶ G /\
            wf G /\
            inert G).
Proof.
  intros Ht.
  destruct (classic (exists γ u G, (empty, t) ⟼* (γ, u) /\ norm_form u /\ G ⊢ u : T /\
                                   γ ⫶ G /\ wf G /\ inert G)) as [Hy | Hn]; auto.
  left. eapply safety_diverge; [exact Hn | ].
  exists (@empty val) t (@empty typ). splits; auto.
  - apply star_refl.
  - constructor.
Qed.

Section Safety.

Reserved Notation "x '==>' T '=' bs '=>' U" (at level 40, T at level 20).

Definition diverges := infseq red.

Theorem safety t T :
  empty ⊢ t : T ->
  diverges (empty, t) \/
  (exists γ u G, (empty, t) ⟼* (γ, u) /\
            norm_form u /\
            G ⊢ u : T /\
            γ ⫶ G /\
            wf G /\
            inert G).

Proof.
  intros Ht. unfold diverges. exact (safety_main Ht).
Qed.

End Safety.
