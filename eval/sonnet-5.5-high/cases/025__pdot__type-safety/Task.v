Set Implicit Arguments.

Require Import Coq.Program.Equality List String.

Require Import Sequences.

Require Import Definitions Lookup Reduction PreciseTyping TightTyping.

Close Scope string_scope.
Require Import Coq.Logic.Classical_Prop.




(** * Stage A infrastructure: free variables, substitution, weakening, substitution lemma *)

(** ** Free variables *)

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
  | typ_top => \{}
  | typ_bot => \{}
  | typ_rcd D => fv_dec D
  | typ_and T1 T2 => fv_typ T1 \u fv_typ T2
  | typ_path p _ => fv_path p
  | typ_bnd T1 => fv_typ T1
  | typ_all T1 T2 => fv_typ T1 \u fv_typ T2
  | typ_sngl p => fv_path p
  end
with fv_dec (D: dec) : vars :=
  match D with
  | dec_typ _ T U => fv_typ T \u fv_typ U
  | dec_trm _ T => fv_typ T
  end.

Fixpoint fv_trm (t: trm) : vars :=
  match t with
  | trm_val v => fv_val v
  | trm_app p q => fv_path p \u fv_path q
  | trm_let t1 t2 => fv_trm t1 \u fv_trm t2
  | trm_path p => fv_path p
  end
with fv_val (v: val) : vars :=
  match v with
  | val_new T ds => fv_typ T \u fv_defs ds
  | val_lambda T t => fv_typ T \u fv_trm t
  end
with fv_def (d: def) : vars :=
  match d with
  | def_typ _ T => fv_typ T
  | def_trm _ r => fv_defrhs r
  end
with fv_defs (ds: defs) : vars :=
  match ds with
  | defs_nil => \{}
  | defs_cons ds' d => fv_defs ds' \u fv_def d
  end
with fv_defrhs (r: def_rhs) : vars :=
  match r with
  | defp p => fv_path p
  | defv v => fv_val v
  end.

Definition fv_env (G: ctx) : vars := fv_in_values fv_typ G.

(** ** Substitution of a path for a variable *)

Definition subst_path (z: var) (u: path) (p: path) : path :=
  match p with
  | p_sel (avar_b i) bs => p_sel (avar_b i) bs
  | p_sel (avar_f x) bs => If x = z then u •• bs else p
  end.

Fixpoint subst_typ (z: var) (u: path) (T: typ) : typ :=
  match T with
  | typ_top => typ_top
  | typ_bot => typ_bot
  | typ_rcd D => typ_rcd (subst_dec z u D)
  | typ_and T1 T2 => typ_and (subst_typ z u T1) (subst_typ z u T2)
  | typ_path p A => typ_path (subst_path z u p) A
  | typ_bnd T1 => typ_bnd (subst_typ z u T1)
  | typ_all T1 T2 => typ_all (subst_typ z u T1) (subst_typ z u T2)
  | typ_sngl p => typ_sngl (subst_path z u p)
  end
with subst_dec (z: var) (u: path) (D: dec) : dec :=
  match D with
  | dec_typ A T U => dec_typ A (subst_typ z u T) (subst_typ z u U)
  | dec_trm a T => dec_trm a (subst_typ z u T)
  end.

Fixpoint subst_trm (z: var) (u: path) (t: trm) : trm :=
  match t with
  | trm_val v => trm_val (subst_val z u v)
  | trm_app p q => trm_app (subst_path z u p) (subst_path z u q)
  | trm_let t1 t2 => trm_let (subst_trm z u t1) (subst_trm z u t2)
  | trm_path p => trm_path (subst_path z u p)
  end
with subst_val (z: var) (u: path) (v: val) : val :=
  match v with
  | val_new T ds => val_new (subst_typ z u T) (subst_defs z u ds)
  | val_lambda T t => val_lambda (subst_typ z u T) (subst_trm z u t)
  end
with subst_def (z: var) (u: path) (d: def) : def :=
  match d with
  | def_typ A T => def_typ A (subst_typ z u T)
  | def_trm a r => def_trm a (subst_defrhs z u r)
  end
with subst_defs (z: var) (u: path) (ds: defs) : defs :=
  match ds with
  | defs_nil => defs_nil
  | defs_cons ds' d => defs_cons (subst_defs z u ds') (subst_def z u d)
  end
with subst_defrhs (z: var) (u: path) (r: def_rhs) : def_rhs :=
  match r with
  | defp p => defp (subst_path z u p)
  | defv v => defv (subst_val z u v)
  end.

(** ** Induction schemes for the mutual syntax *)

Scheme typ_ind' := Induction for typ Sort Prop
  with dec_ind' := Induction for dec Sort Prop.
Combined Scheme typ_dec_mutind from typ_ind', dec_ind'.

Scheme trm_ind' := Induction for trm Sort Prop
  with val_ind' := Induction for val Sort Prop
  with def_ind' := Induction for def Sort Prop
  with defs_ind' := Induction for defs Sort Prop
  with defrhs_ind' := Induction for def_rhs Sort Prop.
Combined Scheme trm_mutind from trm_ind', val_ind', def_ind', defs_ind', defrhs_ind'.

Scheme repl_typ_ind' := Induction for repl_typ Sort Prop
  with repl_dec_ind' := Induction for repl_dec Sort Prop.
Combined Scheme repl_mutind from repl_typ_ind', repl_dec_ind'.

Definition closed_path (p: path) : Prop :=
  exists x bs, p = p_sel (avar_f x) bs.

(** ** Basic lemmas on paths *)

Lemma subst_path_sel_fields : forall z s p bs,
  subst_path z s (p •• bs) = (subst_path z s p) •• bs.
Proof.
  intros z s [[i|x] cs] bs; simpl; auto.
  case_if; simpl.
  - destruct s as [a ds]; simpl. rewrite app_assoc. reflexivity.
  - reflexivity.
Qed.

Lemma subst_path_sel_field : forall z s p a,
  subst_path z s (p • a) = (subst_path z s p) • a.
Proof.
  intros z s [[i|x] cs] a; simpl; auto.
  case_if; simpl.
  - destruct s as [b ds]; simpl. reflexivity.
  - reflexivity.
Qed.

Lemma open_rec_path_p_var : forall k x p,
  open_rec_path_p k (pvar x) p = open_rec_path k x p.
Proof.
  intros k x [[i|y] bs]; simpl; auto.
  case_if; simpl; auto. rewrite app_nil_r. reflexivity.
Qed.

Lemma open_rec_p_var :
  (forall T k x, open_rec_typ_p k (pvar x) T = open_rec_typ k x T) /\
  (forall D k x, open_rec_dec_p k (pvar x) D = open_rec_dec k x D).
Proof.
  apply typ_dec_mutind; intros; simpl; auto;
    try rewrite open_rec_path_p_var; f_equal; auto.
Qed.

Lemma open_rec_p_var_trm :
  (forall t k x, open_rec_trm_p k (pvar x) t = open_rec_trm k x t) /\
  (forall v k x, open_rec_val_p k (pvar x) v = open_rec_val k x v) /\
  (forall d k x, open_rec_def_p k (pvar x) d = open_rec_def k x d) /\
  (forall ds k x, open_rec_defs_p k (pvar x) ds = open_rec_defs k x ds) /\
  (forall r k x, open_rec_defrhs_p k (pvar x) r = open_rec_defrhs k x r).
Proof.
  apply trm_mutind; intros; simpl; auto;
    repeat (rewrite open_rec_path_p_var);
    repeat (rewrite (proj1 open_rec_p_var));
    f_equal; auto.
Qed.

Lemma subst_open_var_path : forall z s k x p, closed_path s -> x <> z ->
  subst_path z s (open_rec_path k x p) = open_rec_path k x (subst_path z s p).
Proof.
  intros z s k x [[i|y] bs] [w [ds Hs]] Hxz; subst s; simpl.
  - case_if; simpl; try case_if; try congruence; auto.
  - case_if; simpl; try case_if; try congruence; auto.
Qed.

Lemma subst_open_var_typ :
  (forall T z s k x, closed_path s -> x <> z ->
    subst_typ z s (open_rec_typ k x T) = open_rec_typ k x (subst_typ z s T)) /\
  (forall D z s k x, closed_path s -> x <> z ->
    subst_dec z s (open_rec_dec k x D) = open_rec_dec k x (subst_dec z s D)).
Proof.
  apply typ_dec_mutind; intros; simpl; auto;
    repeat (rewrite subst_open_var_path; auto);
    f_equal; auto.
Qed.

Lemma subst_open_var_trm :
  (forall t z s k x, closed_path s -> x <> z ->
    subst_trm z s (open_rec_trm k x t) = open_rec_trm k x (subst_trm z s t)) /\
  (forall v z s k x, closed_path s -> x <> z ->
    subst_val z s (open_rec_val k x v) = open_rec_val k x (subst_val z s v)) /\
  (forall d z s k x, closed_path s -> x <> z ->
    subst_def z s (open_rec_def k x d) = open_rec_def k x (subst_def z s d)) /\
  (forall ds z s k x, closed_path s -> x <> z ->
    subst_defs z s (open_rec_defs k x ds) = open_rec_defs k x (subst_defs z s ds)) /\
  (forall r z s k x, closed_path s -> x <> z ->
    subst_defrhs z s (open_rec_defrhs k x r) = open_rec_defrhs k x (subst_defrhs z s r)).
Proof.
  apply trm_mutind; intros; simpl; auto;
    repeat (rewrite subst_open_var_path; auto);
    repeat (rewrite (proj1 subst_open_var_typ); auto);
    f_equal; auto.
Qed.

(** substitution commutes with opening by a (closed) path *)

Lemma subst_open_p_path : forall z s k p q, closed_path s ->
  subst_path z s (open_rec_path_p k p q) =
  open_rec_path_p k (subst_path z s p) (subst_path z s q).
Proof.
  intros z s k [a cs] [[i|y] bs] [w [ds Hs]]; subst s; simpl.
  - case_if; simpl.
    + destruct a as [j|y]; simpl.
      * reflexivity.
      * case_if; simpl.
        { rewrite app_assoc. reflexivity. }
        { reflexivity. }
    + destruct a as [j|y]; simpl; auto. case_if; auto.
  - case_if; simpl; try case_if; simpl; auto; destruct a as [j|y0]; simpl; try case_if; auto.
Qed.

Lemma subst_open_p_typ :
  (forall T z s k p, closed_path s ->
    subst_typ z s (open_rec_typ_p k p T) =
    open_rec_typ_p k (subst_path z s p) (subst_typ z s T)) /\
  (forall D z s k p, closed_path s ->
    subst_dec z s (open_rec_dec_p k p D) =
    open_rec_dec_p k (subst_path z s p) (subst_dec z s D)).
Proof.
  apply typ_dec_mutind; intros; simpl; auto;
    repeat (rewrite subst_open_p_path; auto);
    f_equal; auto.
Qed.

Lemma subst_open_p_trm :
  (forall t z s k p, closed_path s ->
    subst_trm z s (open_rec_trm_p k p t) =
    open_rec_trm_p k (subst_path z s p) (subst_trm z s t)) /\
  (forall v z s k p, closed_path s ->
    subst_val z s (open_rec_val_p k p v) =
    open_rec_val_p k (subst_path z s p) (subst_val z s v)) /\
  (forall d z s k p, closed_path s ->
    subst_def z s (open_rec_def_p k p d) =
    open_rec_def_p k (subst_path z s p) (subst_def z s d)) /\
  (forall ds z s k p, closed_path s ->
    subst_defs z s (open_rec_defs_p k p ds) =
    open_rec_defs_p k (subst_path z s p) (subst_defs z s ds)) /\
  (forall r z s k p, closed_path s ->
    subst_defrhs z s (open_rec_defrhs_p k p r) =
    open_rec_defrhs_p k (subst_path z s p) (subst_defrhs z s r)).
Proof.
  apply trm_mutind; intros; simpl; auto;
    repeat (rewrite subst_open_p_path; auto);
    repeat (rewrite (proj1 subst_open_p_typ); auto);
    f_equal; auto.
Qed.

(** substituting for a variable that was used for opening is opening by the path *)

Lemma subst_open_z_path : forall z s k q,
  z \notin fv_path q ->
  subst_path z s (open_rec_path k z q) = open_rec_path_p k s q.
Proof.
  intros z [a ds] k [[i|y] bs] Hz; simpl in *.
  - case_if; simpl.
    + case_if. reflexivity.
    + reflexivity.
  - case_if. 
    + exfalso. apply Hz. rewrite in_singleton. auto.
    + reflexivity.
Qed.

Lemma subst_open_z_typ :
  (forall T z s k, z \notin fv_typ T ->
    subst_typ z s (open_rec_typ k z T) = open_rec_typ_p k s T) /\
  (forall D z s k, z \notin fv_dec D ->
    subst_dec z s (open_rec_dec k z D) = open_rec_dec_p k s D).
Proof.
  apply typ_dec_mutind; intros; simpl in *; auto;
    repeat (rewrite subst_open_z_path; auto);
    f_equal; auto.
Qed.

Lemma subst_open_z_trm :
  (forall t z s k, z \notin fv_trm t ->
    subst_trm z s (open_rec_trm k z t) = open_rec_trm_p k s t) /\
  (forall v z s k, z \notin fv_val v ->
    subst_val z s (open_rec_val k z v) = open_rec_val_p k s v) /\
  (forall d z s k, z \notin fv_def d ->
    subst_def z s (open_rec_def k z d) = open_rec_def_p k s d) /\
  (forall ds z s k, z \notin fv_defs ds ->
    subst_defs z s (open_rec_defs k z ds) = open_rec_defs_p k s ds) /\
  (forall r z s k, z \notin fv_defrhs r ->
    subst_defrhs z s (open_rec_defrhs k z r) = open_rec_defrhs_p k s r).
Proof.
  apply trm_mutind; intros; simpl in *; auto;
    repeat (rewrite subst_open_z_path; auto);
    repeat (rewrite (proj1 subst_open_z_typ); auto);
    f_equal; auto.
Qed.

(** substitution for a fresh variable is the identity *)

Lemma subst_fresh_path : forall z s p,
  z \notin fv_path p -> subst_path z s p = p.
Proof.
  intros z s [[i|y] bs] Hz; simpl in *; auto.
  case_if; auto. exfalso. apply Hz. rewrite in_singleton. auto.
Qed.

Lemma subst_fresh_typ :
  (forall T z s, z \notin fv_typ T -> subst_typ z s T = T) /\
  (forall D z s, z \notin fv_dec D -> subst_dec z s D = D).
Proof.
  apply typ_dec_mutind; intros; simpl in *; auto;
    repeat (rewrite subst_fresh_path; auto);
    f_equal; auto.
Qed.

Lemma subst_fresh_trm :
  (forall t z s, z \notin fv_trm t -> subst_trm z s t = t) /\
  (forall v z s, z \notin fv_val v -> subst_val z s v = v) /\
  (forall d z s, z \notin fv_def d -> subst_def z s d = d) /\
  (forall ds z s, z \notin fv_defs ds -> subst_defs z s ds = ds) /\
  (forall r z s, z \notin fv_defrhs r -> subst_defrhs z s r = r).
Proof.
  apply trm_mutind; intros; simpl in *; auto;
    repeat (rewrite subst_fresh_path; auto);
    repeat (rewrite (proj1 subst_fresh_typ); auto);
    f_equal; auto.
Qed.

Lemma subst_fresh_typ_1 : forall T z s, z \notin fv_typ T -> subst_typ z s T = T.
Proof. exact (proj1 subst_fresh_typ). Qed.

(** repl_typ is preserved by substitution *)

Lemma subst_repl :
  (forall p q T T', repl_typ p q T T' -> forall z s,
    repl_typ (subst_path z s p) (subst_path z s q) (subst_typ z s T) (subst_typ z s T')) /\
  (forall p q D D', repl_dec p q D D' -> forall z s,
    repl_dec (subst_path z s p) (subst_path z s q) (subst_dec z s D) (subst_dec z s D')).
Proof.
  apply repl_mutind; intros; simpl;
    try (rewrite subst_path_sel_fields; rewrite subst_path_sel_fields);
    try solve [constructor; auto].
Qed.

(** tight_bounds is preserved by substitution *)

Lemma subst_tight_bounds :
  (forall T z s, tight_bounds T -> tight_bounds (subst_typ z s T)) /\
  (forall D z s, tight_bounds_dec D -> tight_bounds_dec (subst_dec z s D)).
Proof.
  apply typ_dec_mutind; intros; simpl in *; auto.
  - destruct H1; split; auto.
  - congruence.
Qed.

(** definition lookup *)

Lemma label_of_def_subst : forall z s d,
  label_of_def (subst_def z s d) = label_of_def d.
Proof. intros z s [A T|a r]; simpl; auto. Qed.

Lemma defs_hasnt_subst : forall z s ds l,
  defs_hasnt ds l -> defs_hasnt (subst_defs z s ds) l.
Proof.
  unfold defs_hasnt. intros z s ds l. induction ds; simpl; auto.
  rewrite label_of_def_subst. case_if; auto. intro. discriminate.
Qed.

Lemma typed_path_closed : forall G p T,
  G ⊢ trm_path p : T -> exists x bs, p = p_sel (avar_f x) bs.
Proof.
  intros G p T H. dependent induction H; eauto.
  - destruct (IHty_trm p0 eq_refl) as [x [bs ->]]. simpl. eauto.
  - destruct p as [a' bs'].
    destruct (IHty_trm (p_sel a' (a :: bs')) eq_refl) as [x [bs Hp]].
    inversion Hp. eauto.
  - destruct (IHty_trm1 p0 eq_refl) as [x [bs ->]]. simpl. eauto.
Qed.

(** ** Mutual induction principle for the typing judgments *)

Scheme ty_trm_mut := Induction for ty_trm Sort Prop
  with ty_def_mut := Induction for ty_def Sort Prop
  with ty_defs_mut := Induction for ty_defs Sort Prop
  with subtyp_mut := Induction for subtyp Sort Prop.
Combined Scheme ty_mutind from ty_trm_mut, ty_def_mut, ty_defs_mut, subtyp_mut.

(** ** Weakening *)

Lemma weaken_mut :
  (forall G t T, G ⊢ t : T -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
     G1 & G2 & G3 ⊢ t : T) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
     x; bs; G1 & G2 & G3 ⊢ d : D) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
     x; bs; G1 & G2 & G3 ⊢ ds :: T) /\
  (forall G T U, G ⊢ T <: U -> forall G1 G2 G3, G = G1 & G3 -> ok (G1 & G2 & G3) ->
     G1 & G2 & G3 ⊢ T <: U).
Proof.
  apply ty_mutind; intros; subst.
  all: try solve [econstructor; eauto].
  - apply ty_var. apply binds_weaken; auto.
  - apply ty_all_intro with (L := L \u dom (G1 & G2 & G3)).
    intros z Hz.
    specialize (H z ltac:(auto) G1 G2 (G3 & z ~ T)).
    rewrite !concat_assoc in H. apply H; auto.
  - apply ty_new_intro with (L := L \u dom (G1 & G2 & G3)).
    intros z Hz.
    specialize (H z ltac:(auto) G1 G2 (G3 & z ~ open_typ z T)).
    rewrite !concat_assoc in H. apply H; auto.
  - apply ty_let with (L := L \u dom (G1 & G2 & G3)) (T := T); auto.
    intros z Hz.
    specialize (H0 z ltac:(auto) G1 G2 (G3 & z ~ T)).
    rewrite !concat_assoc in H0. apply H0; auto.
  - apply subtyp_all with (L := L \u dom (G1 & G2 & G3)); auto.
    intros z Hz.
    specialize (H0 z ltac:(auto) G1 G2 (G3 & z ~ S2)).
    rewrite !concat_assoc in H0. apply H0; auto.
Qed.

Lemma weaken_trm : forall G1 G2 G3 t T,
  G1 & G3 ⊢ t : T -> ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ t : T.
Proof. intros. exact (proj1 weaken_mut _ _ _ H G1 G2 G3 eq_refl H0). Qed.

Lemma weaken_def : forall x bs G1 G2 G3 d D,
  x; bs; G1 & G3 ⊢ d : D -> ok (G1 & G2 & G3) -> x; bs; G1 & G2 & G3 ⊢ d : D.
Proof. intros. exact (proj1 (proj2 weaken_mut) _ _ _ _ _ H G1 G2 G3 eq_refl H0). Qed.

Lemma weaken_defs : forall x bs G1 G2 G3 ds T,
  x; bs; G1 & G3 ⊢ ds :: T -> ok (G1 & G2 & G3) -> x; bs; G1 & G2 & G3 ⊢ ds :: T.
Proof. intros. exact (proj1 (proj2 (proj2 weaken_mut)) _ _ _ _ _ H G1 G2 G3 eq_refl H0). Qed.

Lemma weaken_subtyp : forall G1 G2 G3 T U,
  G1 & G3 ⊢ T <: U -> ok (G1 & G2 & G3) -> G1 & G2 & G3 ⊢ T <: U.
Proof. intros. exact (proj2 (proj2 (proj2 weaken_mut)) _ _ _ H G1 G2 G3 eq_refl H0). Qed.

(** appending to the environment *)

Lemma weaken_trm_app : forall G G' t T,
  G ⊢ t : T -> ok (G & G') -> G & G' ⊢ t : T.
Proof.
  intros. replace (G & G') with (G & G' & empty) by (rewrite concat_empty_r; auto).
  apply weaken_trm; rewrite ?concat_empty_r; auto.
Qed.

Lemma weaken_def_app : forall x bs G G' d D,
  x; bs; G ⊢ d : D -> ok (G & G') -> x; bs; G & G' ⊢ d : D.
Proof.
  intros. replace (G & G') with (G & G' & empty) by (rewrite concat_empty_r; auto).
  apply weaken_def; rewrite ?concat_empty_r; auto.
Qed.

Lemma weaken_defs_app : forall x bs G G' ds T,
  x; bs; G ⊢ ds :: T -> ok (G & G') -> x; bs; G & G' ⊢ ds :: T.
Proof.
  intros. replace (G & G') with (G & G' & empty) by (rewrite concat_empty_r; auto).
  apply weaken_defs; rewrite ?concat_empty_r; auto.
Qed.

Lemma weaken_subtyp_app : forall G G' T U,
  G ⊢ T <: U -> ok (G & G') -> G & G' ⊢ T <: U.
Proof.
  intros. replace (G & G') with (G & G' & empty) by (rewrite concat_empty_r; auto).
  apply weaken_subtyp; rewrite ?concat_empty_r; auto.
Qed.

(** ** Substitution lemma *)

Definition subst_param (z y: var) (cs: fields) (x: var) (bs: fields) (x': var) (bs': fields) : Prop :=
  (x = z /\ x' = y /\ bs' = bs ++ cs) \/ (x <> z /\ x' = x /\ bs' = bs).

Lemma closed_path_pvar : forall y cs, closed_path (p_sel (avar_f y) cs).
Proof. intros. exists y cs. reflexivity. Qed.

Lemma ok_subst_env : forall (E1 E2: ctx) z S f,
  ok (E1 & z ~ S & E2) -> ok (E1 & map f E2).
Proof.
  intros. apply ok_concat_map. eapply ok_remove. eauto.
Qed.

Lemma binds_map_inv : forall (f: typ -> typ) x T (E: ctx),
  binds x T (map f E) -> exists T', T = f T' /\ binds x T' E.
Proof.
  intros f x T E. induction E using env_ind; intros H.
  - rewrite map_empty in H. exfalso. eapply binds_empty_inv; eauto.
  - rewrite map_push in H. apply binds_push_inv in H.
    destruct H as [[-> ->] | [Hne H]].
    + exists v. split; auto.
    + destruct (IHE H) as [T' [-> Hb]]. exists T'. split; auto using binds_push_neq.
Qed.


Lemma subst_param_cons : forall z y cs x bs x' bs' b,
  subst_param z y cs x bs x' bs' -> subst_param z y cs x (b :: bs) x' (b :: bs').
Proof.
  unfold subst_param. intros. destruct H as [(->&->&->)|(?&->&->)]; [left|right]; auto.
Qed.

Lemma subst_path_param : forall z y cs x bs x' bs',
  subst_param z y cs x bs x' bs' ->
  subst_path z (p_sel (avar_f y) cs) (p_sel (avar_f x) bs) = p_sel (avar_f x') bs'.
Proof.
  unfold subst_param. intros. destruct H as [(->&->&->)|(?&->&->)]; simpl; case_if; auto.
Qed.

Lemma subst_mut :
  (forall G t T, G ⊢ t : T -> forall E1 zv Sv E2 yv cv,
     G = E1 & zv ~ Sv & E2 -> ok G -> zv \notin fv_env E1 ->
     E1 ⊢ trm_path (p_sel (avar_f yv) cv) : subst_typ zv (p_sel (avar_f yv) cv) Sv ->
     E1 & map (subst_typ zv (p_sel (avar_f yv) cv)) E2 ⊢
       subst_trm zv (p_sel (avar_f yv) cv) t : subst_typ zv (p_sel (avar_f yv) cv) T) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> forall E1 zv Sv E2 yv cv x' bs',
     G = E1 & zv ~ Sv & E2 -> ok G -> zv \notin fv_env E1 ->
     E1 ⊢ trm_path (p_sel (avar_f yv) cv) : subst_typ zv (p_sel (avar_f yv) cv) Sv ->
     subst_param zv yv cv x bs x' bs' ->
     x'; bs'; E1 & map (subst_typ zv (p_sel (avar_f yv) cv)) E2 ⊢
       subst_def zv (p_sel (avar_f yv) cv) d : subst_dec zv (p_sel (avar_f yv) cv) D) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> forall E1 zv Sv E2 yv cv x' bs',
     G = E1 & zv ~ Sv & E2 -> ok G -> zv \notin fv_env E1 ->
     E1 ⊢ trm_path (p_sel (avar_f yv) cv) : subst_typ zv (p_sel (avar_f yv) cv) Sv ->
     subst_param zv yv cv x bs x' bs' ->
     x'; bs'; E1 & map (subst_typ zv (p_sel (avar_f yv) cv)) E2 ⊢
       subst_defs zv (p_sel (avar_f yv) cv) ds :: subst_typ zv (p_sel (avar_f yv) cv) T) /\
  (forall G T U, G ⊢ T <: U -> forall E1 zv Sv E2 yv cv,
     G = E1 & zv ~ Sv & E2 -> ok G -> zv \notin fv_env E1 ->
     E1 ⊢ trm_path (p_sel (avar_f yv) cv) : subst_typ zv (p_sel (avar_f yv) cv) Sv ->
     E1 & map (subst_typ zv (p_sel (avar_f yv) cv)) E2 ⊢
       subst_typ zv (p_sel (avar_f yv) cv) T <: subst_typ zv (p_sel (avar_f yv) cv) U).
Proof.
  apply ty_mutind; intros; subst.
  all: try (simpl in *; rewrite ?subst_path_sel_field in *).
  all: try solve [econstructor; eauto].
  all: assert (Hok: ok (E1 & zv ~ Sv & E2)) by assumption.
  all: assert (Hfv: zv \notin fv_env E1) by assumption.
  all: assert (Hs: E1 ⊢ trm_path (p_sel (avar_f yv) cv) : subst_typ zv (p_sel (avar_f yv) cv) Sv) by assumption.
  - (* ty_var *)
    apply binds_middle_inv in b.
    destruct b as [b | [(Hx & -> & ->) | (Hx & Hne & b)]].
    + assert (x <> zv).
      { intro. subst. apply ok_middle_inv_r in H0. eapply binds_fresh_inv; eauto. }
      case_if. apply ty_var. apply binds_concat_right. apply binds_map. auto.
    + case_if. eapply weaken_trm_app; [eassumption | eapply ok_subst_env; eauto].
    + case_if; try (exfalso; congruence).
      rewrite (subst_fresh_typ_1 _ _ (fv_in_values_binds fv_typ b H1)).
      apply ty_var. apply binds_concat_left; auto.
  - (* ty_all_intro *)
    apply ty_all_intro with (L := L \u \{zv} \u dom (E1 & zv ~ Sv & E2)).
    intros x Hx.
    assert (Hxz: x <> zv) by (apply notin_singleton; auto).
    assert (Hxd: x # (E1 & zv ~ Sv & E2)) by auto.
    specialize (H x ltac:(auto) E1 zv Sv (E2 & x ~ T) yv cv (eq_sym (concat_assoc _ _ _))
      (ok_push T Hok Hxd) Hfv Hs).
    rewrite concat_assoc_map_push in H.
    unfold open_trm, open_typ in *.
    rewrite (proj1 subst_open_var_trm _ _ _ _ _ (closed_path_pvar _ _) Hxz) in H.
    rewrite (proj1 subst_open_var_typ _ _ _ _ _ (closed_path_pvar _ _) Hxz) in H.
    exact H.
  - (* ty_all_elim *)
    unfold open_typ_p. rewrite (proj1 subst_open_p_typ _ _ _ _ _ (closed_path_pvar _ _)).
    eapply ty_all_elim; eauto.
  - (* ty_new_intro *)
    apply ty_new_intro with (L := L \u \{zv} \u dom (E1 & zv ~ Sv & E2)).
    intros x Hx.
    assert (Hxz: x <> zv) by (apply notin_singleton; auto).
    assert (Hxd: x # (E1 & zv ~ Sv & E2)) by auto.
    specialize (H x ltac:(auto) E1 zv Sv (E2 & x ~ open_typ x T) yv cv x nil (eq_sym (concat_assoc _ _ _))
      (ok_push (open_typ x T) Hok Hxd) Hfv Hs
      (or_intror (conj Hxz (conj eq_refl eq_refl)))).
    rewrite concat_assoc_map_push in H.
    unfold open_defs, open_typ in *.
    rewrite (proj1 (proj2 (proj2 (proj2 subst_open_var_trm))) _ _ _ _ _ (closed_path_pvar _ _) Hxz) in H.
    rewrite (proj1 subst_open_var_typ _ _ _ _ _ (closed_path_pvar _ _) Hxz) in H.
    exact H.
  - (* ty_rcd_intro *)
    apply ty_rcd_intro. rewrite <- subst_path_sel_field. eapply H; eauto.
  - (* ty_let *)
    apply ty_let with (L := L \u \{zv} \u dom (E1 & zv ~ Sv & E2))
      (T := subst_typ zv (p_sel (avar_f yv) cv) T).
    + eapply H; eauto.
    + intros x Hx.
      assert (Hxz: x <> zv) by (apply notin_singleton; auto).
      assert (Hxd: x # (E1 & zv ~ Sv & E2)) by auto.
      specialize (H0 x ltac:(auto) E1 zv Sv (E2 & x ~ T) yv cv (eq_sym (concat_assoc _ _ _))
        (ok_push T Hok Hxd) Hfv Hs).
      rewrite concat_assoc_map_push in H0.
      unfold open_trm in *.
      rewrite (proj1 subst_open_var_trm _ _ _ _ _ (closed_path_pvar _ _) Hxz) in H0.
      exact H0.
  - (* ty_path_elim *)
    eapply ty_path_elim; [eapply H; eauto | rewrite <- subst_path_sel_field; eapply H0; eauto].
  - (* ty_rec_intro *)
    apply ty_rec_intro. unfold open_typ_p in *.
    rewrite <- (proj1 subst_open_p_typ _ _ _ _ _ (closed_path_pvar yv cv)).
    eapply H; eauto.
  - (* ty_rec_elim *)
    unfold open_typ_p in *.
    rewrite (proj1 subst_open_p_typ _ _ _ _ _ (closed_path_pvar yv cv)).
    apply ty_rec_elim. eapply H; eauto.
  - (* ty_def_new *)
    pose proof (subst_param_cons b H4) as H5.
    specialize (H E1 zv Sv E2 yv cv x' (b :: bs') eq_refl Hok Hfv Hs H5).
    unfold open_defs_p, open_typ_p in *.
    rewrite (proj1 (proj2 (proj2 (proj2 subst_open_p_trm))) _ _ _ _ _ (closed_path_pvar yv cv)) in H.
    rewrite (proj1 subst_open_p_typ _ _ _ _ _ (closed_path_pvar yv cv)) in H.
    rewrite (subst_path_param H5) in H.
    eapply ty_def_new with (p := p_sel (avar_f x') bs').
    + reflexivity.
    + apply (proj1 subst_tight_bounds). auto.
    + exact H.
  - (* ty_defs_cons *)
    eapply ty_defs_cons.
    + eapply H; eauto.
    + eapply H0; eauto.
    + rewrite label_of_def_subst. apply defs_hasnt_subst; auto.
  - (* subtyp_sngl_pq *)
    eapply subtyp_sngl_pq; [eapply H | eapply H0 | eapply (proj1 subst_repl); eassumption]; eauto.
  - (* subtyp_sngl_qp *)
    eapply subtyp_sngl_qp; [eapply H | eapply H0 | eapply (proj1 subst_repl); eassumption]; eauto.
  - (* subtyp_all *)
    apply subtyp_all with (L := L \u \{zv} \u dom (E1 & zv ~ Sv & E2)).
    + eapply H; eauto.
    + intros x Hx.
      assert (Hxz: x <> zv) by (apply notin_singleton; auto).
      assert (Hxd: x # (E1 & zv ~ Sv & E2)) by auto.
      specialize (H0 x ltac:(auto) E1 zv Sv (E2 & x ~ S2) yv cv (eq_sym (concat_assoc _ _ _))
        (ok_push S2 Hok Hxd) Hfv Hs).
      rewrite concat_assoc_map_push in H0.
      unfold open_typ in *.
      rewrite (proj1 subst_open_var_typ _ _ _ _ _ (closed_path_pvar _ _) Hxz) in H0.
      rewrite (proj1 subst_open_var_typ _ _ _ _ _ (closed_path_pvar _ _) Hxz) in H0.
      exact H0.
Qed.
Lemma fv_env_push : forall (E: ctx) x v,
  fv_env (E & x ~ v) = fv_typ v \u fv_env E.
Proof.
  intros. unfold fv_env, fv_in_values. rewrite values_def.
  rewrite concat_def, single_def.
  reflexivity.
Qed.

(** ** Corollaries of the substitution lemma *)

Lemma subst_trm_mid : forall G1 G2 z S s t T,
  G1 & z ~ S & G2 ⊢ t : T ->
  ok (G1 & z ~ S & G2) ->
  z \notin fv_env G1 ->
  z \notin fv_path s ->
  G1 ⊢ trm_path s : subst_typ z s S ->
  G1 & map (subst_typ z s) G2 ⊢ subst_trm z s t : subst_typ z s T.
Proof.
  intros G1 G2 z S s t T Ht Hok Hfv Hz Hs.
  destruct (typed_path_closed Hs) as [y [cs ->]].
  eapply (proj1 subst_mut); eauto.
Qed.

Lemma subst_subtyp_mid : forall G1 G2 z S s T U,
  G1 & z ~ S & G2 ⊢ T <: U ->
  ok (G1 & z ~ S & G2) ->
  z \notin fv_env G1 ->
  z \notin fv_path s ->
  G1 ⊢ trm_path s : subst_typ z s S ->
  G1 & map (subst_typ z s) G2 ⊢ subst_typ z s T <: subst_typ z s U.
Proof.
  intros G1 G2 z S s T U Ht Hok Hfv Hz Hs.
  destruct (typed_path_closed Hs) as [y [cs ->]].
  eapply (proj2 (proj2 (proj2 subst_mut))); eauto.
Qed.

(** definitions: the parameter variable is unchanged *)

Lemma subst_def_mid_neq : forall G1 G2 z S s x bs d D,
  x <> z ->
  x; bs; G1 & z ~ S & G2 ⊢ d : D ->
  ok (G1 & z ~ S & G2) ->
  z \notin fv_env G1 ->
  z \notin fv_path s ->
  G1 ⊢ trm_path s : subst_typ z s S ->
  x; bs; G1 & map (subst_typ z s) G2 ⊢ subst_def z s d : subst_dec z s D.
Proof.
  intros G1 G2 z S s x bs d D Hne Ht Hok Hfv Hz Hs.
  destruct (typed_path_closed Hs) as [y [cs ->]].
  eapply (proj1 (proj2 subst_mut)); eauto.
  unfold subst_param. eauto.
Qed.

Lemma subst_defs_mid_neq : forall G1 G2 z S s x bs ds T,
  x <> z ->
  x; bs; G1 & z ~ S & G2 ⊢ ds :: T ->
  ok (G1 & z ~ S & G2) ->
  z \notin fv_env G1 ->
  z \notin fv_path s ->
  G1 ⊢ trm_path s : subst_typ z s S ->
  x; bs; G1 & map (subst_typ z s) G2 ⊢ subst_defs z s ds :: subst_typ z s T.
Proof.
  intros G1 G2 z S s x bs ds T Hne Ht Hok Hfv Hz Hs.
  destruct (typed_path_closed Hs) as [y [cs ->]].
  eapply (proj1 (proj2 (proj2 subst_mut))); eauto.
  unfold subst_param. eauto.
Qed.

(** definitions: renaming of the parameter variable [z] to [y] *)

Lemma subst_def_mid_rename : forall G1 G2 z S y bs d D,
  z; bs; G1 & z ~ S & G2 ⊢ d : D ->
  ok (G1 & z ~ S & G2) ->
  z \notin fv_env G1 ->
  z \notin fv_path (pvar y) ->
  G1 ⊢ trm_path (pvar y) : subst_typ z (pvar y) S ->
  y; bs; G1 & map (subst_typ z (pvar y)) G2 ⊢
    subst_def z (pvar y) d : subst_dec z (pvar y) D.
Proof.
  intros G1 G2 z S y bs d D Ht Hok Hfv Hz Hs.
  assert (Hr: subst_param z y nil z bs y bs).
  { left. rewrite app_nil_r. auto. }
  exact (proj1 (proj2 subst_mut) _ _ _ _ _ Ht G1 z S G2 y nil y bs eq_refl Hok Hfv Hs Hr).
Qed.

Lemma subst_defs_mid_rename : forall G1 G2 z S y bs ds T,
  z; bs; G1 & z ~ S & G2 ⊢ ds :: T ->
  ok (G1 & z ~ S & G2) ->
  z \notin fv_env G1 ->
  z \notin fv_path (pvar y) ->
  G1 ⊢ trm_path (pvar y) : subst_typ z (pvar y) S ->
  y; bs; G1 & map (subst_typ z (pvar y)) G2 ⊢
    subst_defs z (pvar y) ds :: subst_typ z (pvar y) T.
Proof.
  intros G1 G2 z S y bs ds T Ht Hok Hfv Hz Hs.
  assert (Hr: subst_param z y nil z bs y bs).
  { left. rewrite app_nil_r. auto. }
  exact (proj1 (proj2 (proj2 subst_mut)) _ _ _ _ _ Ht G1 z S G2 y nil y bs eq_refl Hok Hfv Hs Hr).
Qed.

(** (a) substitution at the top of the context *)

Lemma subst_top_trm : forall G z S s t T,
  ok (G & z ~ S) ->
  z \notin fv_env G ->
  z \notin fv_path s ->
  G ⊢ trm_path s : subst_typ z s S ->
  G & z ~ S ⊢ t : T ->
  G ⊢ subst_trm z s t : subst_typ z s T.
Proof.
  intros G z S s t T Hok Hfv Hz Hs Ht.
  assert (H: G & map (subst_typ z s) empty ⊢ subst_trm z s t : subst_typ z s T).
  { eapply subst_trm_mid; eauto; rewrite concat_empty_r; auto. }
  rewrite map_empty, concat_empty_r in H. auto.
Qed.

Lemma subst_top_subtyp : forall G z S s T U,
  ok (G & z ~ S) ->
  z \notin fv_env G ->
  z \notin fv_path s ->
  G ⊢ trm_path s : subst_typ z s S ->
  G & z ~ S ⊢ T <: U ->
  G ⊢ subst_typ z s T <: subst_typ z s U.
Proof.
  intros G z S s T U Hok Hfv Hz Hs Ht.
  assert (H: G & map (subst_typ z s) empty ⊢ subst_typ z s T <: subst_typ z s U).
  { eapply subst_subtyp_mid; eauto; rewrite concat_empty_r; auto. }
  rewrite map_empty, concat_empty_r in H. auto.
Qed.

(** (b) renaming / narrowing *)

Lemma ok_push_fresh_two : forall (G: ctx) x x' (S S': typ),
  ok (G & x ~ S') -> x' # G -> x' <> x -> ok (G & x ~ S' & x' ~ S).
Proof.
  intros. apply ok_push; auto.
Qed.

Lemma rename_trm : forall G x x' S S' t T,
  ok (G & x ~ S') ->
  x' # G -> x' <> x ->
  x' \notin fv_env G -> x' \notin fv_typ S' ->
  G & x' ~ S ⊢ t : T ->
  G & x ~ S' ⊢ trm_path (pvar x) : subst_typ x' (pvar x) S ->
  G & x ~ S' ⊢ subst_trm x' (pvar x) t : subst_typ x' (pvar x) T.
Proof.
  intros G x x' S S' t T Hok Hx' Hne Hfv1 Hfv2 Ht Hs.
  assert (Hok2 : ok (G & x ~ S' & x' ~ S)) by (apply ok_push_fresh_two; auto).
  assert (Hw : G & x ~ S' & x' ~ S ⊢ t : T).
  { apply (weaken_trm (G1 := G) (G2 := x ~ S') (G3 := x' ~ S)); auto. }
  assert (H: G & x ~ S' & map (subst_typ x' (pvar x)) empty ⊢
              subst_trm x' (pvar x) t : subst_typ x' (pvar x) T).
  { apply subst_trm_mid with (S := S).
    - rewrite concat_empty_r. auto.
    - rewrite concat_empty_r. auto.
    - rewrite fv_env_push. auto.
    - simpl. rewrite notin_singleton. auto.
    - auto. }
  rewrite map_empty, concat_empty_r in H. auto.
Qed.

Lemma rename_subtyp : forall G x x' S S' T U,
  ok (G & x ~ S') ->
  x' # G -> x' <> x ->
  x' \notin fv_env G -> x' \notin fv_typ S' ->
  G & x' ~ S ⊢ T <: U ->
  G & x ~ S' ⊢ trm_path (pvar x) : subst_typ x' (pvar x) S ->
  G & x ~ S' ⊢ subst_typ x' (pvar x) T <: subst_typ x' (pvar x) U.
Proof.
  intros G x x' S S' T U Hok Hx' Hne Hfv1 Hfv2 Ht Hs.
  assert (Hok2 : ok (G & x ~ S' & x' ~ S)) by (apply ok_push_fresh_two; auto).
  assert (Hw : G & x ~ S' & x' ~ S ⊢ T <: U).
  { apply (weaken_subtyp (G1 := G) (G2 := x ~ S') (G3 := x' ~ S)); auto. }
  assert (H: G & x ~ S' & map (subst_typ x' (pvar x)) empty ⊢
              subst_typ x' (pvar x) T <: subst_typ x' (pvar x) U).
  { apply subst_subtyp_mid with (S := S).
    - rewrite concat_empty_r. auto.
    - rewrite concat_empty_r. auto.
    - rewrite fv_env_push. auto.
    - simpl. rewrite notin_singleton. auto.
    - auto. }
  rewrite map_empty, concat_empty_r in H. auto.
Qed.

(** (c) self-substitution for objects *)

Lemma subst_self_defs : forall G z S0 y ds T,
  ok (G & z ~ S0) ->
  z \notin fv_env G ->
  z \notin fv_path (pvar y) ->
  G ⊢ trm_path (pvar y) : subst_typ z (pvar y) S0 ->
  z; nil; G & z ~ S0 ⊢ ds :: T ->
  y; nil; G ⊢ subst_defs z (pvar y) ds :: subst_typ z (pvar y) T.
Proof.
  intros G z S0 y ds T Hok Hfv Hz Hs Ht.
  assert (H: y; nil; G & map (subst_typ z (pvar y)) empty ⊢
               subst_defs z (pvar y) ds :: subst_typ z (pvar y) T).
  { apply subst_defs_mid_rename with (S := S0); auto; rewrite concat_empty_r; auto. }
  rewrite map_empty, concat_empty_r in H. auto.
Qed.

Lemma subst_self_def : forall G z S0 y d D,
  ok (G & z ~ S0) ->
  z \notin fv_env G ->
  z \notin fv_path (pvar y) ->
  G ⊢ trm_path (pvar y) : subst_typ z (pvar y) S0 ->
  z; nil; G & z ~ S0 ⊢ d : D ->
  y; nil; G ⊢ subst_def z (pvar y) d : subst_dec z (pvar y) D.
Proof.
  intros G z S0 y d D Hok Hfv Hz Hs Ht.
  assert (H: y; nil; G & map (subst_typ z (pvar y)) empty ⊢
               subst_def z (pvar y) d : subst_dec z (pvar y) D).
  { apply subst_def_mid_rename with (S := S0); auto; rewrite concat_empty_r; auto. }
  rewrite map_empty, concat_empty_r in H. auto.
Qed.

(** ** Opening by a variable versus opening by a variable path *)

Lemma open_path_p_pvar : forall x p, open_rec_path_p 0 (pvar x) p = open_rec_path 0 x p.
Proof. intros. apply open_rec_path_p_var. Qed.

Lemma open_typ_p_pvar : forall x T, open_typ_p (pvar x) T = open_typ x T.
Proof. intros. apply (proj1 open_rec_p_var). Qed.

Lemma open_trm_p_pvar : forall x t, open_trm_p (pvar x) t = open_trm x t.
Proof. intros. apply (proj1 open_rec_p_var_trm). Qed.

Lemma open_val_p_pvar : forall x v, open_rec_val_p 0 (pvar x) v = open_rec_val 0 x v.
Proof. intros. apply (proj1 (proj2 open_rec_p_var_trm)). Qed.

Lemma open_defs_p_pvar : forall x ds, open_defs_p (pvar x) ds = open_defs x ds.
Proof. intros. apply (proj1 (proj2 (proj2 (proj2 open_rec_p_var_trm)))). Qed.

Lemma open_defrhs_p_pvar : forall x r,
  open_defrhs_p (pvar x) r = open_rec_defrhs 0 x r.
Proof. intros. apply (proj2 (proj2 (proj2 (proj2 open_rec_p_var_trm)))). Qed.

(** ** Substitution commutes with opening *)

Lemma subst_open_typ : forall z s T,
  z \notin fv_typ T ->
  subst_typ z s (open_typ z T) = open_typ_p s T.
Proof. intros. apply (proj1 subst_open_z_typ); auto. Qed.

Lemma subst_open_trm : forall z s t,
  z \notin fv_trm t ->
  subst_trm z s (open_trm z t) = open_trm_p s t.
Proof. intros. apply (proj1 subst_open_z_trm); auto. Qed.

Lemma subst_open_val : forall z s v,
  z \notin fv_val v ->
  subst_val z s (open_rec_val 0 z v) = open_rec_val_p 0 s v.
Proof. intros. apply (proj1 (proj2 subst_open_z_trm)); auto. Qed.

Lemma subst_open_defs : forall z s ds,
  z \notin fv_defs ds ->
  subst_defs z s (open_defs z ds) = open_defs_p s ds.
Proof. intros. apply (proj1 (proj2 (proj2 (proj2 subst_open_z_trm)))); auto. Qed.

Lemma subst_open_defrhs : forall z s r,
  z \notin fv_defrhs r ->
  subst_defrhs z s (open_rec_defrhs 0 z r) = open_defrhs_p s r.
Proof. intros. apply (proj2 (proj2 (proj2 (proj2 subst_open_z_trm)))); auto. Qed.

Lemma subst_open_path : forall z s q,
  z \notin fv_path q ->
  subst_path z s (open_rec_path 0 z q) = open_rec_path_p 0 s q.
Proof. intros. apply subst_open_z_path; auto. Qed.

Lemma subst_open_typ_p : forall z s p T,
  closed_path s ->
  subst_typ z s (open_typ_p p T) = open_typ_p (subst_path z s p) (subst_typ z s T).
Proof. intros. apply (proj1 subst_open_p_typ); auto. Qed.

Lemma subst_open_trm_p : forall z s p t,
  closed_path s ->
  subst_trm z s (open_trm_p p t) = open_trm_p (subst_path z s p) (subst_trm z s t).
Proof. intros. apply (proj1 subst_open_p_trm); auto. Qed.

Lemma subst_open_defs_p : forall z s p ds,
  closed_path s ->
  subst_defs z s (open_defs_p p ds) = open_defs_p (subst_path z s p) (subst_defs z s ds).
Proof. intros. apply (proj1 (proj2 (proj2 (proj2 subst_open_p_trm)))); auto. Qed.

Lemma subst_open_defrhs_p : forall z s p r,
  closed_path s ->
  subst_defrhs z s (open_defrhs_p p r) =
  open_defrhs_p (subst_path z s p) (subst_defrhs z s r).
Proof. intros. apply (proj2 (proj2 (proj2 (proj2 subst_open_p_trm)))); auto. Qed.

Lemma subst_open_path_p : forall z s p q,
  closed_path s ->
  subst_path z s (open_rec_path_p 0 p q) =
  open_rec_path_p 0 (subst_path z s p) (subst_path z s q).
Proof. intros. apply subst_open_p_path; auto. Qed.

Lemma subst_open_var_typ_1 : forall z s x T,
  closed_path s -> x <> z ->
  subst_typ z s (open_typ x T) = open_typ x (subst_typ z s T).
Proof. intros. apply (proj1 subst_open_var_typ); auto. Qed.

Lemma subst_open_var_trm_1 : forall z s x t,
  closed_path s -> x <> z ->
  subst_trm z s (open_trm x t) = open_trm x (subst_trm z s t).
Proof. intros. apply (proj1 subst_open_var_trm); auto. Qed.

Lemma subst_open_var_defs_1 : forall z s x ds,
  closed_path s -> x <> z ->
  subst_defs z s (open_defs x ds) = open_defs x (subst_defs z s ds).
Proof. intros. apply (proj1 (proj2 (proj2 (proj2 subst_open_var_trm)))); auto. Qed.

Lemma subst_fresh_trm_1 : forall t z s, z \notin fv_trm t -> subst_trm z s t = t.
Proof. exact (proj1 subst_fresh_trm). Qed.

Lemma subst_fresh_val_1 : forall v z s, z \notin fv_val v -> subst_val z s v = v.
Proof. exact (proj1 (proj2 subst_fresh_trm)). Qed.

Lemma subst_fresh_defs_1 : forall ds z s, z \notin fv_defs ds -> subst_defs z s ds = ds.
Proof. exact (proj1 (proj2 (proj2 (proj2 subst_fresh_trm)))). Qed.

Lemma subst_fresh_defrhs_1 : forall r z s, z \notin fv_defrhs r -> subst_defrhs z s r = r.
Proof. exact (proj2 (proj2 (proj2 (proj2 subst_fresh_trm)))). Qed.

Lemma subst_repl_typ : forall p q T T' z s,
  repl_typ p q T T' ->
  repl_typ (subst_path z s p) (subst_path z s q) (subst_typ z s T) (subst_typ z s T').
Proof. intros. apply (proj1 subst_repl); auto. Qed.

(** Instantiation of the premise of [ty_new_intro] at a variable [y]. *)

Lemma new_intro_inst : forall G T ds y z,
  ok (G & z ~ open_typ z T) ->
  z \notin fv_defs ds \u fv_typ T \u fv_env G \u \{y} ->
  z; nil; G & z ~ open_typ z T ⊢ open_defs z ds :: open_typ z T ->
  G ⊢ trm_path (pvar y) : open_typ y T ->
  y; nil; G ⊢ open_defs y ds :: open_typ y T.
Proof.
  intros G T ds y z Hok Hz Ht Hy.
  assert (Hzy: z <> y) by (apply notin_singleton; auto).
  assert (HT: subst_typ z (pvar y) (open_typ z T) = open_typ y T).
  { rewrite subst_open_typ by auto. apply open_typ_p_pvar. }
  assert (Hds: subst_defs z (pvar y) (open_defs z ds) = open_defs y ds).
  { rewrite subst_open_defs by auto. apply open_defs_p_pvar. }
  rewrite <- HT, <- Hds.
  apply subst_self_defs with (S0 := open_typ z T); auto.
  - simpl. apply notin_singleton. auto.
  - rewrite HT. auto.
Qed.




(** * Part 1: opening, records and inert types *)

Scheme rec_record_dec_ind := Induction for record_dec Sort Prop
with rec_record_typ_ind := Induction for record_typ Sort Prop
with rec_inert_typ_ind := Induction for inert_typ Sort Prop.

Combined Scheme rec_record_mutind from
  rec_record_dec_ind, rec_record_typ_ind, rec_inert_typ_ind.

Scheme rec_typ_ind2 := Induction for typ Sort Prop
with rec_dec_ind2 := Induction for dec Sort Prop.

Combined Scheme rec_typ_mutind from rec_typ_ind2, rec_dec_ind2.

(** Labels are stable under opening *)

Lemma label_of_dec_open_p : forall k p D,
  label_of_dec (open_rec_dec_p k p D) = label_of_dec D.
Proof. intros. destruct D; reflexivity. Qed.

Lemma label_of_dec_open : forall k x D,
  label_of_dec (open_rec_dec k x D) = label_of_dec D.
Proof. intros. destruct D; reflexivity. Qed.

(** Records and inert types are tight *)

Lemma record_tight :
  (forall D, record_dec D -> tight_bounds_dec D) /\
  (forall T ls, record_typ T ls -> tight_bounds T) /\
  (forall T, inert_typ T -> tight_bounds T).
Proof.
  apply rec_record_mutind; simpl; intros; auto.
  all: try (destruct H0; auto).
Qed.

(** Opening with a variable is opening with the corresponding path *)

Lemma open_var_eq_p :
  (forall T k x, open_rec_typ k x T = open_rec_typ_p k (pvar x) T) /\
  (forall D k x, open_rec_dec k x D = open_rec_dec_p k (pvar x) D).
Proof.
  apply rec_typ_mutind; simpl; intros; f_equal; auto.
  all: try (destruct p as [[i|y] bs]; simpl; auto;
    case_if; auto; rewrite app_nil_r; reflexivity).
Qed.

(** Free variables (private to this development) *)

Definition rec_fv_path (p: path) : fset var :=
  match p with
  | p_sel (avar_f x) _ => \{x}
  | p_sel (avar_b _) _ => \{}
  end.

Fixpoint rec_fv_typ (T: typ) : fset var :=
  match T with
  | typ_top        => \{}
  | typ_bot        => \{}
  | typ_rcd D      => rec_fv_dec D
  | T1 ∧ T2        => rec_fv_typ T1 \u rec_fv_typ T2
  | p ↓ L          => rec_fv_path p
  | μ T            => rec_fv_typ T
  | ∀(T1) T2       => rec_fv_typ T1 \u rec_fv_typ T2
  | {{ p }}        => rec_fv_path p
  end
with rec_fv_dec (D: dec) : fset var :=
  match D with
  | { A >: T <: U } => rec_fv_typ T \u rec_fv_typ U
  | { a ⦂ T } => rec_fv_typ T
  end.

Lemma open_path_inj : forall k z p q,
  z \notin rec_fv_path p -> z \notin rec_fv_path q ->
  open_rec_path k z p = open_rec_path k z q -> p = q.
Proof.
  intros k z [[i|x] bs] [[j|y] cs] Hp Hq H; simpl in *;
    inversion H; subst; clear H.
  - repeat case_if; try congruence.
  - case_if; try congruence. 
    exfalso. apply Hq. rewrite in_singleton. congruence.
  - case_if; try congruence.
    exfalso. apply Hp. rewrite in_singleton. congruence.
  - reflexivity.
Qed.

Lemma open_typ_inj :
  (forall S U k z, z \notin rec_fv_typ S -> z \notin rec_fv_typ U ->
     open_rec_typ k z S = open_rec_typ k z U -> S = U) /\
  (forall D E k z, z \notin rec_fv_dec D -> z \notin rec_fv_dec E ->
     open_rec_dec k z D = open_rec_dec k z E -> D = E).
Proof.
  apply rec_typ_mutind.
  - intros U k z _ HU H. destruct U; simpl in H; try discriminate; auto.
  - intros U k z _ HU H. destruct U; simpl in H; try discriminate; auto.
  - intros D IH U k z HD HU H. destruct U; simpl in H; try discriminate.
    inversion H. f_equal. eapply IH; eauto.
  - intros T1 IH1 T2 IH2 U k z HD HU H. destruct U; simpl in H; try discriminate.
    simpl in *. inversion H. f_equal;
      [eapply IH1 | eapply IH2]; eauto; notin_solve.
  - intros p A U k z HD HU H. destruct U; simpl in H; try discriminate.
    inversion H. f_equal. eapply open_path_inj; eauto.
  - intros T IH U k z HD HU H. destruct U; simpl in H; try discriminate.
    inversion H. f_equal. eapply IH; eauto.
  - intros T1 IH1 T2 IH2 U k z HD HU H. destruct U; simpl in H; try discriminate.
    simpl in *. inversion H. f_equal;
      [eapply IH1 | eapply IH2]; eauto; notin_solve.
  - intros p U k z HD HU H. destruct U; simpl in H; try discriminate.
    inversion H. f_equal. eapply open_path_inj; eauto.
  - intros A T IH1 U IH2 E k z HD HE H. destruct E; simpl in H; try discriminate.
    simpl in *. inversion H. f_equal;
      [eapply IH1 | eapply IH2]; eauto; notin_solve.
  - intros a T IH E k z HD HE H. destruct E; simpl in H; try discriminate.
    inversion H. f_equal. eapply IH; eauto.
Qed.

(** Tightness of the opened type reflects to tightness, for fresh variables *)

Lemma tight_open_var_reflect :
  (forall T k z, z \notin rec_fv_typ T ->
     tight_bounds (open_rec_typ k z T) -> tight_bounds T) /\
  (forall D k z, z \notin rec_fv_dec D ->
     tight_bounds_dec (open_rec_dec k z D) -> tight_bounds_dec D).
Proof.
  apply rec_typ_mutind; simpl; intros; auto.
  - eauto.
  - simpl in *. destruct H2. split; [eapply H | eapply H0]; eauto; notin_solve.
  - eauto.
  - simpl in *. eapply (proj1 open_typ_inj); eauto; notin_solve.
  - eauto.
Qed.

(** Opening reflects record and inert structure (path opening).
    Tightness of bounds is necessary: [{A >: (bvar 0)↓B <: y↓B}] is opened
    with [y] to a record declaration but is not one itself. *)

Lemma open_reflect_p : forall p,
  (forall D', record_dec D' -> forall k D, D' = open_rec_dec_p k p D ->
     tight_bounds_dec D -> record_dec D) /\
  (forall T' ls, record_typ T' ls -> forall k T, T' = open_rec_typ_p k p T ->
     tight_bounds T -> record_typ T ls) /\
  (forall T', inert_typ T' -> forall k T, T' = open_rec_typ_p k p T ->
     tight_bounds T -> inert_typ T).
Proof.
  intros p. apply rec_record_mutind.
  - intros A T0 k D H Ht. destruct D; simpl in H; try discriminate.
    inversion H; subst. simpl in Ht. subst. apply rd_typ.
  - intros a T0 Hi IH k D H Ht. destruct D; simpl in H; try discriminate.
    inversion H; subst. simpl in Ht. apply rd_trm. eapply IH; eauto.
  - intros a q k D H Ht. destruct D; simpl in H; try discriminate.
    inversion H; subst. destruct t0; simpl in H2; try discriminate.
    apply rd_trm_sngl.
  - intros D l Hd IH Hl k T H Ht. destruct T; simpl in H; try discriminate.
    inversion H; subst. simpl in Ht.
    apply rt_one; auto.
    + eapply IH; eauto.
    + first [apply label_of_dec_open_p | symmetry; apply label_of_dec_open_p].
  - intros T ls D l Hr IHr Hd IHd Hl Hn k T0 H Ht.
    destruct T0; simpl in H; try discriminate.
    inversion H; subst. simpl in Ht. destruct Ht as [Ht1 Ht2].
    destruct T0_2; simpl in H2; try discriminate.
    inversion H2; subst. simpl in Ht2.
    apply rt_cons.
    + eapply IHr; eauto.
    + eapply IHd; eauto.
    + first [apply label_of_dec_open_p | symmetry; apply label_of_dec_open_p].
    + auto.
  - intros S T k T0 H Ht. destruct T0; simpl in H; try discriminate.
    inversion H; subst. apply inert_typ_all.
  - intros T ls Hr IH k T0 H Ht. destruct T0; simpl in H; try discriminate.
    inversion H; subst. simpl in Ht.
    eapply inert_typ_bnd. eapply IH; eauto.
Qed.

Lemma record_dec_open_reflect_p : forall k p D,
  tight_bounds_dec D -> record_dec (open_rec_dec_p k p D) -> record_dec D.
Proof. intros. eapply (proj1 (open_reflect_p p)); eauto. Qed.

Lemma record_typ_open_reflect_p : forall k p T ls,
  tight_bounds T -> record_typ (open_rec_typ_p k p T) ls -> record_typ T ls.
Proof. intros. eapply (proj1 (proj2 (open_reflect_p p))); eauto. Qed.

Lemma inert_typ_open_reflect_p : forall k p T,
  tight_bounds T -> inert_typ (open_rec_typ_p k p T) -> inert_typ T.
Proof. intros. eapply (proj2 (proj2 (open_reflect_p p))); eauto. Qed.

(** Opening with a fresh variable: no tightness assumption needed. *)

Lemma tight_open_var_reflect_typ : forall k z T,
  z \notin rec_fv_typ T -> tight_bounds (open_rec_typ k z T) -> tight_bounds T.
Proof. intros. eapply (proj1 tight_open_var_reflect); eauto. Qed.

Lemma tight_open_var_reflect_dec : forall k z D,
  z \notin rec_fv_dec D -> tight_bounds_dec (open_rec_dec k z D) -> tight_bounds_dec D.
Proof. intros. eapply (proj2 tight_open_var_reflect); eauto. Qed.

Lemma record_dec_open_reflect : forall k z D,
  z \notin rec_fv_dec D -> record_dec (open_rec_dec k z D) -> record_dec D.
Proof.
  intros k z D Hz H. pose proof (proj1 record_tight _ H) as Ht.
  assert (tight_bounds_dec D) as Ht0 by (eapply tight_open_var_reflect_dec; eauto); clear Ht; rename Ht0 into Ht.
  rewrite (proj2 open_var_eq_p) in H.
  eapply record_dec_open_reflect_p; eauto.
Qed.

Lemma record_typ_open_reflect : forall k z T ls,
  z \notin rec_fv_typ T -> record_typ (open_rec_typ k z T) ls -> record_typ T ls.
Proof.
  intros k z T ls Hz H. pose proof (proj1 (proj2 record_tight) _ _ H) as Ht.
  assert (tight_bounds T) as Ht0 by (eapply tight_open_var_reflect_typ; eauto); clear Ht; rename Ht0 into Ht.
  rewrite (proj1 open_var_eq_p) in H.
  eapply record_typ_open_reflect_p; eauto.
Qed.

Lemma inert_typ_open_reflect : forall k z T,
  z \notin rec_fv_typ T -> inert_typ (open_rec_typ k z T) -> inert_typ T.
Proof.
  intros k z T Hz H. pose proof (proj2 (proj2 record_tight) _ H) as Ht.
  assert (tight_bounds T) as Ht0 by (eapply tight_open_var_reflect_typ; eauto); clear Ht; rename Ht0 into Ht.
  rewrite (proj1 open_var_eq_p) in H.
  eapply inert_typ_open_reflect_p; eauto.
Qed.

(** Converse: opening preserves record and inert structure. *)

Lemma open_preserve_p : forall p,
  (forall D, record_dec D -> forall k, record_dec (open_rec_dec_p k p D)) /\
  (forall T ls, record_typ T ls -> forall k, record_typ (open_rec_typ_p k p T) ls) /\
  (forall T, inert_typ T -> forall k, inert_typ (open_rec_typ_p k p T)).
Proof.
  intros p. apply rec_record_mutind; simpl; intros.
  - apply rd_typ.
  - apply rd_trm. auto.
  - apply rd_trm_sngl.
  - apply rt_one; auto. rewrite label_of_dec_open_p. auto.
  - apply rt_cons; auto. rewrite label_of_dec_open_p. auto.
  - apply inert_typ_all.
  - eapply inert_typ_bnd; eauto.
Qed.

Lemma record_dec_open_p : forall k p D,
  record_dec D -> record_dec (open_rec_dec_p k p D).
Proof. intros. apply (proj1 (open_preserve_p p)); auto. Qed.

Lemma record_typ_open_p : forall k p T ls,
  record_typ T ls -> record_typ (open_rec_typ_p k p T) ls.
Proof. intros. apply (proj1 (proj2 (open_preserve_p p))); auto. Qed.

Lemma inert_typ_open_p : forall k p T,
  inert_typ T -> inert_typ (open_rec_typ_p k p T).
Proof. intros. apply (proj2 (proj2 (open_preserve_p p))); auto. Qed.

Lemma record_dec_open : forall k x D,
  record_dec D -> record_dec (open_rec_dec k x D).
Proof. intros. rewrite (proj2 open_var_eq_p). apply record_dec_open_p; auto. Qed.

Lemma record_typ_open : forall k x T ls,
  record_typ T ls -> record_typ (open_rec_typ k x T) ls.
Proof. intros. rewrite (proj1 open_var_eq_p). apply record_typ_open_p; auto. Qed.

Lemma inert_typ_open : forall k x T,
  inert_typ T -> inert_typ (open_rec_typ k x T).
Proof. intros. rewrite (proj1 open_var_eq_p). apply inert_typ_open_p; auto. Qed.

(** * Part 2: definitions yield record types *)

Scheme rec_ty_trm_ind := Induction for ty_trm Sort Prop
with rec_ty_def_ind := Induction for ty_def Sort Prop
with rec_ty_defs_ind := Induction for ty_defs Sort Prop
with rec_subtyp_ind := Induction for subtyp Sort Prop.

Combined Scheme rec_ty_mutind from
  rec_ty_trm_ind, rec_ty_def_ind, rec_ty_defs_ind, rec_subtyp_ind.

Fixpoint labels_of_defs (ds: defs) : fset label :=
  match ds with
  | defs_nil => \{}
  | defs_cons ds' d => labels_of_defs ds' \u \{label_of_def d}
  end.

Lemma labels_of_defs_hasnt : forall ds l,
  defs_hasnt ds l <-> l \notin labels_of_defs ds.
Proof.
  unfold defs_hasnt. induction ds; intros l; simpl.
  - split; intros; auto.
  - case_if.
    + split; intros H; [discriminate|]. exfalso. apply H.
      rewrite in_union, in_singleton. right. auto.
    + rewrite notin_union, notin_singleton. rewrite IHds. split.
      * intros H. split; auto.
      * intros [H1 H2]. auto.
Qed.

Lemma label_of_def_dec_typ : forall x bs G d D,
  x; bs; G ⊢ d : D -> label_of_dec D = label_of_def d.
Proof. intros. inversion H; subst; reflexivity. Qed.

Lemma ty_def_defs_record :
  (forall G t T, G ⊢ t : T -> True) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> record_dec D) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T ->
     record_typ T (labels_of_defs ds)) /\
  (forall G S T, G ⊢ S <: T -> True).
Proof.
  apply rec_ty_mutind; intros; auto.
  - apply rd_typ.
  - apply rd_trm. apply inert_typ_all.
  - subst. apply rd_trm. eapply inert_typ_bnd.
    eapply record_typ_open_reflect_p; [|eauto].
    simpl in t. exact t.
  - apply rd_trm_sngl.
  - simpl. rewrite union_empty_l. erewrite <- label_of_def_dec_typ; [|eauto].
    apply rt_one; auto.
  - simpl. erewrite <- label_of_def_dec_typ; [|eauto].
    apply rt_cons; auto.
    apply labels_of_defs_hasnt. rewrite (label_of_def_dec_typ t0). auto.
Qed.

Lemma ty_def_record : forall x bs G d D,
  x; bs; G ⊢ d : D -> record_dec D.
Proof. intros. eapply (proj1 (proj2 ty_def_defs_record)); eauto. Qed.

Lemma ty_defs_record_labels : forall x bs G ds T,
  x; bs; G ⊢ ds :: T -> record_typ T (labels_of_defs ds).
Proof. intros. eapply (proj1 (proj2 (proj2 ty_def_defs_record))); eauto. Qed.

Lemma ty_defs_record : forall x bs G ds T,
  x; bs; G ⊢ ds :: T -> exists ls, record_typ T ls.
Proof. intros. eexists. eapply ty_defs_record_labels; eauto. Qed.

(** * Part 3: value inversion *)

Definition value_intro (G: ctx) (v: val) (T: typ) : Prop :=
  (exists S t U L, v = λ(S) t /\ T = ∀(S) U /\
     forall z, z \notin L -> G & z ~ S ⊢ open_trm z t : open_typ z U) \/
  (exists S ds L, v = ν(S) ds /\ T = μ S /\
     forall z, z \notin L ->
       z; nil; G & z ~ open_typ z S ⊢ open_defs z ds :: open_typ z S).

Lemma value_intro_typing : forall G v T,
  value_intro G v T -> G ⊢ trm_val v : T.
Proof.
  intros G v T [(S & t & U & L & -> & -> & H) | (S & ds & L & -> & -> & H)].
  - eapply ty_all_intro; eauto.
  - eapply ty_new_intro; eauto.
Qed.

Lemma value_intro_inert : forall G v T,
  value_intro G v T -> inert_typ T.
Proof.
  intros G v T [(S & t & U & L & -> & -> & H) | (S & ds & L & -> & -> & H)].
  - apply inert_typ_all.
  - pick_fresh_gen (L \u rec_fv_typ S) z.
    assert (Hz: z \notin L) by notin_solve.
    assert (Hz': z \notin rec_fv_typ S) by notin_solve.
    specialize (H z Hz).
    apply ty_defs_record in H as [ls Hr].
    eapply inert_typ_bnd.
    eapply record_typ_open_reflect; eauto.
Qed.

Lemma ty_val_inversion_aux :
  (forall G t T0, G ⊢ t : T0 -> forall v, t = trm_val v ->
    exists T1, G ⊢ trm_val v : T1 /\ inert_typ T1 /\ G ⊢ T1 <: T0 /\
      value_intro G v T1) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> True) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> True) /\
  (forall G S T, G ⊢ S <: T -> True).
Proof.
  apply rec_ty_mutind; intros; auto; try discriminate.
  - inversion H0; subst. clear H0.
    assert (HV: value_intro G (λ(T) t) (∀(T) U)).
    { left. exists T t U L. eauto. }
    exists (∀(T) U). repeat split.
    + apply value_intro_typing; auto.
    + apply inert_typ_all.
    + apply subtyp_refl.
    + auto.
  - inversion H0; subst. clear H0.
    assert (HV: value_intro G (ν(T) ds) (μ T)).
    { right. exists T ds L. eauto. }
    exists (μ T). repeat split.
    + apply value_intro_typing; auto.
    + eapply value_intro_inert; eauto.
    + apply subtyp_refl.
    + auto.
  - subst. destruct (H v eq_refl) as (T1 & Ht & Hi & Hs & Hv).
    exists T1. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

Lemma ty_val_inversion : forall G v T0,
  G ⊢ trm_val v : T0 ->
  exists T1, G ⊢ trm_val v : T1 /\ inert_typ T1 /\ G ⊢ T1 <: T0 /\
    value_intro G v T1.
Proof. intros. eapply (proj1 ty_val_inversion_aux); eauto. Qed.

(** The same statement with [value_intro] unfolded. *)
Lemma ty_val_inversion_unfolded : forall G v T0,
  G ⊢ trm_val v : T0 ->
  exists T1, G ⊢ trm_val v : T1 /\ inert_typ T1 /\ G ⊢ T1 <: T0 /\
    ((exists S t U L, v = λ(S) t /\ T1 = ∀(S) U /\
        forall z, z \notin L -> G & z ~ S ⊢ open_trm z t : open_typ z U) \/
     (exists S ds L, v = ν(S) ds /\ T1 = μ S /\
        forall z, z \notin L ->
          z; nil; G & z ~ open_typ z S ⊢ open_defs z ds :: open_typ z S)).
Proof. intros. eapply ty_val_inversion; eauto. Qed.

(** * Part 4: good heaps *)

Inductive good_heap : sta -> ctx -> Prop :=
| good_empty : good_heap empty empty
| good_push : forall γ G x v T,
    good_heap γ G ->
    x # G ->
    x # γ ->
    inert_typ T ->
    value_intro G v T ->
    good_heap (γ & x ~ v) (G & x ~ T).

Lemma good_heap_well_typed : forall γ G, good_heap γ G -> γ ⫶ G.
Proof.
  intros γ G H. induction H.
  - apply well_typed_empty.
  - apply well_typed_push; auto. apply value_intro_typing; auto.
Qed.

Lemma good_heap_inert : forall γ G, good_heap γ G -> inert G.
Proof.
  intros γ G H. induction H.
  - apply inert_empty.
  - apply inert_push; auto.
Qed.

Lemma good_heap_ok_ctx : forall γ G, good_heap γ G -> ok G.
Proof.
  intros γ G H. induction H.
  - apply ok_empty.
  - apply ok_push; auto.
Qed.

Lemma good_heap_ok_sta : forall γ G, good_heap γ G -> ok γ.
Proof.
  intros γ G H. induction H.
  - apply ok_empty.
  - apply ok_push; auto.
Qed.

Lemma good_heap_dom : forall γ G, good_heap γ G -> dom G = dom γ.
Proof.
  intros γ G H. induction H.
  - rewrite ?dom_empty. reflexivity.
  - rewrite ?dom_concat, ?dom_single. rewrite IHgood_heap. reflexivity.
Qed.

(** Without weakening: the binding exists in [G] with an inert type. *)

Lemma good_heap_binds_inert : forall γ G x v,
  good_heap γ G -> binds x v γ ->
  exists T, binds x T G /\ inert_typ T.
Proof.
  intros γ G x v H. induction H; intros Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb as [[-> ->] | [Hne Hb]].
    + exists T. split; [apply binds_push_eq | auto].
    + destruct (IHgood_heap Hb) as (T' & Hb' & Hi).
      exists T'. split; [apply binds_push_neq; auto | auto].
Qed.

Lemma good_heap_binds_ctx : forall γ G x T,
  good_heap γ G -> binds x T G ->
  exists v, binds x v γ /\ inert_typ T.
Proof.
  intros γ G x T H. induction H; intros Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb as [[-> ->] | [Hne Hb]].
    + exists v. split; [apply binds_push_eq | auto].
    + destruct (IHgood_heap Hb) as (v' & Hb' & Hi).
      exists v'. split; [apply binds_push_neq; auto | auto].
Qed.

(** Weakening-dependent facts live in a section whose hypothesis becomes an
    explicit argument. *)

Section GoodHeapWeakening.

Hypothesis weaken_value_intro : forall G G' v T,
  value_intro G v T -> ok (G & G') -> value_intro (G & G') v T.

Lemma good_heap_binds_weak : forall γ G x v,
  good_heap γ G -> binds x v γ ->
  exists T, binds x T G /\ inert_typ T /\ value_intro G v T.
Proof.
  intros γ G x v H. induction H; intros Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - assert (Hok: ok (G & x0 ~ T)).
    { apply ok_push; eauto using good_heap_ok_ctx. }
    apply binds_push_inv in Hb as [[-> ->] | [Hne Hb]].
    + exists T. split; [apply binds_push_eq | split; [auto |]].
      apply weaken_value_intro; auto.
    + destruct (IHgood_heap Hb) as (T' & Hb' & Hi & Hv).
      exists T'. split; [apply binds_push_neq; auto | split; [auto |]].
      apply weaken_value_intro; auto.
Qed.

End GoodHeapWeakening.




(** * Structure theory of precise flows and precise typing *)

(** ** Paths *)

Lemma sel_field_nil : forall p a x, p • a <> p_sel x nil.
Proof. intros [y bs] a x. simpl. intro H. inversion H. Qed.

Lemma sel_field_inj : forall p q a b, p • a = q • b -> p = q /\ a = b.
Proof.
  intros [x bs] [y cs] a b H. simpl in H. inversion H; subst. auto.
Qed.

(** ** Conjuncts of record types *)

Inductive sub_conj : typ -> typ -> Prop :=
| sc_refl : forall R, sub_conj R R
| sc_l : forall A B U, sub_conj A U -> sub_conj (A ∧ B) U
| sc_r : forall A B U, sub_conj B U -> sub_conj (A ∧ B) U.

Definition record_has (R: typ) (D: dec) : Prop := sub_conj R (typ_rcd D).

Lemma sub_conj_trans : forall A B C, sub_conj A B -> sub_conj B C -> sub_conj A C.
Proof.
  intros A B C H. induction H; intros H2; auto.
  - apply sc_l; auto.
  - apply sc_r; auto.
Qed.

Lemma sub_conj_and_l : forall A B C, sub_conj A (B ∧ C) -> sub_conj A B.
Proof. intros. eapply sub_conj_trans; eauto. apply sc_l, sc_refl. Qed.

Lemma sub_conj_and_r : forall A B C, sub_conj A (B ∧ C) -> sub_conj A C.
Proof. intros. eapply sub_conj_trans; eauto. apply sc_r, sc_refl. Qed.

Lemma sub_conj_rcd_inv : forall D0 D, sub_conj (typ_rcd D0) (typ_rcd D) -> D0 = D.
Proof. intros. inversion H; subst; reflexivity. Qed.

Lemma sub_conj_and_rcd_inv : forall A B D,
  sub_conj (A ∧ B) (typ_rcd D) -> sub_conj A (typ_rcd D) \/ sub_conj B (typ_rcd D).
Proof. intros. inversion H; subst; auto. Qed.

Lemma record_typ_shape : forall U ls,
  record_typ U ls ->
  (exists D, U = typ_rcd D) \/ (exists A D, U = A ∧ typ_rcd D).
Proof. intros U ls H. inversion H; subst; eauto. Qed.

Lemma sub_conj_record : forall R U,
  sub_conj R U -> forall ls, record_typ R ls -> exists ls', record_typ U ls'.
Proof.
  intros R U H. induction H; intros ls Hr.
  - eauto.
  - inversion Hr; subst. eauto.
  - inversion Hr; subst. eapply IHsub_conj. apply rt_one; eauto.
Qed.

Lemma record_has_dec : forall R D ls,
  record_typ R ls -> record_has R D -> record_dec D.
Proof.
  intros R D ls Hr Hh. unfold record_has in Hh.
  destruct (sub_conj_record Hh Hr) as [ls' H']. inversion H'; subst. auto.
Qed.

Lemma record_labels_in : forall R ls,
  record_typ R ls -> forall D, record_has R D -> label_of_dec D \in ls.
Proof.
  intros R ls H. induction H; intros D0 Hh; unfold record_has in Hh.
  - apply sub_conj_rcd_inv in Hh. subst. rewrite in_singleton. auto.
  - apply sub_conj_and_rcd_inv in Hh as [Hh | Hh].
    + rewrite in_union. left. apply IHrecord_typ. exact Hh.
    + apply sub_conj_rcd_inv in Hh. subst. rewrite in_union, in_singleton. auto.
Qed.

Lemma record_unique : forall R ls,
  record_typ R ls -> forall D1 D2, record_has R D1 -> record_has R D2 ->
  label_of_dec D1 = label_of_dec D2 -> D1 = D2.
Proof.
  intros R ls H.
  induction H as [D0 l Hd Hl0 | T ls0 D0 l Hr IH Hd Hl0 Hnot];
    intros D1 D2 Hx1 Hx2 Hl; unfold record_has in *.
  - apply sub_conj_rcd_inv in Hx1. apply sub_conj_rcd_inv in Hx2. congruence.
  - apply sub_conj_and_rcd_inv in Hx1 as [Hx1 | Hx1];
    apply sub_conj_and_rcd_inv in Hx2 as [Hx2 | Hx2].
    + eapply IH; eauto.
    + apply sub_conj_rcd_inv in Hx2. subst D2.
      exfalso. apply Hnot. rewrite Hl0, <- Hl.
      eapply (record_labels_in Hr); eauto.
    + apply sub_conj_rcd_inv in Hx1. subst D1.
      exfalso. apply Hnot. rewrite Hl0, Hl.
      eapply (record_labels_in Hr); eauto.
    + apply sub_conj_rcd_inv in Hx1. apply sub_conj_rcd_inv in Hx2. congruence.
Qed.

(** ** Basic structure of precise flows *)

(** P1 *)
Lemma flow_ok_path : forall G p T U,
  G ⊢! p : T ⪼ U -> ok G /\ exists x bs, p = p_sel (avar_f x) bs.
Proof.
  intros G p T U H. induction H.
  - split; auto. exists x, (@nil trm_label). reflexivity.
  - destruct IHprecise_flow as [Hok (x & bs & ->)]. split; auto.
    exists x, (a :: bs). reflexivity.
  - destruct IHprecise_flow as [Hok (x & bs & ->)]. split; auto.
    exists x, bs. reflexivity.
  - destruct IHprecise_flow as [Hok (x & bs & ->)]. split; auto. eauto.
  - destruct IHprecise_flow as [Hok (x & bs & ->)]. split; auto. eauto.
Qed.

Lemma flow_ok : forall G p T U, G ⊢! p : T ⪼ U -> ok G.
Proof. intros. eapply flow_ok_path; eauto. Qed.

Lemma flow_path : forall G p T U,
  G ⊢! p : T ⪼ U -> exists x bs, p = p_sel (avar_f x) bs.
Proof. intros. eapply flow_ok_path; eauto. Qed.

(** Where the root of a flow comes from *)
Lemma flow_root_cases : forall G p T U,
  G ⊢! p : T ⪼ U ->
  (exists x, p = pvar x /\ binds x T G) \/
  (exists p0 a T0, p = p0 • a /\ G ⊢! p0 : T0 ⪼ typ_rcd {a ⦂ T}).
Proof.
  intros G p T U H. induction H.
  - left. eauto.
  - right. eauto.
  - auto.
  - auto.
  - auto.
Qed.

(** Roots *)
Definition root_typ (T: typ) : Prop :=
  inert_typ T \/ exists q, T = {{ q }}.

Lemma root_typ_not_rcd : forall T, root_typ T -> forall D, T <> typ_rcd D.
Proof. intros T [H | [q ->]] D; intro E; subst; inversion H || discriminate. Qed.

Lemma root_typ_not_and : forall T, root_typ T -> forall A B, T <> A ∧ B.
Proof. intros T [H | [q ->]] A B; intro E; subst; inversion H || discriminate. Qed.

Lemma inert_binds : forall G x T, inert G -> binds x T G -> inert_typ T.
Proof.
  intros G x T H. induction H; intros Hb.
  - exfalso. eapply binds_empty_inv; eauto.
  - apply binds_push_inv in Hb as [[-> ->] | [Hne Hb]]; auto.
Qed.

Lemma record_typ_open_p0 : forall p V ls,
  record_typ V ls -> record_typ (open_typ_p p V) ls.
Proof. intros. apply record_typ_open_p. auto. Qed.

(** Every flow from a root is either trivial or a conjunct of the opened
    record of a [μ] root. *)
Lemma flow_shape : forall G p T U,
  G ⊢! p : T ⪼ U -> root_typ T ->
  U = T \/
  exists V ls, T = μ V /\ record_typ V ls /\ sub_conj (open_typ_p p V) U.
Proof.
  intros G p T U H. induction H; intros Hr.
  - auto.
  - auto.
  - destruct (IHprecise_flow Hr) as [E | (V & ls & -> & Hv & Hs)].
    + right. subst T. destruct Hr as [Hi | [q E]]; [| discriminate].
      inversion Hi; subst. eexists _, _. repeat split; eauto. apply sc_refl.
    + exfalso. pose proof (record_typ_open_p0 p Hv) as Ho.
      destruct (sub_conj_record Hs Ho) as [ls' Hu]. inversion Hu.
  - destruct (IHprecise_flow Hr) as [E | (V & ls & -> & Hv & Hs)].
    + exfalso. eapply root_typ_not_and; eauto.
    + right. eexists _, _. repeat split; eauto. eapply sub_conj_and_l; eauto.
  - destruct (IHprecise_flow Hr) as [E | (V & ls & -> & Hv & Hs)].
    + exfalso. eapply root_typ_not_and; eauto.
    + right. eexists _, _. repeat split; eauto. eapply sub_conj_and_r; eauto.
Qed.

(** P3: roots in inert contexts *)
Lemma flow_root_typ : forall G p T U,
  inert G -> G ⊢! p : T ⪼ U -> root_typ T.
Proof.
  intros G p T U Hi H. induction H.
  - left. eapply inert_binds; eauto.
  - specialize (IHprecise_flow Hi).
    destruct (flow_shape H IHprecise_flow) as [E | (V & ls & -> & Hv & Hs)].
    + exfalso. eapply root_typ_not_rcd; eauto.
    + pose proof (record_typ_open_p0 p Hv) as Ho.
      pose proof (record_has_dec Ho Hs) as Hd. inversion Hd; subst.
      * left. auto.
      * right. eauto.
  - auto.
  - auto.
  - auto.
Qed.

(** P5: field declarations carry root types *)
Lemma flow_field_root : forall G p T a U,
  inert G -> G ⊢! p : T ⪼ typ_rcd {a ⦂ U} -> root_typ U.
Proof.
  intros G p T a U Hi H.
  assert (G ⊢! p • a : U ⪼ U) by (apply pf_fld with (T := T); auto).
  eapply flow_root_typ; eauto.
Qed.

Lemma flow_sel_prefix : forall G p a T U,
  G ⊢! p • a : T ⪼ U -> exists T0, G ⊢! p : T0 ⪼ typ_rcd {a ⦂ T}.
Proof.
  intros G p a T U H.
  destruct (flow_root_cases H) as [(x & E & _) | (p0 & a0 & T0 & E & Hf)].
  - exfalso. eapply sel_field_nil; eauto.
  - apply sel_field_inj in E as [<- <-]. eauto.
Qed.

Arguments flow_sel_prefix {G} {p a T U} _.

(** Flows into non-conjunction, non-record types are trivial *)
Lemma flow_nonrcd : forall G p T U,
  inert G -> G ⊢! p : T ⪼ U ->
  (forall D, U <> typ_rcd D) -> (forall A B, U <> A ∧ B) -> U = T.
Proof.
  intros G p T U Hi H Hn1 Hn2.
  destruct (flow_shape H (flow_root_typ Hi H)) as [E | (V & ls & -> & Hv & Hs)];
    auto.
  exfalso. pose proof (record_typ_open_p0 p Hv) as Ho.
  destruct (sub_conj_record Hs Ho) as [ls' Hu].
  destruct (record_typ_shape Hu) as [(D & ->) | (A & D & ->)].
  - eapply Hn1; eauto.
  - eapply Hn2; eauto.
Qed.

Lemma flow_to_rcd_root : forall G p T D,
  inert G -> G ⊢! p : T ⪼ typ_rcd D ->
  exists V ls, T = μ V /\ record_typ V ls /\ sub_conj (open_typ_p p V) (typ_rcd D).
Proof.
  intros G p T D Hi H.
  destruct (flow_shape H (flow_root_typ Hi H)) as [E | S]; auto.
  exfalso. eapply root_typ_not_rcd; [eapply flow_root_typ; eauto | symmetry; eauto].
Qed.

(** P3 (a) *)
Lemma flow_to_all : forall G p T S V,
  inert G -> G ⊢! p : T ⪼ ∀(S) V -> T = ∀(S) V.
Proof.
  intros. symmetry. eapply flow_nonrcd; eauto; intros; discriminate.
Qed.

(** P3 (b) *)
Lemma flow_to_sngl : forall G p T q,
  inert G -> G ⊢! p : T ⪼ {{ q }} -> T = {{ q }}.
Proof.
  intros. symmetry. eapply flow_nonrcd; eauto; intros; discriminate.
Qed.

(** P3 (d): a flow into a [μ] type is the root itself *)
Lemma flow_to_bnd : forall G p T V',
  inert G -> G ⊢! p : T ⪼ μ V' -> T = μ V'.
Proof.
  intros. symmetry. eapply flow_nonrcd; eauto; intros; discriminate.
Qed.

Lemma flow_from_sngl : forall G p q U,
  G ⊢! p : {{ q }} ⪼ U -> U = {{ q }}.
Proof.
  intros G p q U H.
  destruct (flow_shape H (or_intror (ex_intro _ q eq_refl))) as [E | (V & ls & E & _)];
    auto. discriminate.
Qed.

(** P3 (c) *)
Lemma flow_to_rcd : forall G p T D,
  inert G -> G ⊢! p : T ⪼ typ_rcd D -> exists V, T = μ V.
Proof.
  intros. destruct (flow_to_rcd_root H H0) as (V & ls & ? & _). eauto.
Qed.

Lemma flow_to_and : forall G p T A B,
  inert G -> G ⊢! p : T ⪼ A ∧ B -> exists V, T = μ V.
Proof.
  intros G p T A B Hi H.
  destruct (flow_shape H (flow_root_typ Hi H)) as [E | (V & ls & -> & Hv & Hs)].
  - exfalso. eapply root_typ_not_and; [eapply flow_root_typ; eauto | symmetry; eauto].
  - eauto.
Qed.

(** P4: declaration uniqueness from the same root *)
Lemma flow_dec_same_root : forall G p T D1 D2,
  inert G -> G ⊢! p : T ⪼ typ_rcd D1 -> G ⊢! p : T ⪼ typ_rcd D2 ->
  label_of_dec D1 = label_of_dec D2 -> D1 = D2.
Proof.
  intros G p T D1 D2 Hi H1 H2 Hl.
  destruct (flow_to_rcd_root Hi H1) as (V & ls & -> & Hv & Hs1).
  destruct (flow_to_rcd_root Hi H2) as (V' & ls' & E & Hv' & Hs2).
  injection E as <-.
  eapply (record_unique (record_typ_open_p0 p Hv)); eauto.
Qed.

(** P2: root uniqueness *)
Lemma flow_root_unique : forall G p T U,
  inert G -> G ⊢! p : T ⪼ U -> forall T' U', G ⊢! p : T' ⪼ U' -> T = T'.
Proof.
  intros G p T U Hi H. induction H; intros T' U' H'.
  - destruct (flow_root_cases H') as [(y & E & Hb) | (p0 & a & T0 & E & Hf)].
    + inversion E; subst. eapply binds_functional; eauto.
    + exfalso. symmetry in E. eapply sel_field_nil; eauto.
  - destruct (flow_root_cases H') as [(y & E & Hb) | (p0 & a0 & T0 & E & Hf)].
    + exfalso. eapply sel_field_nil; eauto.
    + apply sel_field_inj in E as [<- <-].
      assert (T = T0) by (eapply IHprecise_flow; eauto). subst T0.
      assert (Hd : {a ⦂ U} = {a ⦂ T'}).
      { eapply flow_dec_same_root; eauto. }
      congruence.
  - eauto.
  - eauto.
  - eauto.
Qed.

Lemma flow_root_unique' : forall G p T U T' U',
  inert G -> G ⊢! p : T ⪼ U -> G ⊢! p : T' ⪼ U' -> T = T'.
Proof. intros. eapply flow_root_unique; eauto. Qed.

(** P4 *)
Lemma flow_dec_unique : forall G p T U1 U2 a,
  inert G -> G ⊢! p : T ⪼ typ_rcd {a ⦂ U1} -> G ⊢! p : T ⪼ typ_rcd {a ⦂ U2} -> U1 = U2.
Proof.
  intros. assert ({a ⦂ U1} = {a ⦂ U2}) by (eapply flow_dec_same_root; eauto).
  congruence.
Qed.

Lemma flow_dec_unique_roots : forall G p T T' U1 U2 a,
  inert G -> G ⊢! p : T ⪼ typ_rcd {a ⦂ U1} -> G ⊢! p : T' ⪼ typ_rcd {a ⦂ U2} -> U1 = U2.
Proof.
  intros. assert (T = T') by (eapply flow_root_unique; eauto). subst.
  eapply flow_dec_unique; eauto.
Qed.

Lemma flow_typ_dec_unique : forall G p T T' A S1 T1 S2 T2,
  inert G -> G ⊢! p : T ⪼ typ_rcd {A >: S1 <: T1} -> G ⊢! p : T' ⪼ typ_rcd {A >: S2 <: T2} ->
  S1 = S2 /\ T1 = T2.
Proof.
  intros. assert (T = T') by (eapply flow_root_unique; eauto). subst.
  assert ({A >: S1 <: T1} = {A >: S2 <: T2}) by (eapply flow_dec_same_root; eauto).
  injection H2. auto.
Qed.

Lemma flow_typ_dec_tight : forall G p T A S U,
  inert G -> G ⊢! p : T ⪼ typ_rcd {A >: S <: U} -> S = U.
Proof.
  intros G p T A S U Hi H.
  destruct (flow_to_rcd_root Hi H) as (V & ls & -> & Hv & Hs).
  pose proof (record_typ_open_p0 p Hv) as Ho.
  pose proof (record_has_dec Ho Hs) as Hd. inversion Hd; subst. reflexivity.
Qed.

(** P5 variants *)
Lemma flow_field_root_typ : forall G p T a U,
  inert G -> G ⊢! p : T ⪼ typ_rcd {a ⦂ U} -> inert_typ U \/ exists q, U = {{ q }}.
Proof. intros. eapply flow_field_root; eauto. Qed.

(** P9: weakening *)
Lemma flow_weaken : forall G G' p T U,
  ok (G & G') -> G ⊢! p : T ⪼ U -> G & G' ⊢! p : T ⪼ U.
Proof.
  intros G G' p T U Hok H. induction H.
  - apply pf_bind; auto. apply binds_concat_left_ok; auto.
  - apply pf_fld with (T := T). auto.
  - apply pf_open. auto.
  - eapply pf_and1. auto.
  - eapply pf_and2. auto.
Qed.

(** ** Precise typing *)

(** P6 (a) *)
Lemma ptyp_ok_path : forall G p T,
  G ⊢!! p : T -> ok G /\ exists x bs, p = p_sel (avar_f x) bs.
Proof.
  intros G p T H. induction H.
  - eapply flow_ok_path; eauto.
  - destruct IHprecise_typing2_1 as [Hok (x & bs & ->)]. split; auto.
    exists x, (a :: bs). reflexivity.
Qed.

Lemma ptyp_ok : forall G p T, G ⊢!! p : T -> ok G.
Proof. intros. eapply ptyp_ok_path; eauto. Qed.

(** P6 (e) *)
Lemma ptyp_cases : forall G p T,
  G ⊢!! p : T ->
  (exists T0, G ⊢! p : T0 ⪼ T) \/
  (exists p0 a q0 U0, p = p0 • a /\ T = {{ q0 • a }} /\
     G ⊢!! p0 : {{ q0 }} /\ G ⊢!! q0 • a : U0).
Proof.
  intros G p T H. inversion H; subst.
  - left. eauto.
  - right. eauto 10.
Qed.

(** P6 (b) *)
Lemma ptyp_sel_prefix : forall G p a T,
  G ⊢!! p • a : T -> exists U, G ⊢!! p : U.
Proof.
  intros G p a T H.
  destruct (ptyp_cases H) as [(T0 & Hf) | (p0 & a0 & q0 & U0 & E & -> & Hp & _)].
  - destruct (flow_sel_prefix Hf) as [T1 Hf1]. eexists. eapply pt2; eauto.
  - apply sel_field_inj in E as [<- <-]. eauto.
Qed.

Lemma ptyp_sngl_only_aux : forall G p T0,
  inert G -> G ⊢!! p : T0 -> forall qq, T0 = {{ qq }} ->
  forall T, G ⊢!! p : T -> exists q', T = {{ q' }}.
Proof.
  intros G p T0 Hi H. induction H; intros qq E T' H'.
  - subst. pose proof (flow_to_sngl Hi H) as E. subst.
    destruct (ptyp_cases H') as [(T1 & Hf) | (p0 & a & q0 & U0 & -> & -> & _)].
    + assert (T1 = {{ qq }}) by (eapply flow_root_unique; eauto). subst.
      exists qq. eapply flow_from_sngl; eauto.
    + eauto.
  - destruct (ptyp_cases H') as [(T1 & Hf) | (p0' & a' & q0 & U0 & E' & -> & _)].
    + exfalso. destruct (flow_sel_prefix Hf) as [T0 Hf0].
      destruct (IHprecise_typing2_1 Hi _ eq_refl _ (pt2 Hf0)) as [q' E''].
      discriminate.
    + eauto.
Qed.

(** P6 (d) *)
Lemma ptyp_sngl_only : forall G p q,
  inert G -> G ⊢!! p : {{ q }} ->
  forall T, G ⊢!! p : T -> exists q', T = {{ q' }}.
Proof. intros G p q Hi H T H'. exact (ptyp_sngl_only_aux Hi H eq_refl H'). Qed.

Lemma ptyp_sngl_unique_aux : forall G p T0,
  inert G -> G ⊢!! p : T0 -> forall qq, T0 = {{ qq }} ->
  forall q', G ⊢!! p : {{ q' }} -> qq = q'.
Proof.
  intros G p T0 Hi H. induction H; intros qq E q' H'.
  - subst. pose proof (flow_to_sngl Hi H) as E. subst.
    destruct (ptyp_cases H') as [(T1 & Hf) | (p0 & a & q0 & U0 & -> & E' & Hp & _)].
    + pose proof (flow_to_sngl Hi Hf) as E1. subst.
      assert ({{ qq }} = {{ q' }}) by (eapply flow_root_unique; eauto).
      congruence.
    + exfalso. destruct (flow_sel_prefix H) as [T2 Hf0].
      destruct (ptyp_sngl_only Hi Hp (pt2 Hf0)) as [q2 E2]. discriminate.
  - destruct (ptyp_cases H') as [(T1 & Hf) | (p0' & a' & q0 & U0 & E' & E'' & Hp & _)].
    + exfalso. destruct (flow_sel_prefix Hf) as [T2 Hf0].
      destruct (ptyp_sngl_only Hi H (pt2 Hf0)) as [q2 E2]. discriminate.
    + apply sel_field_inj in E' as [<- <-].
      assert (q = q0) by (eapply IHprecise_typing2_1; eauto). subst q0.
      injection E as <-. injection E'' as <-. reflexivity.
Qed.

(** P6 (c) *)
Lemma ptyp_sngl_unique : forall G p q q',
  inert G -> G ⊢!! p : {{ q }} -> G ⊢!! p : {{ q' }} -> q = q'.
Proof. intros G p q q' Hi H H'. exact (ptyp_sngl_unique_aux Hi H eq_refl H'). Qed.

(** P6 (d), converse direction: a path with a non-singleton precise type has no
    singleton precise type *)
Lemma ptyp_nonsngl_no_sngl : forall G p T q,
  inert G -> G ⊢!! p : T -> (forall q', T <> {{ q' }}) -> ~ G ⊢!! p : {{ q }}.
Proof.
  intros G p T q Hi H Hn H'.
  destruct (ptyp_sngl_only Hi H' H) as [q' E]. eapply Hn; eauto.
Qed.

(** P7: precise typing of a variable is a flow from its binding *)
Lemma ptyp_var_flow : forall G x T T0,
  binds x T G -> G ⊢!! pvar x : T0 -> G ⊢! pvar x : T ⪼ T0.
Proof.
  intros G x T T0 Hb H.
  destruct (ptyp_cases H) as [(T1 & Hf) | (p0 & a & q0 & U0 & E & _)].
  - destruct (flow_root_cases Hf) as [(y & E & Hb') | (p0 & a & T2 & E & _)].
    + injection E as <-.
      assert (T = T1) by (eapply binds_functional; eauto). subst. auto.
    + exfalso. symmetry in E. eapply sel_field_nil; eauto.
  - exfalso. symmetry in E. eapply sel_field_nil; eauto.
Qed.

Lemma ptyp_var_all : forall G x S V T0,
  binds x (∀(S) V) G -> G ⊢!! pvar x : T0 -> T0 = ∀(S) V.
Proof.
  intros G x S V T0 Hb H.
  pose proof (ptyp_var_flow Hb H) as Hf.
  destruct (flow_shape Hf (or_introl (inert_typ_all S V))) as [E | (V' & ls & E & _)];
    auto. discriminate.
Qed.

Lemma ptyp_var_sngl : forall G x q T0,
  binds x ({{ q }}) G -> G ⊢!! pvar x : T0 -> T0 = {{ q }}.
Proof.
  intros G x q T0 Hb H.
  pose proof (ptyp_var_flow Hb H) as Hf. eapply flow_from_sngl; eauto.
Qed.

(** P8 *)
Lemma ptyp_all_unique : forall G p S1 V1 S2 V2,
  inert G -> G ⊢!! p : ∀(S1) V1 -> G ⊢!! p : ∀(S2) V2 -> S1 = S2 /\ V1 = V2.
Proof.
  intros G p S1 V1 S2 V2 Hi H1 H2.
  destruct (ptyp_cases H1) as [(T1 & Hf1) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  destruct (ptyp_cases H2) as [(T2 & Hf2) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  pose proof (flow_to_all Hi Hf1). pose proof (flow_to_all Hi Hf2). subst.
  assert (∀(S1) V1 = ∀(S2) V2) by (eapply flow_root_unique; eauto).
  injection H as <- <-. auto.
Qed.

Lemma ptyp_bnd_unique : forall G p V1 V2,
  inert G -> G ⊢!! p : μ V1 -> G ⊢!! p : μ V2 -> V1 = V2.
Proof.
  intros G p V1 V2 Hi H1 H2.
  destruct (ptyp_cases H1) as [(T1 & Hf1) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  destruct (ptyp_cases H2) as [(T2 & Hf2) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  pose proof (flow_to_bnd Hi Hf1). pose proof (flow_to_bnd Hi Hf2). subst.
  assert (μ V1 = μ V2) by (eapply flow_root_unique; eauto).
  injection H as <-. auto.
Qed.

Lemma ptyp_fld_unique : forall G p a U1 U2,
  inert G -> G ⊢!! p : typ_rcd {a ⦂ U1} -> G ⊢!! p : typ_rcd {a ⦂ U2} -> U1 = U2.
Proof.
  intros G p a U1 U2 Hi H1 H2.
  destruct (ptyp_cases H1) as [(T1 & Hf1) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  destruct (ptyp_cases H2) as [(T2 & Hf2) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  eapply flow_dec_unique_roots; eauto.
Qed.

Lemma ptyp_typ_dec_unique : forall G p A S1 T1 S2 T2,
  inert G -> G ⊢!! p : typ_rcd {A >: S1 <: T1} -> G ⊢!! p : typ_rcd {A >: S2 <: T2} ->
  S1 = S2 /\ T1 = T2.
Proof.
  intros G p A S1 T1 S2 T2 Hi H1 H2.
  destruct (ptyp_cases H1) as [(T3 & Hf1) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  destruct (ptyp_cases H2) as [(T4 & Hf2) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  eapply flow_typ_dec_unique; eauto.
Qed.

Lemma ptyp_typ_dec_tight : forall G p A S U,
  inert G -> G ⊢!! p : typ_rcd {A >: S <: U} -> S = U.
Proof.
  intros G p A S U Hi H.
  destruct (ptyp_cases H) as [(T3 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  eapply flow_typ_dec_tight; eauto.
Qed.

(** P9: weakening of precise typing *)
Lemma ptyp_weaken : forall G G' p T,
  ok (G & G') -> G ⊢!! p : T -> G & G' ⊢!! p : T.
Proof.
  intros G G' p T Hok H. induction H.
  - eapply pt2. apply flow_weaken; eauto.
  - eapply pt2_sngl_trans; eauto.
Qed.

(** P10 *)
Lemma wf_push_inv : forall G x T, wf (G & x ~ T) -> wf G.
Proof.
  intros G x T H. inversion H; subst.
  - exfalso. eapply empty_push_inv; eauto.
  - apply eq_push_inv in H0 as (_ & _ & <-). auto.
Qed.


(** Tight typing/subtyping (paths only) -- DEFINITIONS (final). *)

Inductive ty_trm_t : ctx -> trm -> typ -> Prop :=
| ty_prec_t : forall G p T, G ⊢!! p : T -> ty_trm_t G (trm_path p) T
| ty_sngl_t : forall G p q T,
    ty_trm_t G (trm_path p) {{ q }} -> ty_trm_t G (trm_path q) T -> ty_trm_t G (trm_path p) T
| ty_path_elim_t : forall G p q a T,
    ty_trm_t G (trm_path p) {{ q }} -> ty_trm_t G (trm_path q•a) T -> ty_trm_t G (trm_path p•a) {{ q•a }}
| ty_rcd_intro_t : forall G p a T,
    ty_trm_t G (trm_path p•a) T -> ty_trm_t G (trm_path p) (typ_rcd { a ⦂ T })
| ty_new_elim_t : forall G p a T,
    ty_trm_t G (trm_path p) (typ_rcd { a ⦂ T }) -> ty_trm_t G (trm_path p•a) T
| ty_rec_intro_t : forall G p T,
    ty_trm_t G (trm_path p) (open_typ_p p T) -> ty_trm_t G (trm_path p) (μ T)
| ty_rec_elim_t : forall G p T,
    ty_trm_t G (trm_path p) (μ T) -> ty_trm_t G (trm_path p) (open_typ_p p T)
| ty_and_intro_t : forall G p T U,
    ty_trm_t G (trm_path p) T -> ty_trm_t G (trm_path p) U -> ty_trm_t G (trm_path p) (T ∧ U)
| ty_sub_t : forall G p T U,
    ty_trm_t G (trm_path p) T -> subtyp_t G T U -> ty_trm_t G (trm_path p) U
with subtyp_t : ctx -> typ -> typ -> Prop :=
| subtyp_top_t : forall G T, subtyp_t G T typ_top
| subtyp_bot_t : forall G T, subtyp_t G typ_bot T
| subtyp_refl_t : forall G T, subtyp_t G T T
| subtyp_trans_t : forall G S T U, subtyp_t G S T -> subtyp_t G T U -> subtyp_t G S U
| subtyp_and11_t : forall G T U, subtyp_t G (T ∧ U) T
| subtyp_and12_t : forall G T U, subtyp_t G (T ∧ U) U
| subtyp_and2_t : forall G S T U, subtyp_t G S T -> subtyp_t G S U -> subtyp_t G S (T ∧ U)
| subtyp_fld_t : forall G T U a, subtyp_t G T U -> subtyp_t G (typ_rcd { a ⦂ T }) (typ_rcd { a ⦂ U })
| subtyp_typ_t : forall G S1 S2 T1 T2 A,
    subtyp_t G S2 S1 -> subtyp_t G T1 T2 ->
    subtyp_t G (typ_rcd { A >: S1 <: T1 }) (typ_rcd { A >: S2 <: T2 })
| subtyp_sngl_pq_t : forall G p q T T' U,
    ty_trm_t G (trm_path p) {{ q }} -> ty_trm_t G (trm_path q) U -> repl_typ p q T T' ->
    subtyp_t G T T'
| subtyp_sngl_qp_t : forall G p q T T' U,
    ty_trm_t G (trm_path p) {{ q }} -> ty_trm_t G (trm_path q) U -> repl_typ q p T T' ->
    subtyp_t G T T'
| subtyp_sel2_t : forall G q T0 A S T,
    G ⊢! q : T0 ⪼ typ_rcd { A >: S <: T } -> subtyp_t G S (q ↓ A)
| subtyp_sel1_t : forall G q T0 A S T,
    G ⊢! q : T0 ⪼ typ_rcd { A >: S <: T } -> subtyp_t G (q ↓ A) T
| subtyp_all_t : forall (L : fset var) G S1 T1 S2 T2,
    G ⊢ S2 <: S1 ->
    (forall x, x \notin L -> G & x ~ S2 ⊢ open_typ x T1 <: open_typ x T2) ->
    subtyp_t G (∀(S1) T1) (∀(S2) T2).

Notation "G '⊢#t' p ':' T" := (ty_trm_t G (trm_path p) T) (at level 40, p at level 59).
Notation "G '⊢#s' T '<:' U" := (subtyp_t G T U) (at level 40, T at level 59).

(** chains of precise singleton steps *)
Inductive sngl_chain (G: ctx) : path -> path -> Prop :=
| sch_refl : forall p, sngl_chain G p p
| sch_step : forall p q r, G ⊢!! p : {{ q }} -> sngl_chain G q r -> sngl_chain G p r.

(** * CoreInv: tight -> invertible theory for paths *)

Scheme ci_ty_trm_t_ind := Induction for ty_trm_t Sort Prop
  with ci_subtyp_t_ind := Induction for subtyp_t Sort Prop.
Combined Scheme ci_tight_mutind from ci_ty_trm_t_ind, ci_subtyp_t_ind.

(** ** Part 1: precise typing implies general typing; tight_to_general *)

Lemma ci_flow_general : forall G p T U, G ⊢! p : T ⪼ U -> G ⊢ trm_path p : U.
Proof.
  intros G p T U H. induction H.
  - apply ty_var; auto.
  - apply ty_new_elim; auto.
  - apply ty_rec_elim; auto.
  - eapply ty_sub; [eauto | apply subtyp_and11].
  - eapply ty_sub; [eauto | apply subtyp_and12].
Qed.

Lemma ci_ptyp_general : forall G p T, G ⊢!! p : T -> G ⊢ trm_path p : T.
Proof.
  intros G p T H. induction H.
  - eapply ci_flow_general; eauto.
  - eapply ty_path_elim; eauto.
Qed.

Lemma tight_to_general : forall G,
  (forall t T, ty_trm_t G t T -> G ⊢ t : T) /\ (forall S T, subtyp_t G S T -> G ⊢ S <: T).
Proof.
  intros G.
  assert (H: (forall G t T, ty_trm_t G t T -> G ⊢ t : T) /\
             (forall G S T, subtyp_t G S T -> G ⊢ S <: T)).
  { apply ci_tight_mutind; intros.
    - apply ci_ptyp_general; auto.
    - eapply ty_sngl; eauto.
    - eapply ty_path_elim; eauto.
    - apply ty_rcd_intro; auto.
    - apply ty_new_elim; auto.
    - apply ty_rec_intro; auto.
    - apply ty_rec_elim; auto.
    - apply ty_and_intro; auto.
    - eapply ty_sub; eauto.
    - apply subtyp_top.
    - apply subtyp_bot.
    - apply subtyp_refl.
    - eapply subtyp_trans; eauto.
    - apply subtyp_and11.
    - apply subtyp_and12.
    - apply subtyp_and2; auto.
    - apply subtyp_fld; auto.
    - apply subtyp_typ; auto.
    - eapply subtyp_sngl_pq; eauto.
    - eapply subtyp_sngl_qp; eauto.
    - eapply subtyp_sel2. eapply ci_flow_general; eauto.
    - eapply subtyp_sel1. eapply ci_flow_general; eauto.
    - eapply subtyp_all; eauto. }
  destruct H as [H1 H2]. split; [intros; eapply H1 | intros; eapply H2]; eauto.
Qed.

(** ** Part 2: paths, chains of precise singleton steps *)

Definition ci_typed (G: ctx) (p: path) : Prop := exists U, G ⊢!! p : U.
Definition ci_term (G: ctx) (p: path) : Prop := forall q, ~ G ⊢!! p : {{ q }}.
Definition ci_meet (G: ctx) (x y: path) : Prop := exists e, sngl_chain G x e /\ sngl_chain G y e.
Definition ci_eq (G: ctx) (a b: path) : Prop :=
  ci_typed G a /\ ci_typed G b /\ ci_meet G a b /\
  (G ⊢ trm_path a : {{ b }} \/ G ⊢ trm_path b : {{ a }} \/ a = b).

Definition ci_ctx (G: ctx) : Prop := inert G /\ ok G.

Lemma ci_sel_fields_nil : forall p, p •• nil = p.
Proof. intros [x bs]. reflexivity. Qed.

Lemma ci_sel_fields_cons : forall p b bs, p •• (b :: bs) = (p •• bs) • b.
Proof. intros [x bs0] b bs. reflexivity. Qed.

Lemma ci_inert_push_inv : forall G x T, inert (G & x ~ T) -> inert G.
Proof.
  intros G x T H. inversion H; subst.
  - exfalso. eapply empty_push_inv; eauto.
  - apply eq_push_inv in H0 as (_ & _ & <-). auto.
Qed.

Lemma ci_flow_root_binds : forall G p T U,
  G ⊢! p : T ⪼ U -> exists y bs T0, p = p_sel (avar_f y) bs /\ binds y T0 G.
Proof.
  intros G p T U H. induction H.
  - exists x, (@nil trm_label), T. split; auto.
  - destruct IHprecise_flow as (y & bs & T0 & -> & Hb). exists y, (a :: bs), T0. split; auto.
  - auto.
  - auto.
  - auto.
Qed.

Lemma ci_flow_strengthen : forall G x T0 p T U,
  G & x ~ T0 ⊢! p : T ⪼ U -> forall y bs, p = p_sel (avar_f y) bs -> y <> x ->
  G ⊢! p : T ⪼ U.
Proof.
  intros G x T0 p T U H. remember (G & x ~ T0) as GG eqn:EG.
  induction H; intros y bs E Hne; subst.
  - inversion E; subst. apply pf_bind.
    + apply ok_push_inv in H. tauto.
    + eapply binds_push_neq_inv; eauto.
  - destruct p as [a0 bs0]. simpl in E. inversion E; subst.
    eapply pf_fld. eapply IHprecise_flow; eauto.
  - apply pf_open. eapply IHprecise_flow; eauto.
  - eapply pf_and1. eapply IHprecise_flow; eauto.
  - eapply pf_and2. eapply IHprecise_flow; eauto.
Qed.

Lemma ci_wf_flow : forall G, wf G -> inert G -> forall p q,
  G ⊢! p : {{ q }} ⪼ {{ q }} -> exists U, G ⊢!! q : U.
Proof.
  intros G Hw. induction Hw; intros Hi p q Hf.
  - destruct (ci_flow_root_binds Hf) as (y & bs & T0 & _ & Hb).
    exfalso. eapply binds_empty_inv; eauto.
  - destruct (flow_path Hf) as (y & bs & ->).
    destruct (classicT (y = x)) as [-> | Hne].
    + eauto.
    + pose proof (ci_flow_strengthen Hf eq_refl Hne) as Hf'.
      destruct (IHHw (ci_inert_push_inv Hi) _ _ Hf') as [U HU].
      exists U. apply (ptyp_weaken (G' := x ~ T)); auto.
      eapply flow_ok; eauto.
Qed.

(** P1: targets of precise singleton steps are precisely typed *)
Lemma ci_ptyp_target : forall G p q, inert G -> wf G ->
  G ⊢!! p : {{ q }} -> exists U, G ⊢!! q : U.
Proof.
  intros G p q Hi Hw H.
  destruct (ptyp_cases H) as [(T0 & Hf) | (p0 & a & q0 & U0 & E & E' & Hp & Hq)].
  - pose proof (flow_to_sngl Hi Hf) as ->. eapply ci_wf_flow; eauto.
  - injection E' as E''. subst. eauto.
Qed.

Lemma ci_chain_trans : forall G a b c, sngl_chain G a b -> sngl_chain G b c -> sngl_chain G a c.
Proof.
  intros G a b c H. induction H; intros; auto.
  eapply sch_step; eauto.
Qed.

Lemma ci_chain_one : forall G a b, G ⊢!! a : {{ b }} -> sngl_chain G a b.
Proof. intros. eapply sch_step; eauto. apply sch_refl. Qed.

Lemma ci_chain_snoc : forall G a b c, sngl_chain G a b -> G ⊢!! b : {{ c }} -> sngl_chain G a c.
Proof. intros. eapply ci_chain_trans; eauto. apply ci_chain_one; auto. Qed.

Lemma ci_chain_det : forall G, inert G -> forall a b c,
  sngl_chain G a b -> sngl_chain G a c -> sngl_chain G b c \/ sngl_chain G c b.
Proof.
  intros G Hi a b c H. induction H; intros H2.
  - left. auto.
  - inversion H2; subst.
    + right. eapply sch_step; eauto.
    + assert (q = q0) by (eapply ptyp_sngl_unique; eauto). subst. eauto.
Qed.

Lemma ci_term_chain : forall G r e, ci_term G r -> sngl_chain G r e -> e = r.
Proof.
  intros G r e Ht H. inversion H; subst; auto.
  exfalso. eapply Ht; eauto.
Qed.

Lemma ci_meet_refl : forall G x, ci_meet G x x.
Proof. intros. exists x. split; apply sch_refl. Qed.

Lemma ci_meet_symm : forall G x y, ci_meet G x y -> ci_meet G y x.
Proof. intros G x y (e & H1 & H2). exists e. auto. Qed.

Lemma ci_meet_trans : forall G, inert G -> forall x y z,
  ci_meet G x y -> ci_meet G y z -> ci_meet G x z.
Proof.
  intros G Hi x y z (e1 & H1 & H2) (e2 & H3 & H4).
  destruct (ci_chain_det Hi H2 H3) as [H | H].
  - exists e2. split; auto. eapply ci_chain_trans; eauto.
  - exists e1. split; auto. eapply ci_chain_trans; eauto.
Qed.

Lemma ci_meet_chain : forall G x y, sngl_chain G x y -> ci_meet G x y.
Proof. intros. exists y. split; auto. apply sch_refl. Qed.

Lemma ci_meet_step : forall G, inert G -> forall x x1 y,
  G ⊢!! x : {{ x1 }} -> ci_meet G x y -> ci_meet G x1 y.
Proof.
  intros G Hi x x1 y Hs Hm.
  eapply ci_meet_trans; eauto.
  apply ci_meet_symm. apply ci_meet_chain. apply ci_chain_one; auto.
Qed.

Lemma ci_meet_term : forall G, inert G -> forall a b r,
  ci_term G r -> ci_meet G a b -> sngl_chain G a r -> sngl_chain G b r.
Proof.
  intros G Hi a b r Ht (e & H1 & H2) H3.
  destruct (ci_chain_det Hi H1 H3) as [H | H].
  - eapply ci_chain_trans; eauto.
  - assert (e = r) by (eapply ci_term_chain; eauto). subst. auto.
Qed.

Lemma ci_typed_sngl : forall G p q, G ⊢!! p : {{ q }} -> ci_typed G p.
Proof. intros. exists ({{ q }}). auto. Qed.

Lemma ci_nonsngl_term : forall G, inert G -> forall p T,
  G ⊢!! p : T -> (forall q, T <> {{ q }}) -> ci_term G p.
Proof.
  intros G Hi p T H Hn q Hs. exact (ptyp_nonsngl_no_sngl Hi H Hn Hs).
Qed.

(** typed targets of chains *)
Lemma ci_chain_target : forall G, inert G -> wf G -> forall p q,
  sngl_chain G p q -> p = q \/ ci_typed G q.
Proof.
  intros G Hi Hw p q H. induction H.
  - left. auto.
  - right. destruct IHsngl_chain as [<- | HT].
    + eapply ci_ptyp_target; eauto.
    + auto.
Qed.

(** selection along a singleton step *)
Lemma ci_sngl_sel_fwd : forall G, inert G -> forall x y a U,
  G ⊢!! x : {{ y }} -> G ⊢!! x • a : U ->
  G ⊢!! x • a : {{ y • a }} /\ ci_typed G (y • a).
Proof.
  intros G Hi x y a U Hx Hxa.
  destruct (ptyp_cases Hxa) as [(T0 & Hf) | (p0 & a0 & q0 & U0 & E & E' & Hp & Hq)].
  - exfalso. destruct (flow_sel_prefix Hf) as [T1 Hf1].
    destruct (ptyp_sngl_only Hi Hx (pt2 Hf1)) as [q' E]. discriminate.
  - apply sel_field_inj in E as [<- <-].
    assert (y = q0) by (eapply ptyp_sngl_unique; eauto). subst.
    split; [| exists U0; auto]. apply pt2_sngl_trans with (U := U0); auto.
Qed.


Arguments ci_sngl_sel_fwd {G} Hi {x y a U} _ _.
Lemma ci_chain_fwd1 : forall G, inert G -> forall x y a,
  sngl_chain G x y -> ci_typed G (x • a) ->
  sngl_chain G (x • a) (y • a) /\ ci_typed G (y • a).
Proof.
  intros G Hi x y a H. induction H; intros Ht.
  - split; auto. apply sch_refl.
  - destruct Ht as [U Ht].
    destruct (ci_sngl_sel_fwd Hi H Ht) as [H1 H2].
    destruct (IHsngl_chain H2) as [H3 H4]. split; auto.
    eapply sch_step; eauto.
Qed.

Lemma ci_chain_back1 : forall G x y a,
  sngl_chain G x y -> ci_typed G (y • a) ->
  sngl_chain G (x • a) (y • a) /\ ci_typed G (x • a).
Proof.
  intros G x y a H. induction H; intros Ht.
  - split; auto. apply sch_refl.
  - destruct (IHsngl_chain Ht) as [H1 H2]. destruct H2 as [U HU].
    assert (G ⊢!! p • a : {{ q • a }}) by (eapply pt2_sngl_trans; eauto).
    split. + eapply sch_step; eauto. + eapply ci_typed_sngl; eauto.
Qed.

Lemma ci_chain_fwd_bs : forall G, inert G -> forall x y bs,
  sngl_chain G x y -> ci_typed G (x •• bs) ->
  sngl_chain G (x •• bs) (y •• bs) /\ (bs <> nil -> ci_typed G (y •• bs)).
Proof.
  intros G Hi x y bs H. induction bs as [|b bs IHbs]; intros Ht.
  - rewrite !ci_sel_fields_nil in *. split; auto. intro E. congruence.
  - rewrite ci_sel_fields_cons in Ht. rewrite !ci_sel_fields_cons.
    assert (ci_typed G (x •• bs)) as Hp.
    { destruct Ht as [U HU]. eapply ptyp_sel_prefix; eauto. }
    destruct (IHbs Hp) as [H1 _].
    destruct (ci_chain_fwd1 Hi (x := x •• bs) (y := y •• bs) b H1 Ht) as [H3 H4].
    split; auto.
Qed.

Lemma ci_chain_back_bs : forall G x y bs,
  sngl_chain G x y -> ci_typed G (y •• bs) ->
  sngl_chain G (x •• bs) (y •• bs) /\ ci_typed G (x •• bs).
Proof.
  intros G x y bs H. induction bs as [|b bs IHbs]; intros Ht.
  - rewrite !ci_sel_fields_nil in *. split; auto.
    inversion H; subst; auto. eapply ci_typed_sngl; eauto.
  - rewrite ci_sel_fields_cons in Ht. rewrite !ci_sel_fields_cons.
    assert (ci_typed G (y •• bs)) as Hp.
    { destruct Ht as [U HU]. eapply ptyp_sel_prefix; eauto. }
    destruct (IHbs Hp) as [H1 H2].
    exact (ci_chain_back1 (x := x •• bs) (y := y •• bs) b H1 Ht).
Qed.

Lemma ci_meet_sels : forall G, inert G -> forall x y bs,
  ci_meet G x y -> ci_typed G (x •• bs) ->
  ci_meet G (x •• bs) (y •• bs) /\ (bs <> nil -> ci_typed G (y •• bs)).
Proof.
  intros G Hi x y bs Hm Ht. destruct bs as [|b bs0].
  - rewrite !ci_sel_fields_nil. split; auto. intro E. congruence.
  - destruct Hm as (e & H1 & H2).
    destruct (ci_chain_fwd_bs Hi (b :: bs0) H1 Ht) as [H3 H4].
    assert (Hte : ci_typed G (e •• (b :: bs0))) by (apply H4; discriminate).
    destruct (ci_chain_back_bs (b :: bs0) H2 Hte) as [H5 H6].
    split.
    + exists (e •• (b :: bs0)). split; auto.
    + intros _. exact H6.
Qed.

Lemma ci_meet_sel_step : forall G, inert G -> forall x x1 y a,
  G ⊢!! x : {{ x1 }} -> ci_meet G x y -> ci_typed G (y • a) ->
  G ⊢!! x • a : {{ x1 • a }}.
Proof.
  intros G Hi x x1 y a Hs Hm Ht.
  pose proof (ci_meet_step Hi Hs Hm) as H1.
  pose proof (ci_meet_symm H1) as H2.
  assert (ci_typed G (y •• (a :: nil))) as Ht' by exact Ht.
  destruct (ci_meet_sels Hi (a :: nil) H2 Ht') as [_ H3].
  assert (Hty : ci_typed G (x1 •• (a :: nil))) by (apply H3; discriminate).
  destruct Hty as [U HU]. change (G ⊢!! x1 • a : U) in HU.
  eapply pt2_sngl_trans; eauto.
Qed.

(** congruence closure of the precise singleton steps (no typing side conditions) *)
Inductive ci_cc (G: ctx) : path -> path -> Prop :=
| ci_cc_refl : forall p, ci_cc G p p
| ci_cc_symm : forall p q, ci_cc G p q -> ci_cc G q p
| ci_cc_trans : forall p q r, ci_cc G p q -> ci_cc G q r -> ci_cc G p r
| ci_cc_step : forall p q, G ⊢!! p : {{ q }} -> ci_cc G p q
| ci_cc_sel : forall p q a, ci_cc G p q -> ci_cc G (p • a) (q • a).

Lemma ci_cc_chain : forall G p q, sngl_chain G p q -> ci_cc G p q.
Proof.
  intros G p q H. induction H.
  - apply ci_cc_refl.
  - eapply ci_cc_trans; [apply ci_cc_step; eauto | auto].
Qed.

Lemma ci_cc_meet : forall G p q, ci_meet G p q -> ci_cc G p q.
Proof.
  intros G p q (e & H1 & H2).
  eapply ci_cc_trans; [apply ci_cc_chain; exact H1 | apply ci_cc_symm; apply ci_cc_chain; exact H2].
Qed.

Lemma ci_cc_sels : forall G p q bs, ci_cc G p q -> ci_cc G (p •• bs) (q •• bs).
Proof.
  intros G p q bs H. induction bs as [|b bs IHbs].
  - rewrite !ci_sel_fields_nil. auto.
  - rewrite !ci_sel_fields_cons. apply ci_cc_sel. auto.
Qed.

(** ** Part 3: invertible subtyping [ci_sub] and invertible typing [ci_inv] *)

Inductive ci_sub (G: ctx) : typ -> typ -> Prop :=
| ci_cs_top : forall T, ci_sub G T typ_top
| ci_cs_bot : forall T, ci_sub G typ_bot T
| ci_cs_refl : forall T, ci_sub G T T
| ci_cs_trans : forall S T U, ci_sub G S T -> ci_sub G T U -> ci_sub G S U
| ci_cs_and11 : forall T U, ci_sub G (T ∧ U) T
| ci_cs_and12 : forall T U, ci_sub G (T ∧ U) U
| ci_cs_and2 : forall S T U, ci_sub G S T -> ci_sub G S U -> ci_sub G S (T ∧ U)
| ci_cs_fld : forall T U a, ci_sub G T U -> ci_sub G (typ_rcd { a ⦂ T }) (typ_rcd { a ⦂ U })
| ci_cs_typ : forall S1 S2 T1 T2 A,
    ci_sub G S2 S1 -> ci_sub G T1 T2 ->
    ci_sub G (typ_rcd { A >: S1 <: T1 }) (typ_rcd { A >: S2 <: T2 })
| ci_cs_sngl : forall a b T T', ci_eq G a b -> repl_typ a b T T' -> ci_sub G T T'
| ci_cs_sel2 : forall q T0 A S T,
    G ⊢! q : T0 ⪼ typ_rcd { A >: S <: T } -> ci_sub G S (q ↓ A)
| ci_cs_sel1 : forall q T0 A S T,
    G ⊢! q : T0 ⪼ typ_rcd { A >: S <: T } -> ci_sub G (q ↓ A) T
| ci_cs_all : forall (L : fset var) S1 T1 S2 T2,
    G ⊢ S2 <: S1 ->
    (forall x, x \notin L -> G & x ~ S2 ⊢ open_typ x T1 <: open_typ x T2) ->
    ci_sub G (∀(S1) T1) (∀(S2) T2).

Inductive ci_inv (G: ctx) : path -> typ -> Prop :=
| ci_prec : forall p T, G ⊢!! p : T -> ci_inv G p T
| ci_sngl : forall p q T, G ⊢!! p : {{ q }} -> ci_inv G q T -> ci_inv G p T
| ci_sngl_cc : forall p y,
    (exists p1, G ⊢!! p : {{ p1 }}) -> ci_cc G p y -> (ci_typed G y -> ci_meet G p y) ->
    ci_inv G p {{ y }}
| ci_top : forall p, ci_typed G p -> ci_inv G p typ_top
| ci_and : forall p T U, ci_inv G p T -> ci_inv G p U -> ci_inv G p (T ∧ U)
| ci_rcd : forall p a T, ci_inv G (p • a) T -> ci_inv G p (typ_rcd { a ⦂ T })
| ci_fld : forall p a T U,
    ci_inv G p (typ_rcd { a ⦂ T }) -> ci_sub G T U -> ci_inv G p (typ_rcd { a ⦂ U })
| ci_typ : forall p A S T S' T',
    ci_inv G p (typ_rcd { A >: S <: T }) -> ci_sub G S' S -> ci_sub G T T' ->
    ci_inv G p (typ_rcd { A >: S' <: T' })
| ci_all : forall (L : fset var) p S T S' T',
    ci_inv G p (∀(S) T) -> G ⊢ S' <: S ->
    (forall z, z \notin L -> G & z ~ S' ⊢ open_typ z T <: open_typ z T') ->
    ci_inv G p (∀(S') T')
| ci_bnd : forall p T, ci_inv G p (open_typ_p p T) -> ci_inv G p (μ T)
| ci_sel : forall p r r' T0 A P,
    sngl_chain G r r' -> G ⊢! r' : T0 ⪼ typ_rcd { A >: P <: P } ->
    ci_inv G p P -> ci_inv G p (r ↓ A).

(** precise types are never [⊤], [⊥] or type paths *)
Lemma ci_flow_root_like : forall G p T0 T, inert G -> G ⊢! p : T0 ⪼ T ->
  (forall D, T <> typ_rcd D) -> (forall A B, T <> A ∧ B) -> root_typ T.
Proof.
  intros G p T0 T Hi Hf H1 H2.
  assert (T = T0) by (eapply flow_nonrcd; eauto). subst. eapply flow_root_typ; eauto.
Qed.

Lemma ci_ptyp_not_top : forall G p, inert G -> ~ G ⊢!! p : typ_top.
Proof.
  intros G p Hi H. destruct (ptyp_cases H) as [(T0 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  destruct (@ci_flow_root_like _ _ _ _ Hi Hf) as [HR | [q E]];
    try (intros; discriminate); inversion HR || discriminate.
Qed.
Lemma ci_ptyp_not_bot : forall G p, inert G -> ~ G ⊢!! p : typ_bot.
Proof.
  intros G p Hi H. destruct (ptyp_cases H) as [(T0 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  destruct (@ci_flow_root_like _ _ _ _ Hi Hf) as [HR | [q E]];
    try (intros; discriminate); inversion HR || discriminate.
Qed.
Lemma ci_ptyp_not_path : forall G p r A, inert G -> ~ G ⊢!! p : r ↓ A.
Proof.
  intros G p r A Hi H. destruct (ptyp_cases H) as [(T0 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  destruct (@ci_flow_root_like _ _ _ _ Hi Hf) as [HR | [q E]];
    try (intros; discriminate); inversion HR || discriminate.
Qed.

(** ** Part 4: basic lemmas about [ci_inv] *)

Lemma ci_inv_typed : forall G p T, ci_inv G p T -> ci_typed G p.
Proof.
  intros G p T H. induction H; auto.
  - exists T; auto.
  - eapply ci_typed_sngl; eauto.
  - destruct H as (p1 & Hs). eapply ci_typed_sngl; eauto.
  - destruct IHci_inv as [U HU]. eapply ptyp_sel_prefix in HU. auto.
Qed.

Lemma ci_chain_inv : forall G p q T, sngl_chain G p q -> ci_inv G q T -> ci_inv G p T.
Proof.
  intros G p q T H. induction H; intros; auto.
  eapply ci_sngl; eauto.
Qed.

Lemma ci_inv_sngl_chain : forall G p1 e, sngl_chain G p1 e -> forall p,
  G ⊢!! p : {{ p1 }} -> ci_inv G p {{ e }}.
Proof.
  intros G p1 e H. induction H; intros p0 Hp.
  - apply ci_prec; auto.
  - eapply ci_sngl; eauto.
Qed.

(** inversion for singleton types: a first step, a congruence, and chains if the target is typed *)
Lemma ci_inv_sngl : forall G, inert G -> forall p y,
  ci_inv G p {{ y }} ->
  (exists p1, G ⊢!! p : {{ p1 }}) /\ ci_cc G p y /\ (ci_typed G y -> ci_meet G p y).
Proof.
  intros G Hi p y H. remember ({{ y }}) as T eqn:E. revert y E.
  induction H; intros y0 E; try discriminate E.
  - subst. split; [eauto | split].
    + apply ci_cc_step; auto.
    + intros _. apply ci_meet_chain. apply ci_chain_one; auto.
  - destruct (IHci_inv _ E) as (_ & Hc & Hm).
    split; [eauto | split].
    + eapply ci_cc_trans; [apply ci_cc_step; eauto | auto].
    + intros Ht. eapply (ci_meet_trans Hi (y := q)); [apply ci_meet_chain; apply ci_chain_one; auto | apply Hm; auto].
  - injection E as <-. auto.
Qed.

Lemma ci_inv_and : forall G, inert G -> forall p T U,
  ci_inv G p (T ∧ U) -> ci_inv G p T /\ ci_inv G p U.
Proof.
  intros G Hi p T U H. remember (T ∧ U) as V eqn:E. revert T U E.
  induction H; intros Ta Ub E; try discriminate E.
  - subst. destruct (ptyp_cases H) as [(T1 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
    split; apply ci_prec; eapply pt2; [eapply pf_and1 | eapply pf_and2]; eauto.
  - destruct (IHci_inv _ _ E) as [H1 H2]. split; eapply ci_sngl; eauto.
  - injection E as <- <-. auto.
Qed.

Lemma ci_inv_not_bot : forall G, inert G -> forall p, ~ ci_inv G p typ_bot.
Proof.
  intros G Hi p H. remember typ_bot as V eqn:E.
  induction H; try discriminate E.
  - subst. eapply ci_ptyp_not_bot; eauto.
  - auto.
Qed.

Lemma ci_inv_bnd : forall G, inert G -> forall p T,
  ci_inv G p (μ T) -> exists p', sngl_chain G p p' /\ ci_inv G p' (open_typ_p p' T).
Proof.
  intros G Hi p T H. remember (μ T) as V eqn:E. revert T E.
  induction H; intros Tx E; try discriminate E.
  - subst. destruct (ptyp_cases H) as [(T1 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
    exists p. split; [apply sch_refl |]. apply ci_prec. eapply pt2. apply pf_open. eauto.
  - destruct (IHci_inv _ E) as (p' & H1 & H2). exists p'. split; auto. eapply sch_step; eauto.
  - injection E as <-. exists p. split; [apply sch_refl | auto].
Qed.

Lemma ci_inv_sel : forall G, inert G -> forall p r A,
  ci_inv G p (r ↓ A) ->
  exists r' T0 P, sngl_chain G r r' /\ G ⊢! r' : T0 ⪼ typ_rcd { A >: P <: P } /\ ci_inv G p P.
Proof.
  intros G Hi p r A H. remember (r ↓ A) as V eqn:E. revert r A E.
  induction H; intros r0 A0 E; try discriminate E.
  - subst. exfalso. eapply ci_ptyp_not_path; eauto.
  - destruct (IHci_inv _ _ E) as (r' & T0 & P & H1 & H2 & H3). exists r', T0, P. repeat split; auto.
    eapply ci_sngl; eauto.
  - injection E as <- <-. eauto 8.
Qed.

Lemma ci_inv_typdecl : forall G, inert G -> forall p A S T,
  ci_inv G p (typ_rcd { A >: S <: T }) ->
  exists r T0 P, sngl_chain G p r /\ G ⊢! r : T0 ⪼ typ_rcd { A >: P <: P } /\
                 ci_sub G S P /\ ci_sub G P T.
Proof.
  intros G Hi p A S T H. remember (typ_rcd { A >: S <: T }) as V eqn:E. revert A S T E.
  induction H; intros Aa Sa Ta E; try discriminate E.
  - subst. destruct (ptyp_cases H) as [(T1 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
    pose proof (flow_typ_dec_tight Hi Hf) as ->.
    exists p, T1, Ta. repeat split; auto; [apply sch_refl | apply ci_cs_refl | apply ci_cs_refl].
  - destruct (IHci_inv _ _ _ E) as (r & T1 & P & H1 & H2 & H3 & H4).
    exists r, T1, P. repeat split; auto. eapply sch_step; eauto.
  - injection E as <- <- <-.
    destruct (IHci_inv _ _ _ eq_refl) as (r & T1 & P & K1 & K2 & K3 & K4).
    exists r, T1, P. repeat split; auto.
    + eapply ci_cs_trans; eauto.
    + eapply ci_cs_trans; eauto.
Qed.

(** narrowing of the bound variable of a cofinite subtyping premise *)
Lemma ci_narrow : forall G S S0 A B L0,
  ok G -> G ⊢ S <: S0 ->
  (forall x, x \notin L0 -> G & x ~ S0 ⊢ open_typ x A <: open_typ x B) ->
  exists L, forall z, z \notin L -> G & z ~ S ⊢ open_typ z A <: open_typ z B.
Proof.
  intros G S S0 A B L0 Hok Hs H.
  exists (L0 \u dom G \u fv_env G \u fv_typ S \u fv_typ S0 \u fv_typ A \u fv_typ B).
  intros z Hz.
  destruct (var_fresh (L0 \u \{z} \u dom G \u fv_env G \u fv_typ S \u fv_typ S0
                       \u fv_typ A \u fv_typ B)) as [x' Hx'].
  assert (Hokz : ok (G & z ~ S)) by (apply ok_push; auto).
  assert (Hne : x' <> z) by (rewrite <- notin_singleton; auto).
  pose proof (H x' ltac:(auto)) as H1.
  assert (Hty : G & z ~ S ⊢ trm_path (pvar z) : subst_typ x' (pvar z) S0).
  { rewrite subst_fresh_typ_1 by auto.
    eapply ty_sub.
    - apply ty_var. apply binds_push_eq.
    - apply (weaken_subtyp_app Hs Hokz). }
  pose proof (rename_subtyp (G := G) (x := z) (x' := x') (S := S0) (S' := S)
                Hokz ltac:(auto) Hne ltac:(auto) ltac:(auto) H1 Hty) as H2.
  rewrite !subst_open_typ in H2 by auto.
  rewrite !open_typ_p_pvar in H2. exact H2.
Qed.

Lemma ci_inv_all : forall G, inert G -> ok G -> forall p S T,
  ci_inv G p (∀(S) T) ->
  exists q S' T', sngl_chain G p q /\ G ⊢!! q : ∀(S') T' /\ G ⊢ S <: S' /\
    (exists L, forall z, z \notin L -> G & z ~ S ⊢ open_typ z T' <: open_typ z T).
Proof.
  intros G Hi Ho p S T H. remember (∀(S) T) as V eqn:E. revert S T E.
  induction H; intros Sa Ta E; try discriminate E.
  - subst. exists p, Sa, Ta. repeat split.
    + apply sch_refl.
    + auto.
    + apply subtyp_refl.
    + exists (dom G). intros. apply subtyp_refl.
  - destruct (IHci_inv _ _ E) as (q' & S1 & T1 & K1 & K2 & K3 & K4).
    exists q', S1, T1. repeat split; auto. eapply sch_step; eauto.
  - injection E as <- <-.
    destruct (IHci_inv _ _ eq_refl) as (q' & S1 & T1 & K1 & K2 & K3 & (L1 & K4)).
    destruct (ci_narrow T1 T Ho H0 K4) as (L2 & K5).
    exists q', S1, T1. repeat split; auto.
    + eapply subtyp_trans; eauto.
    + exists (L \u L2). intros z Hz.
      eapply subtyp_trans; [apply K5; auto | apply H1; auto].
Qed.

(** ** Part 5: replacement relation: basic facts *)

Scheme ci_repl_typ_ind2 := Induction for repl_typ Sort Prop
  with ci_repl_dec_ind2 := Induction for repl_dec Sort Prop.
Combined Scheme ci_repl_mutind from ci_repl_typ_ind2, ci_repl_dec_ind2.

Lemma ci_repl_sym_mut :
  (forall a b T T', repl_typ a b T T' -> repl_typ b a T' T) /\
  (forall a b D D', repl_dec a b D D' -> repl_dec b a D' D).
Proof.
  apply ci_repl_mutind; intros; econstructor; eauto.
Qed.

Lemma ci_repl_sym : forall a b T T', repl_typ a b T T' -> repl_typ b a T' T.
Proof. exact (proj1 ci_repl_sym_mut). Qed.

Lemma ci_repl_same_mut :
  (forall a b T T', repl_typ a b T T' -> a = b -> T = T') /\
  (forall a b D D', repl_dec a b D D' -> a = b -> D = D').
Proof.
  apply ci_repl_mutind; intros; subst; try reflexivity;
    try (f_equal; auto; fail).
Qed.

Lemma ci_repl_same : forall a T T', repl_typ a a T T' -> T = T'.
Proof. intros. exact (proj1 ci_repl_same_mut _ _ _ _ H eq_refl). Qed.

Fixpoint ci_size (T: typ) : nat :=
  match T with
  | typ_top => 1
  | typ_bot => 1
  | typ_rcd D => S (ci_size_dec D)
  | T1 ∧ T2 => S (ci_size T1 + ci_size T2)
  | _ ↓ _ => 1
  | μ T1 => S (ci_size T1)
  | ∀(T1) T2 => S (ci_size T1 + ci_size T2)
  | {{ _ }} => 1
  end
with ci_size_dec (D: dec) : nat :=
  match D with
  | { _ >: T <: U } => S (ci_size T + ci_size U)
  | { _ ⦂ T } => S (ci_size T)
  end.

Lemma ci_size_open :
  (forall T k u, ci_size (open_rec_typ_p k u T) = ci_size T) /\
  (forall D k u, ci_size_dec (open_rec_dec_p k u D) = ci_size_dec D).
Proof.
  apply rec_typ_mutind; simpl; intros; auto.
Qed.

Lemma ci_size_open_typ : forall T u, ci_size (open_typ_p u T) = ci_size T.
Proof. intros. apply (proj1 ci_size_open). Qed.

Lemma ci_repl_size_mut :
  (forall a b T T', repl_typ a b T T' -> ci_size T' = ci_size T) /\
  (forall a b D D', repl_dec a b D D' -> ci_size_dec D' = ci_size_dec D).
Proof.
  apply ci_repl_mutind; simpl; intros; auto.
Qed.

Definition ci_closed (p: path) : Prop := exists x bs, p = p_sel (avar_f x) bs.

Lemma ci_typed_closed : forall G p, ci_typed G p -> ci_closed p.
Proof. intros G p [U H]. destruct (ptyp_ok_path H) as [_ (x & bs & ->)]. exists x, bs. auto. Qed.

Lemma ci_repl_open_mut :
  (forall a b T T', repl_typ a b T T' -> ci_closed a -> ci_closed b ->
     forall k u, repl_typ a b (open_rec_typ_p k u T) (open_rec_typ_p k u T')) /\
  (forall a b D D', repl_dec a b D D' -> ci_closed a -> ci_closed b ->
     forall k u, repl_dec a b (open_rec_dec_p k u D) (open_rec_dec_p k u D')).
Proof.
  apply ci_repl_mutind; simpl; intros; try (econstructor; eauto; fail).
  - destruct H as (x & cs & ->). destruct H0 as (y & ds & ->). destruct u as [uy ucs]. simpl.
    exact (rpath _ _ _ _).
  - destruct H as (x & cs & ->). destruct H0 as (y & ds & ->). destruct u as [uy ucs]. simpl.
    exact (rsngl _ _ _).
Qed.

Inductive ci_rs (a b: path) : typ -> typ -> Prop :=
| ci_rs_refl : forall T, ci_rs a b T T
| ci_rs_step : forall T T' T'', repl_typ a b T T' -> ci_rs a b T' T'' -> ci_rs a b T T''.

Lemma ci_rs_trans : forall a b T T' T'', ci_rs a b T T' -> ci_rs a b T' T'' -> ci_rs a b T T''.
Proof. intros a b T T' T'' H. induction H; intros; auto. eapply ci_rs_step; eauto. Qed.

Lemma ci_rs_and : forall a b T1 T1' T2 T2',
  ci_rs a b T1 T1' -> ci_rs a b T2 T2' -> ci_rs a b (T1 ∧ T2) (T1' ∧ T2').
Proof.
  intros a b T1 T1' T2 T2' H1 H2.
  assert (ci_rs a b (T1 ∧ T2) (T1' ∧ T2)).
  { induction H1; [apply ci_rs_refl | eapply ci_rs_step; [apply rand1; eauto | auto]]. }
  eapply ci_rs_trans; [eauto |].
  clear H1 H. induction H2; [apply ci_rs_refl | eapply ci_rs_step; [apply rand2; eauto | auto]].
Qed.

Lemma ci_rs_bnd : forall a b T T', ci_rs a b T T' -> ci_rs a b (μ T) (μ T').
Proof.
  intros a b T T' H. induction H; [apply ci_rs_refl | eapply ci_rs_step; [apply rbnd; eauto | auto]].
Qed.

Lemma ci_rs_all : forall a b T1 T1' T2 T2',
  ci_rs a b T1 T1' -> ci_rs a b T2 T2' -> ci_rs a b (∀(T1) T2) (∀(T1') T2').
Proof.
  intros a b T1 T1' T2 T2' H1 H2.
  assert (ci_rs a b (∀(T1) T2) (∀(T1') T2)).
  { induction H1; [apply ci_rs_refl | eapply ci_rs_step; [apply rall1; eauto | auto]]. }
  eapply ci_rs_trans; [eauto |].
  clear H1 H. induction H2; [apply ci_rs_refl | eapply ci_rs_step; [apply rall2; eauto | auto]].
Qed.

Lemma ci_rs_fld : forall a b T T' l,
  ci_rs a b T T' -> ci_rs a b (typ_rcd { l ⦂ T }) (typ_rcd { l ⦂ T' }).
Proof.
  intros a b T T' l H. induction H;
    [apply ci_rs_refl | eapply ci_rs_step; [apply rrcd; apply rdtrm; eauto | auto]].
Qed.

Lemma ci_rs_typ : forall a b S S' T T' A,
  ci_rs a b S S' -> ci_rs a b T T' ->
  ci_rs a b (typ_rcd { A >: S <: T }) (typ_rcd { A >: S' <: T' }).
Proof.
  intros a b S S' T T' A H1 H2.
  assert (ci_rs a b (typ_rcd { A >: S <: T }) (typ_rcd { A >: S' <: T })).
  { induction H1; [apply ci_rs_refl | eapply ci_rs_step; [apply rrcd; apply rdtyp1; eauto | auto]]. }
  eapply ci_rs_trans; [eauto |].
  clear H1 H. induction H2; [apply ci_rs_refl | eapply ci_rs_step; [apply rrcd; apply rdtyp2; eauto | auto]].
Qed.

Lemma ci_open_star_mut : forall a b, ci_closed a -> ci_closed b ->
  (forall T k, ci_rs a b (open_rec_typ_p k a T) (open_rec_typ_p k b T)) /\
  (forall D k, ci_rs a b (typ_rcd (open_rec_dec_p k a D)) (typ_rcd (open_rec_dec_p k b D))).
Proof.
  intros a b Ha Hb. apply rec_typ_mutind; simpl; intros;
    try (apply ci_rs_refl; fail); auto.
  - apply ci_rs_and; auto.
  - destruct p as [av bs]. destruct Ha as (x & cs & ->). destruct Hb as (y & ds & ->).
    destruct av as [i | v]; simpl; try apply ci_rs_refl.
    case_if; try apply ci_rs_refl.
    eapply ci_rs_step; [exact (rpath _ _ _ _) | apply ci_rs_refl].
  - apply ci_rs_bnd; auto.
  - apply ci_rs_all; auto.
  - destruct p as [av bs]. destruct Ha as (x & cs & ->). destruct Hb as (y & ds & ->).
    destruct av as [i | v]; simpl; try apply ci_rs_refl.
    case_if; try apply ci_rs_refl.
    eapply ci_rs_step; [exact (rsngl _ _ _) | apply ci_rs_refl].
  - apply ci_rs_typ; auto.
  - apply ci_rs_fld; auto.
Qed.

(** ** Part 6: equivalent paths and tight subtyping *)

Lemma ci_tight_chain : forall G p1 e, sngl_chain G p1 e -> forall p,
  G ⊢!! p : {{ p1 }} -> G ⊢#t p : {{ e }}.
Proof.
  intros G p1 e H. induction H; intros p0 Hp.
  - apply ty_prec_t; auto.
  - eapply ty_sngl_t; [apply ty_prec_t; eauto | apply IHsngl_chain; auto].
Qed.

Lemma ci_ty_prec_typed : forall G p, ci_typed G p -> exists U, G ⊢#t p : U.
Proof. intros G p [U H]. exists U. apply ty_prec_t; auto. Qed.

Lemma ci_rsngl0 : forall a b, repl_typ a b {{ a }} {{ b }}.
Proof.
  intros a b. pose proof (rsngl a b nil) as H.
  rewrite !ci_sel_fields_nil in H. exact H.
Qed.

Lemma ci_eq_symm : forall G a b, ci_eq G a b -> ci_eq G b a.
Proof.
  intros G a b (H1 & H2 & H3 & H4).
  refine (conj H2 (conj H1 (conj (ci_meet_symm H3) _))).
  destruct H4 as [h | [h | h]]; [right; left; auto | left; auto | right; right; auto].
Qed.

Lemma ci_chain_general : forall G p q, sngl_chain G p q -> p = q \/ G ⊢ trm_path p : {{ q }}.
Proof.
  intros G p q H. induction H.
  - left. auto.
  - right. destruct IHsngl_chain as [<- | IH].
    + apply ci_ptyp_general; auto.
    + eapply ty_sngl; [apply ci_ptyp_general; eauto | exact IH].
Qed.

Lemma ci_eq_chain : forall G a b, sngl_chain G b a -> ci_typed G a -> ci_typed G b -> ci_eq G a b.
Proof.
  intros G a b H Ha Hb.
  refine (conj Ha (conj Hb (conj _ _))).
  - exists a. split; [apply sch_refl | auto].
  - destruct (ci_chain_general H) as [E | E]; [right; right; auto | right; left; auto].
Qed.

Lemma ci_eq_gen_sub : forall G a b T T',
  ci_eq G a b -> repl_typ a b T T' -> G ⊢ T <: T'.
Proof.
  intros G a b T T' (Ta & Tb & Hm & Hd) Hr.
  destruct Hd as [H | [H | <-]].
  - destruct Tb as [U HU]. eapply subtyp_sngl_pq; [exact H | eapply ci_ptyp_general; exact HU | exact Hr].
  - destruct Ta as [U HU]. eapply subtyp_sngl_qp; [exact H | eapply ci_ptyp_general; exact HU | exact Hr].
  - rewrite (ci_repl_same Hr). apply subtyp_refl.
Qed.

(** ** Part 7: the replacement lemma (needs only [inert] and [ok]) *)

Lemma ci_term_flow : forall G, inert G -> forall r T0 D, G ⊢! r : T0 ⪼ typ_rcd D -> ci_term G r.
Proof.
  intros G Hi r T0 D Hf. exact (@ci_nonsngl_term G Hi r (typ_rcd D) (pt2 Hf) (fun q => ltac:(discriminate))).
Qed.

Lemma ci_chain_typed_src : forall G p r, sngl_chain G p r -> ci_typed G r -> ci_typed G p.
Proof. intros G p r H Ht. inversion H; subst; auto. eapply ci_typed_sngl; eauto. Qed.

Lemma ci_leaf_chain : forall G, ci_ctx G -> forall a b bs r,
  ci_meet G a b -> sngl_chain G (a •• bs) r -> ci_typed G r -> ci_term G r ->
  sngl_chain G (b •• bs) r.
Proof.
  intros G (Hi & Ho) a b bs r Hm Hc Ht Hterm.
  assert (ci_typed G (a •• bs)) by (eapply ci_chain_typed_src; eauto).
  destruct (ci_meet_sels Hi bs Hm H) as [Hm' _].
  eapply ci_meet_term; eauto.
Qed.

Lemma ci_lt_aux1 : forall a b n, S (a + b) < S n -> a < n.
Proof.
  intros a b n H. apply PeanoNat.Nat.succ_lt_mono in H.
  eapply PeanoNat.Nat.le_lt_trans; [apply PeanoNat.Nat.le_add_r | exact H].
Qed.

Lemma ci_lt_aux2 : forall a b n, S (a + b) < S n -> b < n.
Proof.
  intros a b n H. apply PeanoNat.Nat.succ_lt_mono in H.
  eapply PeanoNat.Nat.le_lt_trans; [apply PeanoNat.Nat.le_add_l | exact H].
Qed.

Lemma ci_lt_aux3 : forall a n, S a < S n -> a < n.
Proof. intros. apply PeanoNat.Nat.succ_lt_mono; auto. Qed.

Lemma ci_repl : forall G, ci_ctx G -> forall n a b T T' x,
  ci_eq G a b -> ci_size T < n -> repl_typ a b T T' -> ci_inv G x T -> ci_inv G x T'.
Proof.
  intros G Hc. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  induction n; intros a b T T' x Heq Hsz Hr Hinv.
  - exfalso. inversion Hsz.
  - assert (Hcl : ci_closed a /\ ci_closed b).
    { destruct Heq as (Ha & Hb & _). split; eapply ci_typed_closed; eauto. }
    destruct Hcl as [Hca Hcb].
    inversion Hr; subst.
    + (* rrcd *)
      inversion H; subst.
      * eapply ci_typ; [exact Hinv | | apply ci_cs_refl].
        eapply ci_cs_sngl; [apply ci_eq_symm; exact Heq | apply ci_repl_sym; auto].
      * eapply ci_typ; [exact Hinv | apply ci_cs_refl |].
        eapply ci_cs_sngl; [exact Heq | auto].
      * eapply ci_fld; [exact Hinv |].
        eapply ci_cs_sngl; [exact Heq | auto].
    + (* rand1 *)
      destruct (ci_inv_and Hi Hinv) as [H1 H2]. apply ci_and; [| auto].
      eapply IHn; eauto. simpl in Hsz. eapply ci_lt_aux1; eauto.
    + (* rand2 *)
      destruct (ci_inv_and Hi Hinv) as [H1 H2]. apply ci_and; [auto |].
      eapply IHn; eauto. simpl in Hsz. eapply ci_lt_aux2; eauto.
    + (* rpath *)
      destruct (ci_inv_sel Hi Hinv) as (r' & T0 & P & K1 & K2 & K3).
      eapply ci_sel; [| exact K2 | exact K3].
      eapply (ci_leaf_chain Hc bs (proj1 (proj2 (proj2 Heq))) K1).
      * exists (typ_rcd { A >: P <: P }). eapply pt2; eauto.
      * eapply ci_term_flow; eauto.
    + (* rbnd *)
      destruct (ci_inv_bnd Hi Hinv) as (p' & K1 & K2).
      eapply ci_chain_inv; [exact K1 |]. apply ci_bnd.
      eapply IHn; [exact Heq | | | exact K2].
      * rewrite ci_size_open_typ. simpl in Hsz. eapply ci_lt_aux3; eauto.
      * exact (proj1 ci_repl_open_mut _ _ _ _ H Hca Hcb 0 p').
    + (* rall1 *)
      eapply ci_all with (L := dom G); [exact Hinv | | intros; apply subtyp_refl].
      eapply ci_eq_gen_sub; [apply ci_eq_symm; exact Heq | apply ci_repl_sym; auto].
    + (* rall2 *)
      eapply ci_all with (L := dom G); [exact Hinv | apply subtyp_refl |].
      intros z Hz.
      assert (Hokz : ok (G & z ~ U)) by (apply ok_push; auto).
      apply weaken_subtyp_app; auto.
      rewrite <- !open_typ_p_pvar.
      eapply ci_eq_gen_sub; [exact Heq |].
      exact (proj1 ci_repl_open_mut _ _ _ _ H Hca Hcb 0 (pvar z)).
    + (* rsngl *)
      destruct (ci_inv_sngl Hi Hinv) as (Hs & Hc0 & Hm).
      destruct Heq as (Ta & Tb & Hab & _).
      apply ci_sngl_cc; [exact Hs | | ].
      * eapply ci_cc_trans; [exact Hc0 | apply ci_cc_sels; apply ci_cc_meet; exact Hab].
      * intros Htb.
        destruct (ci_meet_sels Hi bs (ci_meet_symm Hab) Htb) as [Hm1 Ht1].
        assert (Hta : ci_typed G (a •• bs)).
        { destruct bs as [|b0 bs0].
          - rewrite ci_sel_fields_nil. exact Ta.
          - apply Ht1. discriminate. }
        eapply (ci_meet_trans Hi (y := a •• bs));
          [apply Hm; exact Hta | apply ci_meet_symm; exact Hm1].
Qed.

Lemma ci_repl_star : forall G, ci_ctx G -> forall a b T T' x,
  ci_eq G a b -> ci_rs a b T T' -> ci_inv G x T -> ci_inv G x T'.
Proof.
  intros G Hc a b T T' x Heq H. induction H; intros; auto.
  apply IHci_rs; auto. eapply ci_repl; eauto.
Qed.

(** ** Part 8: closure under invertible subtyping, elimination lemmas *)

Lemma ci_closure : forall G, ci_ctx G -> forall T U, ci_sub G T U ->
  forall x, ci_inv G x T -> ci_inv G x U.
Proof.
  intros G Hc T U H. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  induction H; intros x Hx.
  - apply ci_top. eapply ci_inv_typed; eauto.
  - exfalso. eapply ci_inv_not_bot; eauto.
  - auto.
  - apply IHci_sub2. apply IHci_sub1. auto.
  - destruct (ci_inv_and Hi Hx); auto.
  - destruct (ci_inv_and Hi Hx); auto.
  - apply ci_and; auto.
  - eapply ci_fld; eauto.
  - eapply ci_typ; eauto.
  - eapply (ci_repl Hc H (PeanoNat.Nat.lt_succ_diag_r (ci_size T)) H0 Hx).
  - pose proof (flow_typ_dec_tight Hi H) as ->.
    eapply ci_sel; [apply sch_refl | exact H | auto].
  - destruct (ci_inv_sel Hi Hx) as (r' & T1 & P & K1 & K2 & K3).
    assert (r' = q).
    { eapply ci_term_chain; [eapply ci_term_flow; eauto | exact K1]. }
    subst r'.
    destruct (flow_typ_dec_unique Hi H K2) as [<- <-]. auto.
  - eapply ci_all; eauto.
Qed.

Lemma ci_inv_rcd_elim : forall G, ci_ctx G -> forall p a T,
  ci_inv G p (typ_rcd { a ⦂ T }) -> ci_inv G (p • a) T.
Proof.
  intros G Hc p a T H. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  remember (typ_rcd { a ⦂ T }) as V eqn:E. revert a T E.
  induction H; intros a1 Tz E; try discriminate E.
  - subst. destruct (ptyp_cases H) as [(T1 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
    apply ci_prec. eapply pt2. eapply pf_fld. eauto.
  - pose proof (IHci_inv _ _ E) as IH.
    destruct (ci_inv_typed IH) as [U HU].
    eapply ci_sngl; [| exact IH].
    eapply pt2_sngl_trans; eauto.
  - injection E as <- <-. auto.
  - injection E as <- <-.
    eapply (ci_closure Hc H0). eapply IHci_inv; eauto.
Qed.

Lemma ci_inv_bnd_elim : forall G, ci_ctx G -> forall p T,
  ci_inv G p (μ T) -> ci_inv G p (open_typ_p p T).
Proof.
  intros G Hc p T H. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  destruct (ci_inv_bnd Hi H) as (p' & K1 & K2).
  eapply ci_chain_inv; [exact K1 |].
  assert (Hta : ci_typed G p') by (eapply ci_inv_typed; eauto).
  assert (Heq : ci_eq G p' p).
  { apply ci_eq_chain; auto. eapply ci_chain_typed_src; eauto. }
  pose proof (ci_typed_closed (proj1 Heq)) as Hca.
  pose proof (ci_typed_closed (proj1 (proj2 Heq))) as Hcb.
  eapply ci_repl_star; [exact Hc | exact Heq | | exact K2].
  exact (proj1 (ci_open_star_mut Hca Hcb) T 0).
Qed.

Lemma ci_transport : forall G, ci_ctx G -> forall q T, ci_inv G q T ->
  forall p, (exists p1, G ⊢!! p : {{ p1 }}) -> ci_meet G p q ->
  G ⊢ trm_path p : {{ q }} -> ci_inv G p T.
Proof.
  intros G Hc q T H. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  induction H; intros p0 Hs Hm Hg.
  - (* prec *)
    destruct (classic (exists q1, T = {{ q1 }})) as [(q1 & ->) | Hn].
    + apply ci_sngl_cc; auto.
      * eapply ci_cc_trans; [apply ci_cc_meet; exact Hm | apply ci_cc_step; exact H].
      * intros _. eapply (ci_meet_trans Hi (y := p)); [exact Hm |].
        apply ci_meet_chain. apply ci_chain_one; auto.
    + assert (Hterm : ci_term G p).
      { exact (ci_nonsngl_term Hi H (fun q' E => Hn (ex_intro _ q' E))). }
      destruct Hm as (e & C1 & C2).
      assert (e = p) by (eapply ci_term_chain; eauto). subst e.
      eapply ci_chain_inv; [exact C1 | apply ci_prec; auto].
  - (* sngl *)
    eapply IHci_inv; auto.
    + eapply ci_meet_trans; eauto. apply ci_meet_chain. apply ci_chain_one; auto.
    + eapply ty_sngl; [exact Hg | apply ci_ptyp_general; exact H].
  - (* sngl_cc *)
    apply ci_sngl_cc; auto.
    + eapply ci_cc_trans; [apply ci_cc_meet; exact Hm | auto].
    + intros Ht. eapply (ci_meet_trans Hi (y := p)); [exact Hm | auto].
  - apply ci_top. destruct Hs as (p1 & Hs). eapply ci_typed_sngl; eauto.
  - apply ci_and; auto.
  - (* rcd *)
    destruct Hs as (p1 & Hs0).
    assert (Hty : ci_typed G (p • a)) by (eapply ci_inv_typed; eauto).
    pose proof (ci_meet_sel_step Hi a Hs0 Hm Hty) as Hst.
    apply ci_rcd. apply IHci_inv.
    + eauto.
    + destruct (ci_meet_sels Hi (a :: nil) Hm (ci_typed_sngl Hst)) as [H1 _]. exact H1.
    + destruct Hty as [U HU]. eapply ty_path_elim; [exact Hg |]. eapply ci_ptyp_general; exact HU.
  - eapply ci_fld; eauto.
  - eapply ci_typ; eauto.
  - eapply ci_all; eauto.
  - (* bnd *)
    apply ci_bnd.
    assert (Heq : ci_eq G p p0).
    { refine (conj _ (conj _ (conj _ _))).
      - eapply ci_inv_typed; eauto.
      - destruct Hs as (p1 & Hs). eapply ci_typed_sngl; eauto.
      - apply ci_meet_symm. auto.
      - right; left. exact Hg. }
    pose proof (ci_typed_closed (proj1 Heq)) as Hca.
    pose proof (ci_typed_closed (proj1 (proj2 Heq))) as Hcb.
    eapply ci_repl_star; [exact Hc | exact Heq | | apply IHci_inv; auto].
    exact (proj1 (ci_open_star_mut Hca Hcb) T 0).
  - eapply ci_sel; eauto.
Qed.

(** selection from invertible type declarations, along chains *)
Lemma ci_repl_path : forall p q A, repl_typ p q (p ↓ A) (q ↓ A).
Proof. intros [x cs] [y ds] A. exact (rpath (p_sel x cs) (p_sel y ds) nil A). Qed.

Lemma ci_sub_sel1 : forall G, ci_ctx G -> forall p A S T,
  ci_inv G p (typ_rcd { A >: S <: T }) -> ci_sub G (p ↓ A) T.
Proof.
  intros G Hc p A S T H. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  destruct (ci_inv_typdecl Hi H) as (r & T0 & P & K1 & K2 & K3 & K4).
  assert (Hr : ci_typed G r) by (exists (typ_rcd { A >: P <: P }); eapply pt2; eauto).
  assert (Hp : ci_typed G p) by (eapply ci_chain_typed_src; eauto).
  assert (Hq : ci_sub G (p ↓ A) (r ↓ A)).
  { eapply ci_cs_sngl; [apply ci_eq_symm; apply ci_eq_chain; eauto | apply ci_repl_path]. }
  assert (Hq2 : ci_sub G (r ↓ A) P) by (eapply ci_cs_sel1; exact K2).
  eapply ci_cs_trans; [exact Hq | eapply ci_cs_trans; [exact Hq2 | exact K4]].
Qed.

Lemma ci_sub_sel2 : forall G, ci_ctx G -> forall p A S T,
  ci_inv G p (typ_rcd { A >: S <: T }) -> ci_sub G S (p ↓ A).
Proof.
  intros G Hc p A S T H. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  destruct (ci_inv_typdecl Hi H) as (r & T0 & P & K1 & K2 & K3 & K4).
  assert (Hr : ci_typed G r) by (exists (typ_rcd { A >: P <: P }); eapply pt2; eauto).
  assert (Hp : ci_typed G p) by (eapply ci_chain_typed_src; eauto).
  assert (Hq : ci_sub G P (r ↓ A)) by (eapply ci_cs_sel2; exact K2).
  assert (Hq2 : ci_sub G (r ↓ A) (p ↓ A)).
  { eapply ci_cs_sngl; [apply ci_eq_chain; eauto | apply ci_repl_path]. }
  eapply ci_cs_trans; [exact K3 | eapply ci_cs_trans; [exact Hq | exact Hq2]].
Qed.

(** ** Part 9: general (and tight) typing implies invertible typing -- no [wf] needed *)

Lemma ci_eq_of_inv : forall G, inert G -> forall p q,
  ci_inv G p {{ q }} -> ci_typed G q -> G ⊢ trm_path p : {{ q }} -> ci_eq G p q.
Proof.
  intros G Hi p q H Ht Hg.
  destruct (ci_inv_sngl Hi H) as ((p1 & Hs) & Hc & Hm).
  refine (conj _ (conj Ht (conj (Hm Ht) _))).
  - eapply ci_typed_sngl; eauto.
  - left. exact Hg.
Qed.

Lemma ci_path_elim_step : forall G, ci_ctx G -> forall p q a T,
  ci_inv G p {{ q }} -> ci_inv G (q • a) T -> ci_inv G (p • a) {{ q • a }}.
Proof.
  intros G Hc p q a T K1 K2. destruct (Hc : inert G /\ ok G) as (Hi & Ho).
  destruct (ci_inv_sngl Hi K1) as ((p1 & Hs) & Hcc & Hm).
  pose proof (ci_inv_typed K2) as Hty.
  assert (Htq : ci_typed G q) by (destruct Hty as [U HU]; eapply ptyp_sel_prefix; eauto).
  pose proof (ci_meet_sel_step Hi a Hs (Hm Htq) Hty) as Hst.
  apply ci_sngl_cc.
  - eauto.
  - apply ci_cc_sel. auto.
  - intros _.
    destruct (ci_meet_sels Hi (a :: nil) (Hm Htq) (ci_typed_sngl Hst)) as [H3 _]. exact H3.
Qed.

Lemma ci_gen_main_mut :
  (forall G t T, G ⊢ t : T -> forall p, t = trm_path p -> ci_ctx G -> ci_inv G p T) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> True) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> True) /\
  (forall G S T, G ⊢ S <: T -> ci_ctx G -> ci_sub G S T).
Proof.
  pose proof (ty_mutind
    (fun G t T _ => forall p, t = trm_path p -> ci_ctx G -> ci_inv G p T)
    (fun x bs G d D _ => True)
    (fun x bs G ds T _ => True)
    (fun G S T _ => ci_ctx G -> ci_sub G S T)) as H.
  simpl in H. apply H; clear H; try (intros; exact I); try (intros; discriminate).
  - (* ty_var *)
    intros x T G Hb p Hp Hc. inversion Hp; subst.
    destruct Hc as [Hi Ho].
    apply ci_prec. eapply pt2. apply pf_bind; auto.
  - (* ty_new_elim *)
    intros G p a T _ IH p0 Hp Hc. inversion Hp; subst.
    eapply ci_inv_rcd_elim; [exact Hc | apply IH; auto].
  - intros G p a T _ IH p0 Hp Hc. inversion Hp; subst.
    apply ci_rcd. apply IH; auto.
  - (* ty_sngl *)
    intros G p q T H1 IH1 _ IH2 p0 Hp Hc. inversion Hp; subst.
    destruct (Hc : inert G /\ ok G) as (Hi & Ho).
    pose proof (IH1 _ eq_refl Hc) as K1. pose proof (IH2 _ eq_refl Hc) as K2.
    destruct (ci_inv_sngl Hi K1) as (Hs & Hcc & Hm).
    pose proof (ci_inv_typed K2) as Htq.
    eapply ci_transport; [exact Hc | exact K2 | exact Hs | apply Hm; exact Htq | exact H1].
  - (* ty_path_elim *)
    intros G p q a T _ IH1 _ IH2 p0 Hp Hc. inversion Hp; subst.
    eapply ci_path_elim_step; [exact Hc | apply IH1; auto | apply IH2; auto].
  - intros G p T _ IH p0 Hp Hc. inversion Hp; subst.
    apply ci_bnd. apply IH; auto.
  - intros G p T _ IH p0 Hp Hc. inversion Hp; subst.
    eapply ci_inv_bnd_elim; [exact Hc | apply IH; auto].
  - intros G p T U _ IH1 _ IH2 p0 Hp Hc. inversion Hp; subst.
    apply ci_and; [apply IH1 | apply IH2]; auto.
  - intros G t T U _ IH1 _ IH2 p Hp Hc.
    eapply ci_closure; [exact Hc | apply IH2; auto | eapply IH1; eauto].
  - intros; apply ci_cs_top.
  - intros; apply ci_cs_bot.
  - intros; apply ci_cs_refl.
  - intros G S T U _ IH1 _ IH2 Hc. eapply ci_cs_trans; eauto.
  - intros; apply ci_cs_and11.
  - intros; apply ci_cs_and12.
  - intros G S T U _ IH1 _ IH2 Hc. apply ci_cs_and2; auto.
  - intros G T U a _ IH Hc. apply ci_cs_fld; auto.
  - intros G S1 S2 T1 T2 A _ IH1 _ IH2 Hc. apply ci_cs_typ; auto.
  - intros G p q T T' U H1 IH1 _ IH2 Hr Hc.
    destruct (Hc : inert G /\ ok G) as (Hi & Ho).
    pose proof (IH1 _ eq_refl Hc) as K1. pose proof (IH2 _ eq_refl Hc) as K2.
    eapply ci_cs_sngl; [| exact Hr].
    eapply ci_eq_of_inv; [exact Hi | exact K1 | eapply ci_inv_typed; exact K2 | exact H1].
  - intros G p q T T' U H1 IH1 _ IH2 Hr Hc.
    destruct (Hc : inert G /\ ok G) as (Hi & Ho).
    pose proof (IH1 _ eq_refl Hc) as K1. pose proof (IH2 _ eq_refl Hc) as K2.
    eapply ci_cs_sngl; [| exact Hr].
    apply ci_eq_symm. eapply ci_eq_of_inv; [exact Hi | exact K1 | eapply ci_inv_typed; exact K2 | exact H1].
  - intros G p A S T _ IH Hc. eapply ci_sub_sel2; [exact Hc | apply IH; auto].
  - intros G p A S T _ IH Hc. eapply ci_sub_sel1; [exact Hc | apply IH; auto].
  - intros L G S1 T1 S2 T2 H1 _ H2 _ Hc. eapply ci_cs_all; eauto.
Qed.

Lemma ci_gen_typ : forall G p T, inert G -> ok G ->
  G ⊢ trm_path p : T -> ci_inv G p T.
Proof.
  intros G p T Hi Ho H. exact (proj1 ci_gen_main_mut _ _ _ H p eq_refl (conj Hi Ho)).
Qed.

(** typed paths are precisely typed: no well-formedness assumption needed *)
Lemma ci_typed_path_precise : forall G p T, inert G -> ok G ->
  G ⊢ trm_path p : T -> exists U, G ⊢!! p : U.
Proof. intros. eapply ci_inv_typed. eapply ci_gen_typ; eauto. Qed.

Lemma ci_gen_all_inv : forall G p S T, inert G -> ok G ->
  G ⊢ trm_path p : ∀(S) T ->
  exists q S' T', sngl_chain G p q /\ G ⊢!! q : ∀(S') T' /\ G ⊢ S <: S' /\
    (exists L, forall z, z \notin L -> G & z ~ S ⊢ open_typ z T' <: open_typ z T).
Proof. intros. eapply ci_inv_all; auto. eapply ci_gen_typ; eauto. Qed.

(** ** Part 10: tight typing; conversions to tight subtyping (these need [wf]) *)

Lemma ci_eq_tight : forall G, ci_ctx G -> wf G -> forall a b, ci_eq G a b ->
  a = b \/ (G ⊢#t b : {{ a }} /\ ci_typed G a) \/ (G ⊢#t a : {{ b }} /\ ci_typed G b).
Proof.
  intros G (Hi & Ho) Hw a b (Ta & Tb & Hm & _).
  destruct (classic (exists a1, G ⊢!! a : {{ a1 }})) as [(a1 & Ha1) | Hno].
  - right; right. split; auto.
    pose proof (ci_meet_step Hi Ha1 Hm) as (e & C1 & C2).
    assert (Hta : G ⊢#t a : {{ e }}) by exact (ci_tight_chain C1 Ha1).
    destruct (classic (b = e)) as [-> | Hne]; auto.
    inversion C2; subst; [congruence |].
    assert (Htb : G ⊢#t b : {{ e }}) by (eapply ci_tight_chain; [exact H0 | auto]).
    destruct (ci_chain_target Hi Hw C2) as [E | [U HU]]; [congruence |].
    eapply ty_sub_t; [exact Hta |].
    eapply subtyp_sngl_qp_t with (p := b) (q := e) (U := U).
    + exact Htb.
    + apply ty_prec_t; exact HU.
    + apply ci_rsngl0.
  - assert (Hterm : ci_term G a) by (intros q Hq; apply Hno; eauto).
    pose proof (ci_meet_term Hi Hterm Hm (sch_refl G a)) as C.
    inversion C; subst.
    + left. auto.
    + right; left. split; auto.
      eapply ci_tight_chain with (p1 := q); eauto.
Qed.

Lemma ci_eq_subt : forall G, ci_ctx G -> wf G -> forall a b T T',
  ci_eq G a b -> repl_typ a b T T' -> G ⊢#s T <: T'.
Proof.
  intros G Hc Hw a b T T' Heq Hr.
  destruct (ci_eq_tight Hc Hw Heq) as [<- | [(Ht & [U HU]) | (Ht & [U HU])]].
  - rewrite (ci_repl_same Hr). apply subtyp_refl_t.
  - eapply subtyp_sngl_qp_t; [exact Ht | apply ty_prec_t; exact HU | exact Hr].
  - eapply subtyp_sngl_pq_t; [exact Ht | apply ty_prec_t; exact HU | exact Hr].
Qed.

Lemma ci_sub_tight : forall G, ci_ctx G -> wf G -> forall T U, ci_sub G T U -> G ⊢#s T <: U.
Proof.
  intros G Hc Hw T U H. induction H.
  - apply subtyp_top_t.
  - apply subtyp_bot_t.
  - apply subtyp_refl_t.
  - eapply subtyp_trans_t; eauto.
  - apply subtyp_and11_t.
  - apply subtyp_and12_t.
  - apply subtyp_and2_t; auto.
  - apply subtyp_fld_t; auto.
  - apply subtyp_typ_t; auto.
  - eapply ci_eq_subt; eauto.
  - eapply subtyp_sel2_t; eauto.
  - eapply subtyp_sel1_t; eauto.
  - eapply subtyp_all_t; eauto.
Qed.

Lemma ci_main_gen :
  (forall G t T, ty_trm_t G t T -> ci_ctx G -> forall p, t = trm_path p -> ci_inv G p T) /\
  (forall G S T, subtyp_t G S T -> ci_ctx G -> ci_sub G S T).
Proof.
  apply ci_tight_mutind.
  - intros G p T H Hc p' E. injection E as <-. apply ci_prec; auto.
  - intros G p q T H1 IH1 H2 IH2 Hc p' E. injection E as <-.
    destruct (Hc : inert G /\ ok G) as (Hi & Ho).
    pose proof (IH1 Hc _ eq_refl) as K1. pose proof (IH2 Hc _ eq_refl) as K2.
    destruct (ci_inv_sngl Hi K1) as (Hs & Hcc & Hm).
    pose proof (ci_inv_typed K2) as Htq.
    eapply ci_transport; [exact Hc | exact K2 | exact Hs | apply Hm; exact Htq |].
    exact ((proj1 (tight_to_general G)) _ _ H1).
  - intros G p q a T H1 IH1 H2 IH2 Hc p' E. injection E as <-.
    eapply ci_path_elim_step; [exact Hc | apply IH1; auto | apply IH2; auto].
  - intros G p a T H IH Hc p' E. injection E as <-. apply ci_rcd. eapply IH; eauto.
  - intros G p a T H IH Hc p' E. injection E as <-. eapply ci_inv_rcd_elim; eauto.
  - intros G p T H IH Hc p' E. injection E as <-. apply ci_bnd. eapply IH; eauto.
  - intros G p T H IH Hc p' E. injection E as <-. eapply ci_inv_bnd_elim; eauto.
  - intros G p T U H1 IH1 H2 IH2 Hc p' E. injection E as <-.
    apply ci_and; [eapply IH1 | eapply IH2]; eauto.
  - intros G p T U H1 IH1 H2 IH2 Hc p' E. injection E as <-.
    eapply ci_closure; [exact Hc | apply IH2; auto | eapply IH1; eauto].
  - intros; apply ci_cs_top.
  - intros; apply ci_cs_bot.
  - intros; apply ci_cs_refl.
  - intros G S T U H1 IH1 H2 IH2 Hc. eapply ci_cs_trans; eauto.
  - intros; apply ci_cs_and11.
  - intros; apply ci_cs_and12.
  - intros G S T U H1 IH1 H2 IH2 Hc. apply ci_cs_and2; auto.
  - intros G T U a H IH Hc. apply ci_cs_fld; auto.
  - intros G S1 S2 T1 T2 A H1 IH1 H2 IH2 Hc. apply ci_cs_typ; auto.
  - intros G p q T T' U H1 IH1 H2 IH2 Hr Hc.
    destruct (Hc : inert G /\ ok G) as (Hi & Ho).
    pose proof (IH1 Hc _ eq_refl) as K1. pose proof (IH2 Hc _ eq_refl) as K2.
    eapply ci_cs_sngl; [| exact Hr].
    eapply ci_eq_of_inv; [exact Hi | exact K1 | eapply ci_inv_typed; exact K2 |].
    exact ((proj1 (tight_to_general G)) _ _ H1).
  - intros G p q T T' U H1 IH1 H2 IH2 Hr Hc.
    destruct (Hc : inert G /\ ok G) as (Hi & Ho).
    pose proof (IH1 Hc _ eq_refl) as K1. pose proof (IH2 Hc _ eq_refl) as K2.
    eapply ci_cs_sngl; [| exact Hr].
    apply ci_eq_symm. eapply ci_eq_of_inv; [exact Hi | exact K1 | eapply ci_inv_typed; exact K2 |].
    exact ((proj1 (tight_to_general G)) _ _ H1).
  - intros G q T0 A S T H Hc. eapply ci_cs_sel2; eauto.
  - intros G q T0 A S T H Hc. eapply ci_cs_sel1; eauto.
  - intros L G S1 T1 S2 T2 H1 H2 Hc. eapply ci_cs_all; eauto.
Qed.

Lemma ci_main_typ : forall G, ci_ctx G -> forall p T, G ⊢#t p : T -> ci_inv G p T.
Proof. intros G Hc p T H. exact (proj1 ci_main_gen _ _ _ H Hc _ eq_refl). Qed.

Lemma ci_main_sub : forall G, ci_ctx G -> forall S T, G ⊢#s S <: T -> ci_sub G S T.
Proof. intros G Hc S T H. exact (proj2 ci_main_gen _ _ _ H Hc). Qed.

(** under [wf], congruence-equivalent paths agree on typedness and chains meet *)
Lemma ci_cc_typed : forall G, inert G -> wf G -> forall p q, ci_cc G p q ->
  (ci_typed G p <-> ci_typed G q) /\ (ci_typed G p -> ci_meet G p q).
Proof.
  intros G Hi Hw p q H. induction H.
  - split; [tauto | intros; apply ci_meet_refl].
  - destruct IHci_cc as [H1 H2]. split.
    + tauto.
    + intros Hq. apply ci_meet_symm. apply H2. apply H1. auto.
  - destruct IHci_cc1 as [H1 H2]. destruct IHci_cc2 as [H3 H4]. split.
    + tauto.
    + intros Hp. eapply (ci_meet_trans Hi); [apply H2; auto | apply H4; apply H1; auto].
  - split.
    + split; intros _; [| eapply ci_typed_sngl; eauto]. eapply ci_ptyp_target; eauto.
    + intros _. apply ci_meet_chain. apply ci_chain_one; auto.
  - destruct IHci_cc as [H1 H2].
    assert (Hpre : forall x, ci_typed G (x • a) -> ci_typed G x).
    { intros x [U HU]. eapply ptyp_sel_prefix; eauto. }
    split; [split | ].
    + intros Hp. pose proof (Hpre _ Hp) as Hp0.
      destruct (ci_meet_sels Hi (a :: nil) (H2 Hp0) Hp) as [_ H3]. apply H3. discriminate.
    + intros Hq. pose proof (Hpre _ Hq) as Hq0.
      assert (Hp0 : ci_typed G p) by (apply H1; auto).
      pose proof (ci_meet_symm (H2 Hp0)) as Hm.
      destruct (ci_meet_sels Hi (a :: nil) Hm Hq) as [_ H3]. apply H3. discriminate.
    + intros Hp. pose proof (Hpre _ Hp) as Hp0.
      destruct (ci_meet_sels Hi (a :: nil) (H2 Hp0) Hp) as [H3 _]. exact H3.
Qed.

(** ** Part 11: the contract *)

Lemma ci_tight_precise : forall G p T, inert G -> ok G -> wf G ->
  G ⊢#t p : T -> exists U, G ⊢!! p : U.
Proof.
  intros G p T Hi Ho Hw H. eapply ci_inv_typed. eapply ci_main_typ; [| exact H].
  split; auto.
Qed.

Lemma ci_tight_all_inv : forall G p S T, inert G -> ok G -> wf G ->
  G ⊢#t p : ∀(S) T ->
  exists q S' T', sngl_chain G p q /\ G ⊢!! q : ∀(S') T' /\ G ⊢ S <: S' /\
    (exists L, forall z, z \notin L -> G & z ~ S ⊢ open_typ z T' <: open_typ z T).
Proof.
  intros G p S T Hi Ho Hw H. eapply ci_inv_all; auto.
  eapply ci_main_typ; [| exact H]. split; auto.
Qed.

Lemma tight_typdecl_inv : forall G p A S T, inert G -> ok G -> wf G ->
  G ⊢#t p : typ_rcd { A >: S <: T } ->
  exists r T0 P, sngl_chain G p r /\ G ⊢! r : T0 ⪼ typ_rcd { A >: P <: P } /\
                 G ⊢#s S <: P /\ G ⊢#s P <: T.
Proof.
  intros G p A S T Hi Ho Hw H.
  assert (Hc : ci_ctx G) by (split; auto).
  destruct (ci_inv_typdecl Hi (ci_main_typ Hc H)) as (r & T0 & P & K1 & K2 & K3 & K4).
  exists r, T0, P. repeat split; auto; apply ci_sub_tight; auto.
Qed.

Lemma tight_sngl_step : forall G p q, inert G -> ok G -> wf G ->
  G ⊢#t p : {{ q }} -> exists r, G ⊢!! p : {{ r }}.
Proof.
  intros G p q Hi Ho Hw H.
  assert (Hc : ci_ctx G) by (split; auto).
  destruct (ci_inv_sngl Hi (ci_main_typ Hc H)) as (Hs & _). auto.
Qed.

Lemma tight_sngl_conv : forall G p q, inert G -> ok G -> wf G ->
  G ⊢#t p : {{ q }} -> exists r, sngl_chain G p r /\ sngl_chain G q r.
Proof.
  intros G p q Hi Ho Hw H.
  assert (Hc : ci_ctx G) by (split; auto).
  destruct (ci_inv_sngl Hi (ci_main_typ Hc H)) as ((p1 & Hs) & Hcc & _).
  destruct (ci_cc_typed Hi Hw Hcc) as [_ H2].
  destruct (H2 (ci_typed_sngl Hs)) as (e & H3 & H4). eauto.
Qed.


(** * Part 0: basic facts on sngl_chain *)

Lemma cg_chain_trans : forall G u v w, sngl_chain G u v -> sngl_chain G v w -> sngl_chain G u w.
Proof.
  intros G u v w H. induction H; intros H2; auto.
  eapply sch_step; eauto.
Qed.

Lemma cg_chain_typed : forall G u r, sngl_chain G u r ->
  (exists U, G ⊢!! r : U) -> exists U, G ⊢!! u : U.
Proof.
  intros G u r H. induction H; intros [U HU]; eauto.
Qed.

(** chains from the same start are comparable *)
Lemma cg_chain_cmp : forall G, inert G -> forall u v, sngl_chain G u v ->
  forall w, sngl_chain G u w -> sngl_chain G v w \/ sngl_chain G w v.
Proof.
  intros G Hi u v H. induction H; intros w H2.
  - left. exact H2.
  - inversion H2; subst.
    + right. eapply sch_step; eauto.
    + assert (q = q0) by (eapply ptyp_sngl_unique; eauto). subst. eauto.
Qed.

Definition cg_stuck (G: ctx) (r: path) : Prop := forall s, ~ G ⊢!! r : {{ s }}.

Lemma cg_flow_rcd_stuck : forall G, inert G -> forall r T0 D, G ⊢! r : T0 ⪼ typ_rcd D -> cg_stuck G r.
Proof.
  intros G Hi r T0 D H s Hs.
  refine (ptyp_nonsngl_no_sngl Hi (pt2 H) _ Hs). intros q' E. discriminate.
Qed.

Lemma cg_chain_stuck : forall G, inert G -> forall u r, sngl_chain G u r -> cg_stuck G r ->
  forall w, sngl_chain G u w -> sngl_chain G w r.
Proof.
  intros G Hi u r H Hs w H2.
  destruct (cg_chain_cmp Hi H H2) as [H3 | H3]; auto.
  inversion H3; subst; auto.
  exfalso. eapply Hs; eauto.
Qed.

Lemma cg_stuck_chain : forall G u r, sngl_chain G u r -> cg_stuck G u -> u = r.
Proof.
  intros G u r H Hs. inversion H; subst; auto.
  exfalso. eapply Hs; eauto.
Qed.

(** field lifting *)
Lemma cg_sel_fields_cons : forall p a bs, p •• (a :: bs) = (p •• bs) • a.
Proof. intros [x cs] a bs. reflexivity. Qed.

Lemma cg_sel_fields_nil : forall p, p •• nil = p.
Proof. intros [x cs]. reflexivity. Qed.

Lemma cg_lift_fld_typed : forall G, inert G -> forall u v, sngl_chain G u v -> forall a,
  (exists U, G ⊢!! u • a : U) -> exists U, G ⊢!! v • a : U.
Proof.
  intros G Hi u v H. induction H; intros a [U HU]; eauto.
  destruct (ptyp_cases HU) as [(T0 & Hf) | (p0 & a0 & q0 & U0 & E & -> & Hp & Hq)].
  - exfalso. destruct (flow_sel_prefix Hf) as [T1 Hf1].
    refine (ptyp_nonsngl_no_sngl Hi (pt2 Hf1) _ H). intros q' E. discriminate.
  - apply sel_field_inj in E as [<- <-].
    assert (q0 = q) by (eapply ptyp_sngl_unique; eauto). subst.
    apply IHsngl_chain. eauto.
Qed.

Lemma cg_lift_fld : forall G, inert G -> forall u v, sngl_chain G u v -> forall a,
  (exists U, G ⊢!! v • a : U) -> sngl_chain G (u • a) (v • a).
Proof.
  intros G Hi u v H. induction H; intros a HU.
  - apply sch_refl.
  - assert (Hq : exists U, G ⊢!! q • a : U).
    { eapply cg_chain_typed; [apply IHsngl_chain; auto|]. exact HU. }
    destruct HU as [U HU], Hq as [U' Hq].
    eapply sch_step.
    + eapply pt2_sngl_trans; eauto.
    + apply IHsngl_chain. eauto.
Qed.

(** lifting along several fields, knowing the start is typed *)
Lemma cg_lift_flds_start : forall G, inert G -> forall u v, sngl_chain G u v -> forall bs,
  (exists U, G ⊢!! u •• bs : U) -> sngl_chain G (u •• bs) (v •• bs).
Proof.
  intros G Hi u v H bs. induction bs; intros HU.
  - rewrite !cg_sel_fields_nil. auto.
  - rewrite !cg_sel_fields_cons in *.
    destruct HU as [U HU]. destruct (@ptyp_sel_prefix _ _ _ _ HU) as [U' HU'].
    assert (IH := IHbs (ex_intro _ _ HU')).
    apply cg_lift_fld; auto.
    eapply cg_lift_fld_typed; [exact Hi | exact IH | eauto].
Qed.

(** lifting along several fields, knowing the end is typed *)
Lemma cg_lift_flds_end : forall G, inert G -> forall u v, sngl_chain G u v -> forall bs,
  (exists U, G ⊢!! v •• bs : U) -> sngl_chain G (u •• bs) (v •• bs).
Proof.
  intros G Hi u v H bs. induction bs; intros HU.
  - rewrite !cg_sel_fields_nil. auto.
  - rewrite !cg_sel_fields_cons in *.
    destruct HU as [U HU]. destruct (@ptyp_sel_prefix _ _ _ _ HU) as [U' HU'].
    assert (IH := IHbs (ex_intro _ _ HU')).
    apply cg_lift_fld; auto. eauto.
Qed.

(** the key leaf lemma: two aliased paths [a], [b] (with a common chain endpoint) select
    the same chain endpoint after appending the same fields *)
Lemma cg_leaf : forall G, inert G -> forall a b r0 bs r,
  sngl_chain G a r0 -> sngl_chain G b r0 ->
  sngl_chain G (a •• bs) r -> cg_stuck G r -> (exists U, G ⊢!! r : U) ->
  sngl_chain G (b •• bs) r.
Proof.
  intros G Hi a b r0 bs r Ha Hb Hr Hs Ht.
  assert (Hta : exists U, G ⊢!! a •• bs : U) by (eapply cg_chain_typed; eauto).
  pose proof (cg_lift_flds_start Hi Ha bs Hta) as H1.
  pose proof (cg_chain_stuck Hi Hr Hs H1) as H2.
  assert (Ht0 : exists U, G ⊢!! r0 •• bs : U) by (eapply cg_chain_typed; eauto).
  pose proof (cg_lift_flds_end Hi Hb bs Ht0) as H3.
  eapply cg_chain_trans; eauto.
Qed.

(** * Part 1: general to tight *)

Lemma cg_repl_path : forall p q A, repl_typ p q (p ↓ A) (q ↓ A).
Proof. intros [x cs] [y ds] A. exact (rpath (p_sel x cs) (p_sel y ds) nil A). Qed.

Lemma cg_chain_ty : forall G q r, sngl_chain G q r -> (exists U, G ⊢!! r : U) ->
  exists U, G ⊢#t q : U.
Proof.
  intros G q r H Hr. destruct (cg_chain_typed H Hr) as [U HU]. eauto using ty_prec_t.
Qed.

Lemma cg_sel1_chain : forall G p r, sngl_chain G p r ->
  forall T0 A P, G ⊢! r : T0 ⪼ typ_rcd { A >: P <: P } -> G ⊢#s p ↓ A <: P.
Proof.
  intros G p r H. induction H; intros T0 A P Hf.
  - eapply subtyp_sel1_t; eauto.
  - specialize (IHsngl_chain _ _ _ Hf).
    assert (Hq : exists U, G ⊢#t q : U).
    { eapply cg_chain_ty; eauto. exists (typ_rcd { A >: P <: P }). eapply pt2; eauto. }
    destruct Hq as [U Hq].
    eapply subtyp_trans_t; [| exact IHsngl_chain].
    eapply subtyp_sngl_pq_t; [apply ty_prec_t; eauto | exact Hq | apply cg_repl_path].
Qed.

Lemma cg_sel2_chain : forall G p r, sngl_chain G p r ->
  forall T0 A P, G ⊢! r : T0 ⪼ typ_rcd { A >: P <: P } -> G ⊢#s P <: p ↓ A.
Proof.
  intros G p r H. induction H; intros T0 A P Hf.
  - eapply subtyp_sel2_t; eauto.
  - specialize (IHsngl_chain _ _ _ Hf).
    assert (Hq : exists U, G ⊢#t q : U).
    { eapply cg_chain_ty; eauto. exists (typ_rcd { A >: P <: P }). eapply pt2; eauto. }
    destruct Hq as [U Hq].
    eapply subtyp_trans_t; [exact IHsngl_chain |].
    eapply subtyp_sngl_qp_t; [apply ty_prec_t; eauto | exact Hq | apply cg_repl_path].
Qed.

Lemma cg_general_to_tight_mut :
  (forall G t T, G ⊢ t : T -> forall p, t = trm_path p -> inert G -> ok G -> wf G -> G ⊢#t p : T) /\
  (forall x bs G d D, x; bs; G ⊢ d : D -> True) /\
  (forall x bs G ds T, x; bs; G ⊢ ds :: T -> True) /\
  (forall G S T, G ⊢ S <: T -> inert G -> ok G -> wf G -> G ⊢#s S <: T).
Proof.
  pose proof (ty_mutind
    (fun G t T _ => forall p, t = trm_path p -> inert G -> ok G -> wf G -> G ⊢#t p : T)
    (fun x bs G d D _ => True)
    (fun x bs G ds T _ => True)
    (fun G S T _ => inert G -> ok G -> wf G -> G ⊢#s S <: T)) as H.
  simpl in H. apply H; clear H; try (intros; exact I); try (intros; discriminate).
  - (* ty_var *)
    intros x T G Hb p Hp Hi Hok Hwf. inversion Hp; subst.
    apply ty_prec_t. eapply pt2. apply pf_bind; auto.
  - (* ty_new_elim *)
    intros G p a T _ IH p0 Hp Hi Hok Hwf. inversion Hp; subst.
    apply ty_new_elim_t. apply IH; auto.
  - intros G p a T _ IH p0 Hp Hi Hok Hwf. inversion Hp; subst.
    apply ty_rcd_intro_t. apply IH; auto.
  - intros G p q T _ IH1 _ IH2 p0 Hp Hi Hok Hwf. inversion Hp; subst.
    eapply ty_sngl_t; [apply IH1 | apply IH2]; auto.
  - intros G p q a T _ IH1 _ IH2 p0 Hp Hi Hok Hwf. inversion Hp; subst.
    eapply ty_path_elim_t; [apply IH1 | apply IH2]; auto.
  - intros G p T _ IH p0 Hp Hi Hok Hwf. inversion Hp; subst.
    apply ty_rec_intro_t. apply IH; auto.
  - intros G p T _ IH p0 Hp Hi Hok Hwf. inversion Hp; subst.
    apply ty_rec_elim_t. apply IH; auto.
  - intros G p T U _ IH1 _ IH2 p0 Hp Hi Hok Hwf. inversion Hp; subst.
    apply ty_and_intro_t; [apply IH1 | apply IH2]; auto.
  - intros G t T U _ IH1 _ IH2 p Hp Hi Hok Hwf.
    eapply ty_sub_t; [apply IH1 | apply IH2]; auto.
  - intros; apply subtyp_top_t.
  - intros; apply subtyp_bot_t.
  - intros; apply subtyp_refl_t.
  - intros G S T U _ IH1 _ IH2 Hi Hok Hwf. eapply subtyp_trans_t; eauto.
  - intros; apply subtyp_and11_t.
  - intros; apply subtyp_and12_t.
  - intros G S T U _ IH1 _ IH2 Hi Hok Hwf. apply subtyp_and2_t; auto.
  - intros G T U a _ IH Hi Hok Hwf. apply subtyp_fld_t; auto.
  - intros G S1 S2 T1 T2 A _ IH1 _ IH2 Hi Hok Hwf. apply subtyp_typ_t; auto.
  - intros G p q T T' U _ IH1 _ IH2 Hr Hi Hok Hwf.
    eapply subtyp_sngl_pq_t; [apply IH1 | apply IH2 | exact Hr]; auto.
  - intros G p q T T' U _ IH1 _ IH2 Hr Hi Hok Hwf.
    eapply subtyp_sngl_qp_t; [apply IH1 | apply IH2 | exact Hr]; auto.
  - (* sel2 *)
    intros G p A S T _ IH Hi Hok Hwf.
    destruct (tight_typdecl_inv Hi Hok Hwf (IH p eq_refl Hi Hok Hwf)) as (r & T0 & P & Hc & Hf & H1 & H2).
    eapply subtyp_trans_t; [exact H1 |]. eapply cg_sel2_chain; eauto.
  - (* sel1 *)
    intros G p A S T _ IH Hi Hok Hwf.
    destruct (tight_typdecl_inv Hi Hok Hwf (IH p eq_refl Hi Hok Hwf)) as (r & T0 & P & Hc & Hf & H1 & H2).
    eapply subtyp_trans_t; [| exact H2]. eapply cg_sel1_chain; eauto.
  - (* all *)
    intros L G S1 T1 S2 T2 Hs _ Hb _ Hi Hok Hwf.
    eapply subtyp_all_t; eauto.
Qed.

Lemma general_to_tight_typ : forall G p T, inert G -> ok G -> wf G ->
  G ⊢ trm_path p : T -> G ⊢#t p : T.
Proof.
  intros G p T Hi Hok Hwf H. exact (proj1 cg_general_to_tight_mut _ _ _ H p eq_refl Hi Hok Hwf).
Qed.

Lemma general_to_tight_sub : forall G S T, inert G -> ok G -> wf G ->
  G ⊢ S <: T -> G ⊢#s S <: T.
Proof.
  intros G S T Hi Hok Hwf H. exact (proj2 (proj2 (proj2 cg_general_to_tight_mut)) _ _ _ H Hi Hok Hwf).
Qed.

(** * Part 2: inversion of subtyping between function types *)

(** ** replacement: symmetry and opening *)

Lemma cg_repl_sym_mut :
  (forall p q T T', repl_typ p q T T' -> repl_typ q p T' T) /\
  (forall p q D D', repl_dec p q D D' -> repl_dec q p D' D).
Proof.
  apply repl_mutind; intros; try (constructor; auto; fail).
Qed.

Lemma cg_repl_sym : forall p q T T', repl_typ p q T T' -> repl_typ q p T' T.
Proof. exact (proj1 cg_repl_sym_mut). Qed.

Lemma cg_closed_flds : forall p bs, closed_path p -> closed_path (p •• bs).
Proof.
  intros [x cs] bs [y [ds E]]. inversion E; subst. simpl. exists y, (bs ++ ds). reflexivity.
Qed.

Lemma cg_open_closed : forall p k z, closed_path p -> open_rec_path k z p = p.
Proof. intros [x cs] k z [y [ds E]]. inversion E; subst. reflexivity. Qed.

Lemma cg_repl_open_mut :
  (forall p q T T', repl_typ p q T T' -> closed_path p -> closed_path q -> forall k z,
     repl_typ p q (open_rec_typ k z T) (open_rec_typ k z T')) /\
  (forall p q D D', repl_dec p q D D' -> closed_path p -> closed_path q -> forall k z,
     repl_dec p q (open_rec_dec k z D) (open_rec_dec k z D')).
Proof.
  apply repl_mutind; intros; simpl; try (constructor; auto; fail).
  - rename bs into cs.
    rewrite (cg_open_closed k z (cg_closed_flds cs H)), (cg_open_closed k z (cg_closed_flds cs H0)).
    apply rpath.
  - rename bs into cs.
    rewrite (cg_open_closed k z (cg_closed_flds cs H)), (cg_open_closed k z (cg_closed_flds cs H0)).
    apply rsngl.
Qed.

Lemma cg_repl_open : forall p q T T' k z, closed_path p -> closed_path q ->
  repl_typ p q T T' -> repl_typ p q (open_rec_typ k z T) (open_rec_typ k z T').
Proof. intros. exact (proj1 cg_repl_open_mut _ _ _ _ H1 H H0 k z). Qed.

(** ** general subtyping from a replacement *)

Definition cg_pair (p q a b: path) : Prop := (a = p /\ b = q) \/ (a = q /\ b = p).

Lemma cg_pair_sym : forall p q a b, cg_pair p q a b -> cg_pair p q b a.
Proof. unfold cg_pair. intros. intuition. Qed.

Lemma cg_gen_repl : forall G p q U a b T T',
  G ⊢ trm_path p : {{ q }} -> G ⊢ trm_path q : U -> cg_pair p q a b ->
  repl_typ a b T T' -> G ⊢ T <: T'.
Proof.
  intros G p q U a b T T' Hp Hq [[-> ->] | [-> ->]] Hr.
  - eapply subtyp_sngl_pq; eauto.
  - eapply subtyp_sngl_qp; eauto.
Qed.

(** ** narrowing the binder of a subtyping *)

Lemma cg_narrow : forall G S1 S2 X Y (L: fset var), ok G -> G ⊢ S2 <: S1 ->
  (forall w, w \notin L -> G & w ~ S1 ⊢ open_typ w X <: open_typ w Y) ->
  exists L': fset var, forall z, z \notin L' -> G & z ~ S2 ⊢ open_typ z X <: open_typ z Y.
Proof.
  intros G S1 S2 X Y L Hok Hs Hb.
  exists (L \u dom G \u fv_env G \u fv_typ S1 \u fv_typ S2 \u fv_typ X \u fv_typ Y).
  intros z Hz.
  destruct (var_fresh (L \u dom G \u fv_env G \u fv_typ S1 \u fv_typ S2 \u fv_typ X \u fv_typ Y \u \{z}))
    as [w Hw].
  repeat rewrite notin_union in Hz. repeat rewrite notin_union in Hw. destruct Hz as (Hz1 & Hz2 & Hz3 & Hz4 & Hz5 & Hz6 & Hz7).
  destruct Hw as (Hw1 & Hw2 & Hw3 & Hw4 & Hw5 & Hw6 & Hw7 & Hw8).
  rewrite notin_singleton in Hw8.
  assert (Hokz : ok (G & z ~ S2)) by (apply ok_push; auto).
  assert (Hty : G & z ~ S2 ⊢ trm_path (pvar z) : subst_typ w (pvar z) S1).
  { rewrite subst_fresh_typ_1 by auto.
    eapply ty_sub; [apply ty_var; apply binds_push_eq |].
    apply weaken_subtyp_app; auto. }
  pose proof (rename_subtyp (G := G) (x := z) (x' := w) (S := S1) (S' := S2) Hokz Hw2
    Hw8 Hw3 Hw5 (Hb w Hw1) Hty) as H.
  rewrite !subst_open_typ in H by auto.
  rewrite !open_typ_p_pvar in H. exact H.
Qed.

(** ** the "inhabitation" predicate for a virtual path of type [∀(A) B] *)

Inductive cg_inh (G: ctx) (A B: typ) : typ -> Prop :=
| cgi_all : forall (L: fset var) C D,
    G ⊢ C <: A ->
    (forall z, z \notin L -> G & z ~ C ⊢ open_typ z B <: open_typ z D) ->
    cg_inh G A B (∀(C) D)
| cgi_top : cg_inh G A B typ_top
| cgi_and : forall M N, cg_inh G A B M -> cg_inh G A B N -> cg_inh G A B (M ∧ N)
| cgi_sel : forall p r T0 A' P,
    sngl_chain G p r -> G ⊢! r : T0 ⪼ typ_rcd { A' >: P <: P } ->
    cg_inh G A B P -> cg_inh G A B (p ↓ A').

(** replacement preserves inhabitation, given a chain-convergence of the two paths *)
Lemma cg_repl_inh : forall G A B, inert G -> ok G ->
  forall p q U, G ⊢ trm_path p : {{ q }} -> G ⊢ trm_path q : U ->
  forall r0, sngl_chain G p r0 -> sngl_chain G q r0 ->
  forall a b, cg_pair p q a b ->
  forall M N, repl_typ a b M N -> cg_inh G A B M -> cg_inh G A B N.
Proof.
  intros G A B Hi Hok p q U Hp Hq r0 Hcp Hcq.
  assert (Hcl : closed_path p /\ closed_path q).
  { split; [destruct (typed_path_closed Hp) as (x & bs & ->) | destruct (typed_path_closed Hq) as (x & bs & ->)];
    exists x, bs; reflexivity. }
  destruct Hcl as [Hclp Hclq].
  assert (Hpair : forall a b, cg_pair p q a b -> closed_path a /\ closed_path b).
  { intros a b [[-> ->] | [-> ->]]; auto. }
  intros a b Hab M N Hr. revert Hab.
  revert a b M N Hr.
  refine (proj1 (repl_mutind
    (fun a b M N _ => cg_pair p q a b -> cg_inh G A B M -> cg_inh G A B N)
    (fun a b D D' _ => True) _ _ _ _ _ _ _ _ _ _ _)).
  - intros a b D1 D2 _ _ _ Hinh. inversion Hinh.
  - intros a b T1 T2 U0 _ IH Hab Hinh. inversion Hinh; subst. apply cgi_and; auto.
  - intros a b T1 T2 U0 _ IH Hab Hinh. inversion Hinh; subst. apply cgi_and; auto.
  - (* leaf *)
    intros a b bs A0 Hab Hinh. inversion Hinh; subst.
    destruct Hab as [[-> ->] | [-> ->]].
    + eapply cgi_sel; [| eauto | eauto].
      exact (@cg_leaf G Hi p q r0 bs _ Hcp Hcq H1 (cg_flow_rcd_stuck Hi H2) (ex_intro _ _ (pt2 H2))).
    + eapply cgi_sel; [| eauto | eauto].
      exact (@cg_leaf G Hi q p r0 bs _ Hcq Hcp H1 (cg_flow_rcd_stuck Hi H2) (ex_intro _ _ (pt2 H2))).
  - intros a b T1 T2 _ IH Hab Hinh. inversion Hinh.
  - (* rall1 *)
    intros a b T1 T2 U0 Hr _ Hab Hinh. inversion Hinh; subst.
    assert (Hsub : G ⊢ T2 <: T1).
    { exact (cg_gen_repl Hp Hq (cg_pair_sym Hab) (cg_repl_sym Hr)). }
    destruct (@cg_narrow G T1 T2 B U0 L Hok Hsub H2) as [L' HL'].
    apply cgi_all with (L := L'); [eapply subtyp_trans; [exact Hsub | eauto] | exact HL'].
  - (* rall2 *)
    intros a b T1 T2 U0 Hr _ Hab Hinh. inversion Hinh; subst.
    destruct (Hpair _ _ Hab) as [Hc1 Hc2].
    eapply cgi_all with (L := L \u dom G); [eauto |].
    intros z Hz. rewrite notin_union in Hz. destruct Hz as [Hz1 Hz2].
    assert (Hokz : ok (G & z ~ U0)) by (apply ok_push; auto).
    eapply subtyp_trans; [apply H2; auto |].
    eapply cg_gen_repl with (G := G & z ~ U0) (p := p) (q := q) (U := U) (a := a) (b := b);
      [ apply weaken_trm_app; auto | apply weaken_trm_app; auto | exact Hab | ].
    apply cg_repl_open; auto.
  - intros a b bs Hab Hinh. inversion Hinh.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
Qed.

Scheme cg_ty_trm_t_ind := Induction for ty_trm_t Sort Prop
  with cg_subtyp_t_ind := Induction for subtyp_t Sort Prop.
Combined Scheme cg_t_mutind from cg_ty_trm_t_ind, cg_subtyp_t_ind.

(** ** Closure of inhabitation under tight subtyping *)

Section CgClosure.

(** NEEDED FROM Sig1 (not yet there): a tight singleton typing relates the chains of the two
    paths.  To be provided by CoreInv.v (invertible typing of singleton types). *)
Hypothesis cg_conv : forall G p q, inert G -> ok G -> wf G ->
  G ⊢#t p : {{ q }} -> exists r, sngl_chain G p r /\ sngl_chain G q r.

Lemma cg_closure : forall G A B, forall M N, G ⊢#s M <: N ->
  inert G -> ok G -> wf G -> cg_inh G A B M -> cg_inh G A B N.
Proof.
  intros G A B M N Hs.
  revert G M N Hs.
  refine (proj2 (cg_t_mutind
    (fun G t T _ => True)
    (fun G M N _ => inert G -> ok G -> wf G -> cg_inh G A B M -> cg_inh G A B N)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ )).
  1-9: intros; exact I.
  - intros G T Hi Hok Hwf H. apply cgi_top.
  - intros G T Hi Hok Hwf H. inversion H.
  - intros G T Hi Hok Hwf H. exact H.
  - intros G S T U _ IH1 _ IH2 Hi Hok Hwf H. apply IH2; auto.
  - intros G T U Hi Hok Hwf H. inversion H; auto.
  - intros G T U Hi Hok Hwf H. inversion H; auto.
  - intros G S T U _ IH1 _ IH2 Hi Hok Hwf H. apply cgi_and; auto.
  - intros G T U a _ IH Hi Hok Hwf H. inversion H.
  - intros G S1 S2 T1 T2 A0 _ IH1 _ IH2 Hi Hok Hwf H. inversion H.
  - (* sngl_pq *)
    intros G p q T T' U Htp _ Htq _ Hr Hi Hok Hwf H.
    destruct (cg_conv Hi Hok Hwf Htp) as (r0 & Hc1 & Hc2).
    pose proof (proj1 (tight_to_general G) _ _ Htp) as Hp.
    pose proof (proj1 (tight_to_general G) _ _ Htq) as Hq.
    eapply (cg_repl_inh Hi Hok Hp Hq Hc1 Hc2 (a := p) (b := q)); eauto.
    left; auto.
  - (* sngl_qp *)
    intros G p q T T' U Htp _ Htq _ Hr Hi Hok Hwf H.
    destruct (cg_conv Hi Hok Hwf Htp) as (r0 & Hc1 & Hc2).
    pose proof (proj1 (tight_to_general G) _ _ Htp) as Hp.
    pose proof (proj1 (tight_to_general G) _ _ Htq) as Hq.
    eapply (cg_repl_inh Hi Hok Hp Hq Hc1 Hc2 (a := q) (b := p)); eauto.
    right; auto.
  - (* sel2 *)
    intros G q T0 A0 S T Hf Hi Hok Hwf H.
    pose proof (flow_typ_dec_tight Hi Hf) as E. subst T.
    eapply cgi_sel; [apply sch_refl | exact Hf | exact H].
  - (* sel1 *)
    intros G q T0 A0 S T Hf Hi Hok Hwf H.
    inversion H; subst.
    assert (Hst := cg_flow_rcd_stuck Hi Hf).
    pose proof (cg_stuck_chain H2 Hst) as E. subst r.
    destruct (flow_typ_dec_unique Hi H3 Hf) as [E1 E2]. subst. exact H4.
  - (* all *)
    intros L G S1 T1 S2 T2 Hs Hb Hi Hok Hwf H.
    inversion H as [L0 C D H1 H2 | | |]; subst.
    destruct (@cg_narrow G S1 S2 B T1 L0 Hok Hs H2) as [L' HL'].
    assert (Hfin : exists L'' : fset var, forall z, z \notin L'' ->
      G & z ~ S2 ⊢ open_typ z B <: open_typ z T2).
    { exists (L' \u L). intros z Hz. rewrite notin_union in Hz. destruct Hz as [Hz1 Hz2].
      eapply subtyp_trans; [apply HL'; auto | apply Hb; auto]. }
    destruct Hfin as [L'' HL''].
    apply cgi_all with (L := L''); [eapply subtyp_trans; [exact Hs | exact H1] | exact HL''].
Qed.

Lemma cg_all_sub_inv : forall G A B C D, inert G -> ok G -> wf G ->
  G ⊢ ∀(A) B <: ∀(C) D ->
  G ⊢ C <: A /\ (exists L, forall z, z \notin L -> G & z ~ C ⊢ open_typ z B <: open_typ z D).
Proof.
  intros G A B C D Hi Hok Hwf Hs.
  pose proof (general_to_tight_sub Hi Hok Hwf Hs) as Ht.
  assert (H0 : cg_inh G A B (∀(A) B)).
  { apply cgi_all with (L := \{}); [apply subtyp_refl | intros; apply subtyp_refl]. }
  pose proof (cg_closure Ht Hi Hok Hwf H0) as H1.
  inversion H1 as [L C' D' H2 H3 | | |]; subst.
  split; [exact H2 | exists L; exact H3].
Qed.

End CgClosure.

(** * Final packaging

   [general_to_tight_typ] and [general_to_tight_sub] above are exactly the statements of Sig2.v.

   [cg_all_sub_inv] (after the section: first argument is the chain-convergence hypothesis
   [cg_conv]) is [all_sub_inv] of Sig2.v.  It needs ONE fact that is not in Sig1.v:

   Lemma tight_sngl_conv : forall G p q, inert G -> ok G -> wf G ->
     G ⊢#t p : {{ q }} -> exists r, sngl_chain G p r /\ sngl_chain G q r.

   As soon as Sig1.v provides [tight_sngl_conv] (with this exact statement), the Sig2 statement is
   obtained by

   Lemma all_sub_inv : forall G A B C D, inert G -> ok G -> wf G ->
     G ⊢ ∀(A) B <: ∀(C) D ->
     G ⊢ C <: A /\ (exists L, forall z, z \notin L -> G & z ~ C ⊢ open_typ z B <: open_typ z D).
   Proof. exact (cg_all_sub_inv tight_sngl_conv). Qed.
*)

Definition all_sub_inv := cg_all_sub_inv tight_sngl_conv.

(* The general-typing contract lemmas.  The invertible-typing theory of CoreInv.v works for general
   derivations directly and needs only [inert G] and [ok G]; [wf G] is not used. *)

Lemma typed_path_precise : forall G p T, inert G -> ok G -> wf G ->
  G ⊢ trm_path p : T -> exists U, G ⊢!! p : U.
Proof.
  intros G p T Hi Ho Hw H. eapply ci_typed_path_precise; eauto.
Qed.

Lemma path_all_inv : forall G p S T, inert G -> ok G -> wf G ->
  G ⊢ trm_path p : ∀(S) T ->
  exists q S' T', sngl_chain G p q /\ G ⊢!! q : ∀(S') T' /\ G ⊢ S <: S' /\
    (exists L, forall z, z \notin L -> G & z ~ S ⊢ open_typ z T' <: open_typ z T).
Proof.
  intros G p S T Hi Ho Hw H. eapply ci_gen_all_inv; eauto.
Qed.

Lemma wf_push_typed : forall G x T1,
  inert (G & x ~ T1) -> ok (G & x ~ T1) -> wf G ->
  (forall bs q, G & x ~ T1 ⊢! p_sel (avar_f x) bs : {{q}} ⪼ {{q}} ->
     exists T'', G & x ~ T1 ⊢ trm_path q : T'') ->
  wf (G & x ~ T1).
Proof.
  intros G x T1 Hi Ho Hw H.
  apply wfe_push; auto.
  - apply ok_push_inv in Ho as [_ Hx]. exact Hx.
  - intros bs q Hf. destruct (H bs q Hf) as [T'' HT].
    eapply ci_typed_path_precise; eauto.
Qed.


(** * Stage 0: generic helpers *)

Lemma hp_star_trans : forall (A: Type) (R: A -> A -> Prop) a b c,
  star R a b -> star R b c -> star R a c.
Proof.
  intros A R a b c H. induction H; intros H2; auto.
  eapply star_step; eauto.
Qed.

Lemma hp_star_one : forall (A: Type) (R: A -> A -> Prop) a b, R a b -> star R a b.
Proof. intros. eapply star_step; eauto. apply star_refl. Qed.

(** weakening of value_intro *)
Lemma hp_weaken_value_intro : forall G G' v T,
  value_intro G v T -> ok (G & G') -> value_intro (G & G') v T.
Proof.
  intros G G' v T [(S & t & U & L & -> & -> & H) | (S & ds & L & -> & -> & H)] Hok.
  - left. exists S t U (L \u dom (G & G')). repeat split; auto.
    intros z Hz.
    assert (Hok2 : ok (G & G' & z ~ S)) by (apply ok_push; auto).
    apply (weaken_trm (G1 := G) (G2 := G') (G3 := z ~ S)); auto.
  - right. exists S ds (L \u dom (G & G')). repeat split; auto.
    intros z Hz.
    assert (Hok2 : ok (G & G' & z ~ open_typ z S)) by (apply ok_push; auto).
    apply (weaken_defs (G1 := G) (G2 := G') (G3 := z ~ open_typ z S)); auto.
Qed.

Definition hp_binds_weak := good_heap_binds_weak hp_weaken_value_intro.

(** * Stage 1: definitions, opening, conjuncts *)

Lemma hp_label_open_def : forall k p d, label_of_def (open_rec_def_p k p d) = label_of_def d.
Proof. intros. destruct d; reflexivity. Qed.

Lemma hp_get_def_open : forall k p ds l d',
  get_def l (open_rec_defs_p k p ds) = Some d' ->
  exists d, get_def l ds = Some d /\ d' = open_rec_def_p k p d.
Proof.
  intros k p ds. induction ds; intros l d' H; simpl in H.
  - discriminate.
  - rewrite hp_label_open_def in H. simpl. case_if.
    + inversion H; subst. eauto.
    + eauto.
Qed.

(** a defs_has in the opened definitions comes from a defs_has in the raw ones *)
Lemma hp_defs_has_open : forall p ds a t',
  defs_has (open_defs_p p ds) { a := t' } ->
  exists t, defs_has ds { a := t } /\ t' = open_defrhs_p p t.
Proof.
  intros p ds a t' H. unfold defs_has in H. simpl in H.
  unfold open_defs_p in H.
  apply hp_get_def_open in H as (d & Hd & E).
  destruct d as [A T | b t]; simpl in E; try discriminate.
  inversion E; subst. exists t. split; auto.
Qed.

Lemma hp_defs_conj : forall ds x bs G R,
  x; bs; G ⊢ ds :: R -> forall D, sub_conj R (typ_rcd D) ->
  exists d, defs_has ds d /\ x; bs; G ⊢ d : D.
Proof.
  induction ds as [| ds' IH d]; intros x bs G R H D Hc.
  - inversion H.
  - inversion H as [? ? ? ? ? Hdd0 | ? ? ? ? ? ? ? Hds Hdd Hhn]; subst.
    + apply sub_conj_rcd_inv in Hc. subst.
      exists d. split; auto. unfold defs_has. simpl. case_if; auto.
    + apply sub_conj_and_rcd_inv in Hc as [Hc | Hc].
      * destruct (IH _ _ _ _ Hds _ Hc) as (d0 & Hh & Ht).
        exists d0. split; auto.
        unfold defs_has in *. simpl.
        assert (Hne : label_of_def d <> label_of_def d0).
        { intro E. unfold defs_hasnt in Hhn. rewrite E in Hhn. rewrite Hhn in Hh. discriminate. }
        case_if; first [exact Hh | exfalso; apply Hne; assumption].
      * apply sub_conj_rcd_inv in Hc. subst.
        exists d. split; auto. unfold defs_has. simpl. case_if; auto.
Qed.

(** * Stage 2: objects at heap variables *)

Lemma hp_top_obj : forall γ G x S0,
  good_heap γ G -> binds x (μ S0) G ->
  exists ds, binds x (ν(S0) ds) γ /\
    x; nil; G ⊢ open_defs x ds :: open_typ x S0.
Proof.
  intros γ G x S0 Hg Hb.
  destruct (good_heap_binds_ctx Hg Hb) as (v & Hv & _).
  destruct (hp_binds_weak Hg Hv) as (T & Hb' & _ & Hvi).
  assert (T = μ S0) by (eapply binds_functional; eauto). subst T.
  destruct Hvi as [(S & t & U & L & -> & E & _) | (S & ds & L & -> & E & Hd)].
  - discriminate.
  - injection E as <-. exists ds. split; auto.
    pose proof (good_heap_ok_ctx Hg) as Hok.
    pick_fresh_gen (L \u fv_defs ds \u fv_typ S0 \u fv_env G \u \{x} \u dom G) z.
    assert (Hz : z \notin L) by notin_solve.
    assert (Hok2 : ok (G & z ~ open_typ z S0)) by (apply ok_push; auto).
    assert (Hb2 : G ⊢ trm_path (pvar x) : open_typ x S0).
    { pose proof (ty_rec_elim (ty_var Hb)) as H.
      rewrite open_typ_p_pvar in H. exact H. }
    apply new_intro_inst with (z := z); auto; try notin_solve.
Qed.

(** * Stage 3: inversion of field definitions *)

Lemma hp_inv_new : forall x bs G a rhs V,
  x; bs; G ⊢ { a := rhs } : { a ⦂ μ V } ->
  exists ds', rhs = defv (ν(V) ds') /\
    x; (a :: bs); G ⊢ open_defs_p ((p_sel (avar_f x) bs) • a) ds' ::
                        open_typ_p ((p_sel (avar_f x) bs) • a) V.
Proof.
  intros x bs G a rhs V H. inversion H; subst. eauto.
Qed.

Lemma hp_inv_all : forall x bs G a rhs U V,
  x; bs; G ⊢ { a := rhs } : { a ⦂ ∀(U) V } ->
  exists T t, rhs = defv (λ(T) t) /\ G ⊢ trm_val (λ(T) t) : ∀(U) V.
Proof.
  intros x bs G a rhs U V H. inversion H; subst. eauto.
Qed.

Lemma hp_inv_path : forall x bs G a rhs q,
  x; bs; G ⊢ { a := rhs } : { a ⦂ {{ q }} } ->
  rhs = defp q /\ exists T, G ⊢ trm_path q : T.
Proof.
  intros x bs G a rhs q H. inversion H; subst. eauto.
Qed.

(** * Stage 4: reaching nested objects *)

Definition hp_obj_inv (γ: sta) (G: ctx) (x: var) (bs: fields) (V: typ) : Prop :=
  exists ds,
    γ ⟦ p_sel (avar_f x) bs ⤳ defv (ν(V) ds) ⟧ /\
    x; bs; G ⊢ open_defs_p (p_sel (avar_f x) bs) ds :: open_typ_p (p_sel (avar_f x) bs) V.

Lemma hp_field : forall γ G x bs V a U ds,
  γ ⟦ p_sel (avar_f x) bs ⤳ defv (ν(V) ds) ⟧ ->
  x; bs; G ⊢ open_defs_p (p_sel (avar_f x) bs) ds :: open_typ_p (p_sel (avar_f x) bs) V ->
  sub_conj (open_typ_p (p_sel (avar_f x) bs) V) (typ_rcd { a ⦂ U }) ->
  exists t, γ ⟦ (p_sel (avar_f x) bs) • a ⤳ open_defrhs_p (p_sel (avar_f x) bs) t ⟧ /\
    x; bs; G ⊢ { a := open_defrhs_p (p_sel (avar_f x) bs) t } : { a ⦂ U }.
Proof.
  intros γ G x bs V a U ds Hl Hty Hc.
  destruct (hp_defs_conj Hty Hc) as (d & Hh & Hd).
  pose proof (label_of_def_dec_typ Hd) as Hlab. simpl in Hlab.
  destruct d as [A0 T0 | b rhs]; simpl in Hlab; [discriminate |].
  injection Hlab as <-.
  destruct (hp_defs_has_open _ _ Hh) as (t & Hh2 & ->).
  exists t. split; auto.
  eapply lookup_sel_v; eauto.
Qed.

Lemma hp_obj : forall γ G, good_heap γ G ->
  forall p T U, G ⊢! p : T ⪼ U ->
  forall x bs V, p = p_sel (avar_f x) bs -> T = μ V -> hp_obj_inv γ G x bs V.
Proof.
  intros γ G Hg p T U H.
  induction H; intros x0 bs0 V Hp HT.
  - inversion Hp; subst. clear Hp.
    destruct (hp_top_obj Hg H0) as (ds & Hv & Hd).
    exists ds. split.
    + apply lookup_var. auto.
    + rewrite open_defs_p_pvar, open_typ_p_pvar. auto.
  - destruct (flow_path H) as (y & cs & ->).
    simpl in Hp. inversion Hp; subst; clear Hp.
    destruct (flow_to_rcd_root (good_heap_inert Hg) H) as (V' & ls & E & _ & Hc).
    subst.
    destruct (IHprecise_flow Hg _ _ _ eq_refl eq_refl) as (ds & Hl & Hty).
    destruct (hp_field Hl Hty Hc) as (t & Hl2 & Hd).
    destruct (hp_inv_new Hd) as (ds' & E & Hty').
    exists ds'. rewrite E in Hl2. split; auto.
  - eauto.
  - eauto.
  - eauto.
Qed.

(** * Stage 5: singleton flows correspond to lookup steps *)

Lemma hp_sngl : forall γ G, good_heap γ G ->
  forall p T q, G ⊢! p : T ⪼ {{ q }} ->
  γ ⟦ p ⤳ defp q ⟧ /\ exists T'', G ⊢ trm_path q : T''.
Proof.
  intros γ G Hg p T q H.
  pose proof (good_heap_inert Hg) as Hi.
  pose proof (flow_to_sngl Hi H) as E. subst T.
  destruct (flow_root_cases H) as [(x & -> & Hb) | (p0 & a & T0 & -> & Hf)].
  - exfalso. pose proof (inert_binds Hi Hb) as Hin. inversion Hin.
  - destruct (flow_path Hf) as (y & cs & ->).
    destruct (flow_to_rcd_root Hi Hf) as (V & ls & -> & _ & Hc).
    destruct (hp_obj Hg Hf eq_refl eq_refl) as (ds & Hl & Hty).
    destruct (hp_field Hl Hty Hc) as (t & Hl2 & Hd).
    destruct (hp_inv_path Hd) as (E & Hq).
    rewrite E in Hl2. split; auto.
Qed.

Lemma hp_ptyp_sngl : forall γ G, good_heap γ G ->
  forall p T, G ⊢!! p : T -> forall q, T = {{ q }} -> γ ⟦ p ⤳ defp q ⟧.
Proof.
  intros γ G Hg p T H. induction H; intros q0 E.
  - subst. eapply hp_sngl; eauto.
  - injection E as <-. apply lookup_sel_p. apply IHprecise_typing2_1; [exact Hg | reflexivity].
Qed.

Lemma hp_chain : forall γ G, good_heap γ G ->
  forall p q, sngl_chain G p q -> γ ⟦ defp p ⤳* defp q ⟧.
Proof.
  intros γ G Hg p q H. induction H.
  - apply star_refl.
  - eapply star_step; [| exact IHsngl_chain].
    eapply hp_ptyp_sngl; eauto.
Qed.

(** * Stage 6: lambda flows *)

Lemma hp_flow_all : forall γ G, good_heap γ G ->
  forall p T S V, G ⊢! p : T ⪼ ∀(S) V ->
  exists S' t, γ ⟦ defp p ⤳* defv (λ(S') t) ⟧ /\ G ⊢ trm_val (λ(S') t) : ∀(S) V.
Proof.
  intros γ G Hg p T S V H.
  pose proof (good_heap_inert Hg) as Hi.
  pose proof (flow_to_all Hi H) as E. subst T.
  destruct (flow_root_cases H) as [(x & -> & Hb) | (p0 & a & T0 & -> & Hf)].
  - destruct (good_heap_binds_ctx Hg Hb) as (v & Hv & _).
    destruct (hp_binds_weak Hg Hv) as (T & Hb' & _ & Hvi).
    assert (T = ∀(S) V) by (eapply binds_functional; eauto). subst T.
    destruct Hvi as [(S1 & t & U & L & -> & E & Hbody) | (S1 & ds & L & -> & E & _)];
      [| discriminate].
    injection E as E1 E2. subst S1 U.
    exists S t. split.
    + apply hp_star_one. apply lookup_var. auto.
    + eapply ty_all_intro; eauto.
  - destruct (flow_path Hf) as (y & cs & ->).
    destruct (flow_to_rcd_root Hi Hf) as (V0 & ls & -> & _ & Hc).
    destruct (hp_obj Hg Hf eq_refl eq_refl) as (ds & Hl & Hty).
    destruct (hp_field Hl Hty Hc) as (t & Hl2 & Hd).
    destruct (hp_inv_all Hd) as (T1 & t1 & E & Ht).
    rewrite E in Hl2.
    exists T1 t1. split; auto.
    apply hp_star_one. auto.
Qed.

Lemma hp_ptyp_all : forall γ G, good_heap γ G ->
  forall p S V, G ⊢!! p : ∀(S) V ->
  exists S' t, γ ⟦ defp p ⤳* defv (λ(S') t) ⟧ /\ G ⊢ trm_val (λ(S') t) : ∀(S) V.
Proof.
  intros γ G Hg p S V H.
  destruct (ptyp_cases H) as [(T0 & Hf) | (? & ? & ? & ? & _ & E & _)]; [| discriminate].
  eapply hp_flow_all; eauto.
Qed.

(** * Stage 7: narrowing of the bound variable *)

Lemma hp_narrow_trm : forall G S S'' t B z z',
  ok (G & z ~ S) -> z' # G -> z' <> z -> z' \notin fv_env G ->
  z' \notin fv_typ S -> z' \notin fv_typ S'' ->
  z' \notin fv_trm t -> z' \notin fv_typ B ->
  G ⊢ S <: S'' ->
  G & z' ~ S'' ⊢ open_trm z' t : open_typ z' B ->
  G & z ~ S ⊢ open_trm z t : open_typ z B.
Proof.
  intros G S S'' t B z z' Hok Hz' Hne Hfv Hf1 Hf2 Hf3 Hf4 Hsub Hty.
  assert (Hv : G & z ~ S ⊢ trm_path (pvar z) : subst_typ z' (pvar z) S'').
  { rewrite subst_fresh_typ_1 by auto.
    apply ty_sub with (T := S).
    - apply ty_var. apply binds_push_eq.
    - apply weaken_subtyp_app; auto. }
  pose proof (rename_trm Hok Hz' Hne Hfv Hf1 Hty Hv) as H.
  rewrite subst_open_trm in H by auto.
  rewrite subst_open_typ in H by auto.
  rewrite open_trm_p_pvar, open_typ_p_pvar in H. exact H.
Qed.

Lemma hp_narrow_sub : forall G S S'' B C z z',
  ok (G & z ~ S) -> z' # G -> z' <> z -> z' \notin fv_env G ->
  z' \notin fv_typ S -> z' \notin fv_typ S'' ->
  z' \notin fv_typ B -> z' \notin fv_typ C ->
  G ⊢ S <: S'' ->
  G & z' ~ S'' ⊢ open_typ z' B <: open_typ z' C ->
  G & z ~ S ⊢ open_typ z B <: open_typ z C.
Proof.
  intros G S S'' B C z z' Hok Hz' Hne Hfv Hf1 Hf2 Hf3 Hf4 Hsub Hty.
  assert (Hv : G & z ~ S ⊢ trm_path (pvar z) : subst_typ z' (pvar z) S'').
  { rewrite subst_fresh_typ_1 by auto.
    apply ty_sub with (T := S).
    - apply ty_var. apply binds_push_eq.
    - apply weaken_subtyp_app; auto. }
  pose proof (rename_subtyp Hok Hz' Hne Hfv Hf1 Hty Hv) as H.
  rewrite !subst_open_typ in H by auto.
  rewrite !open_typ_p_pvar in H. exact H.
Qed.

(** * Stage 8: canonical forms for functions *)

Lemma heap_canonical_fun : forall γ G p S T, good_heap γ G -> wf G ->
  G ⊢ trm_path p : ∀(S) T ->
  exists S' t, γ ⟦ defp p ⤳* defv (λ(S') t) ⟧ /\
    (exists L, forall z, z \notin L -> G & z ~ S ⊢ open_trm z t : open_typ z T).
Proof.
  intros γ G p S T Hg Hwf Hty.
  pose proof (good_heap_inert Hg) as Hi.
  pose proof (good_heap_ok_ctx Hg) as Hok.
  destruct (path_all_inv Hi Hok Hwf Hty) as (q & S1 & T1 & Hch & Hq & Hsub & (L1 & Hsub2)).
  pose proof (hp_chain Hg Hch) as Hl1.
  destruct (hp_ptyp_all Hg Hq) as (S2 & t & Hl2 & Hlam).
  destruct (ty_val_inversion Hlam) as (T2 & _ & _ & Hsub3 & Hvi).
  destruct Hvi as [(S3 & t3 & U & L & E1 & E2 & Hbody) | (S3 & ds & L & E1 & _)];
    [| discriminate].
  injection E1 as E1a E1b. subst S3 t3. subst T2.
  destruct (all_sub_inv Hi Hok Hwf Hsub3) as (Hsub4 & (L2 & Hsub5)).
  exists S2 t. split.
  { eapply hp_star_trans; eauto. }
  exists (L \u L1 \u L2 \u dom G \u fv_env G \u fv_typ S \u fv_typ S1 \u fv_typ S2 \u
          fv_typ U \u fv_typ T1 \u fv_trm t).
  intros z Hz.
  assert (HzL : z \notin L1) by notin_solve.
  assert (HzG : z # G) by notin_solve.
  assert (Hokz : ok (G & z ~ S)) by (apply ok_push; auto).
  pick_fresh_gen (L \u L2 \u dom G \u fv_env G \u fv_typ S \u fv_typ S1 \u fv_typ S2 \u
                  fv_typ U \u fv_typ T1 \u fv_trm t \u \{z}) z'.
  assert (Hne : z' <> z) by (intro E; apply Fr; subst; rewrite in_union; right;
                              apply in_singleton_self).
  assert (HS2 : G ⊢ S <: S2) by (eapply subtyp_trans; eauto).
  assert (Hb : G & z ~ S ⊢ open_trm z t : open_typ z U).
  { eapply hp_narrow_trm with (S'' := S2) (z' := z'); eauto; try notin_solve. }
  assert (Hs : G & z ~ S ⊢ open_typ z U <: open_typ z T1).
  { eapply hp_narrow_sub with (S'' := S1) (z' := z'); eauto; try notin_solve. }
  eapply ty_sub; [exact Hb |].
  eapply subtyp_trans; [exact Hs |].
  apply Hsub2. notin_solve.
Qed.

(** * Stage 9: pushing a value preserves wf

    The circularity: the endpoint [q] of a singleton declaration of the new
    object is typed (by [ty_def_path]) in the extended context [G & x ~ T1],
    and obtaining a precise type of [q] there through [Sig1.typed_path_precise]
    needs [wf (G & x ~ T1)], the very statement being proved.  We isolate the
    weakest statement that breaks the circle as a section hypothesis: [wf] of a
    pushed context follows from [wf G] if the endpoints of the new variable's
    singleton flows are merely TYPED (not necessarily precisely typed). *)

Lemma hp_push_good_heap : forall γ G x v T1,
  good_heap γ G -> x # G -> value_intro G v T1 ->
  good_heap (γ & x ~ v) (G & x ~ T1).
Proof.
  intros γ G x v T1 Hg Hx Hv.
  assert (Hxγ : x # γ).
  { rewrite <- (good_heap_dom Hg). auto. }
  apply good_push; auto.
  eapply value_intro_inert; eauto.
Qed.

Lemma hp_wf_push_flows : forall γ G x v T1,
  good_heap γ G -> x # G -> value_intro G v T1 ->
  forall bs q, G & x ~ T1 ⊢! p_sel (avar_f x) bs : {{ q }} ⪼ {{ q }} ->
  exists T'', G & x ~ T1 ⊢ trm_path q : T''.
Proof.
  intros γ G x v T1 Hg Hx Hv bs q Hf.
  pose proof (hp_push_good_heap Hg Hx Hv) as Hg'.
  destruct (hp_sngl Hg' Hf) as (_ & H). exact H.
Qed.

Section WfPush.

Hypothesis hp_wf_typed : forall G x T1,
  inert (G & x ~ T1) -> ok (G & x ~ T1) -> wf G ->
  (forall bs q, G & x ~ T1 ⊢! p_sel (avar_f x) bs : {{ q }} ⪼ {{ q }} ->
     exists T'', G & x ~ T1 ⊢ trm_path q : T'') ->
  wf (G & x ~ T1).

Lemma hp_wf_push_value : forall γ G x v T1, good_heap γ G -> wf G -> x # G ->
  value_intro G v T1 -> wf (G & x ~ T1).
Proof.
  intros γ G x v T1 Hg Hwf Hx Hv.
  pose proof (hp_push_good_heap Hg Hx Hv) as Hg'.
  apply hp_wf_typed.
  - eapply good_heap_inert; eauto.
  - eapply good_heap_ok_ctx; eauto.
  - auto.
  - eapply hp_wf_push_flows; eauto.
Qed.

End WfPush.

Definition wf_push_value := hp_wf_push_value wf_push_typed.

(** * Invariant *)

Definition sf_inv (γ: sta) (G: ctx) : Prop := good_heap γ G /\ wf G.

(** * Inversion lemmas *)

Lemma sf_let_inv : forall G t u U,
  G ⊢ trm_let t u : U ->
  exists L T0 U0, G ⊢ t : T0 /\
    (forall x, x \notin L -> G & x ~ T0 ⊢ open_trm x u : U0) /\ G ⊢ U0 <: U.
Proof.
  intros G t u U H. dependent induction H.
  - exists L T U. split; [auto | split; [auto | apply subtyp_refl]].
  - destruct (IHty_trm t u eq_refl) as (L & T0 & U0 & H1 & H2 & H3).
    exists L T0 U0. split; [auto | split; [auto | eapply subtyp_trans; eauto]].
Qed.

Lemma sf_app_inv : forall G p q U,
  G ⊢ trm_app p q : U ->
  exists S T0, G ⊢ trm_path p : ∀(S) T0 /\ G ⊢ trm_path q : S /\
    G ⊢ open_typ_p q T0 <: U.
Proof.
  intros G p q U H. dependent induction H.
  - exists S T. repeat split; auto. apply subtyp_refl.
  - destruct (IHty_trm p q eq_refl) as (S & T0 & H1 & H2 & H3).
    exists S T0. repeat split; auto. eapply subtyp_trans; eauto.
Qed.

(** * Determinism of lookup *)

Lemma sf_sel_ne : forall p a x, p • a = pvar x -> False.
Proof. intros [y bs] a x H. simpl in H. discriminate. Qed.

Lemma sf_sel_ne' : forall p a x, pvar x = p • a -> False.
Proof. intros [y bs] a x H. simpl in H. discriminate. Qed.

Ltac sf_sel_contra := exfalso; first [(eapply sf_sel_ne; eassumption) | (eapply sf_sel_ne'; eassumption)].

Lemma sf_sel_inj : forall p a p0 a0, p • a = p0 • a0 -> p = p0 /\ a = a0.
Proof.
  intros [x bs] a [x0 bs0] a0 H. simpl in H. inversion H; subst. auto.
Qed.

Ltac sf_sel_inj_tac :=
  match goal with
  | H : _ = _ |- _ =>
    let H1 := fresh in let H2 := fresh in
    destruct (sf_sel_inj _ _ _ _ H) as [H1 H2]; subst; clear H
  end.

Lemma sf_lookup_fun : forall γ a b, lookup_step γ a b ->
  forall c, lookup_step γ a c -> b = c.
Proof.
  intros γ a b H. induction H; intros c Hc.
  - inversion Hc; subst; try sf_sel_contra.
    f_equal. eapply binds_functional; eauto.
  - inversion Hc; subst; (try sf_sel_contra); (try sf_sel_inj_tac).
    + apply IHlookup_step in H2. inversion H2. reflexivity.
    + apply IHlookup_step in H1. discriminate.
  - inversion Hc; subst; (try sf_sel_contra); (try sf_sel_inj_tac).
    + apply IHlookup_step in H3. discriminate.
    + apply IHlookup_step in H2. inversion H2; subst.
      unfold defs_has in *. simpl in H0, H4. rewrite H0 in H4. inversion H4. reflexivity.
Qed.

Lemma sf_lookup_star_fun : forall γ a b, star (lookup_step γ) a b ->
  forall e, star (lookup_step γ) a e ->
  (forall d, ~ lookup_step γ b d) -> (forall d, ~ lookup_step γ e d) -> b = e.
Proof.
  intros γ a b H. induction H; intros e Hc Hb Hc'.
  - inversion Hc; subst; auto. exfalso. eapply Hb; eauto.
  - inversion Hc; subst.
    + exfalso. eapply Hc'; eauto.
    + assert (b = b0) by (eapply sf_lookup_fun; eauto). subst.
      eapply IHstar; eauto.
Qed.

Lemma sf_lookup_lambda_fun : forall γ p S t S' t',
  γ ⟦ defp p ⤳* defv (λ(S) t) ⟧ -> γ ⟦ defp p ⤳* defv (λ(S') t') ⟧ ->
  S = S' /\ t = t'.
Proof.
  intros. assert (defv (λ(S) t) = defv (λ(S') t')).
  { eapply sf_lookup_star_fun; eauto; intros d Hd; inversion Hd. }
  inversion H1. auto.
Qed.

(** * Preservation *)

Lemma sf_preservation : forall s s', s ⟼ s' ->
  forall G T, sf_inv (fst s) G -> G ⊢ snd s : T ->
  exists G', (exists G'', G' = G & G'') /\ sf_inv (fst s') G' /\ G' ⊢ snd s' : T.
Proof.
  intros s s' Hred. induction Hred; intros G T0 [HG HW] Ht; simpl in *.
  - (* red_app *)
    destruct (sf_app_inv Ht) as (S & T1 & Hp & Hq & Hsub).
    destruct (heap_canonical_fun HG HW Hp) as (S' & t' & Hl & L & Hbody).
    destruct (sf_lookup_lambda_fun H Hl) as [-> ->].
    exists G. split; [exists (empty : ctx); rewrite concat_empty_r; auto |].
    split; [split; auto |].
    pick_fresh_gen (L \u dom G \u fv_env G \u fv_typ S \u fv_typ T1 \u fv_trm t' \u fv_path p) z.
    assert (Hok: ok (G & z ~ S)) by (apply ok_push; eauto using good_heap_ok_ctx; notin_solve).
    assert (Hb := Hbody z ltac:(notin_solve)).
    assert (Hs: G ⊢ trm_path p : subst_typ z p S).
    { rewrite subst_fresh_typ_1; [auto | notin_solve]. }
    pose proof (subst_top_trm Hok ltac:(notin_solve) ltac:(notin_solve) Hs Hb) as Hr.
    rewrite subst_open_trm in Hr by notin_solve.
    rewrite subst_open_typ in Hr by notin_solve.
    eapply ty_sub; eauto.
  - (* red_let_val *)
    destruct (sf_let_inv Ht) as (L & T1 & U0 & Hv & Hbody & Hsub).
    destruct (ty_val_inversion Hv) as (T2 & Ht2 & Hin & Hs2 & Hvi).
    assert (Hxg: x # G) by (rewrite (good_heap_dom HG); auto).
    assert (Hok: ok (G & x ~ T2)) by (apply ok_push; eauto using good_heap_ok_ctx).
    exists (G & x ~ T2). split; [exists (x ~ T2); auto |].
    split; [split; [eapply good_push; eauto | eapply wf_push_value; eauto] |].
    pick_fresh_gen (L \u dom G \u \{x} \u fv_env G \u fv_typ T1 \u fv_typ U0 \u fv_typ T2 \u fv_trm t) y.
    assert (Hb := Hbody y ltac:(notin_solve)).
    assert (Hs: G & x ~ T2 ⊢ trm_path (pvar x) : subst_typ y (pvar x) T1).
    { rewrite subst_fresh_typ_1 by notin_solve.
      eapply ty_sub; [apply ty_var; apply binds_push_eq |].
      apply weaken_subtyp_app; auto. }
    pose proof (rename_trm Hok ltac:(notin_solve) ltac:(notin_solve) ltac:(notin_solve) ltac:(notin_solve) Hb Hs) as Hr.
    rewrite subst_open_trm in Hr by notin_solve.
    rewrite open_trm_p_pvar in Hr.
    rewrite subst_fresh_typ_1 in Hr by notin_solve.
    eapply ty_sub; [exact Hr |]. apply weaken_subtyp_app; auto.
  - (* red_let_path *)
    destruct (sf_let_inv Ht) as (L & T1 & U0 & Hv & Hbody & Hsub).
    exists G. split; [exists (empty : ctx); rewrite concat_empty_r; auto |].
    split; [split; auto |].
    pick_fresh_gen (L \u dom G \u fv_env G \u fv_typ T1 \u fv_typ U0 \u fv_trm t \u fv_path p) y.
    assert (Hok: ok (G & y ~ T1)) by (apply ok_push; eauto using good_heap_ok_ctx; notin_solve).
    assert (Hb := Hbody y ltac:(notin_solve)).
    assert (Hs: G ⊢ trm_path p : subst_typ y p T1).
    { rewrite subst_fresh_typ_1; [auto | notin_solve]. }
    pose proof (subst_top_trm Hok ltac:(notin_solve) ltac:(notin_solve) Hs Hb) as Hr.
    rewrite subst_open_trm in Hr by notin_solve.
    rewrite subst_fresh_typ_1 in Hr by notin_solve.
    eapply ty_sub; eauto.
  - (* red_let_tgt *)
    destruct (sf_let_inv Ht) as (L & T1 & U0 & Hv & Hbody & Hsub).
    destruct (IHHred G T1 (conj HG HW) Hv) as (G' & [G'' ->] & [HG' HW'] & Ht').
    simpl in *.
    assert (Hok: ok (G & G'')) by (eauto using good_heap_ok_ctx).
    eexists. split; [exists G''; reflexivity |].
    split; [split; auto |].
    eapply ty_sub; [| apply weaken_subtyp_app; eauto].
    eapply ty_let with (L := L \u dom (G & G'')); [exact Ht' |].
    intros x Hx.
    apply weaken_trm with (G2 := G'') (G3 := x ~ T1).
    + apply Hbody. notin_solve.
    + apply ok_push; [exact Hok | notin_solve].
Qed.

(** * Progress *)

Lemma sf_progress : forall t γ G T, sf_inv γ G -> G ⊢ t : T ->
  norm_form t \/ exists s', (γ, t) ⟼ s'.
Proof.
  induction t; intros γ G T0 [HG HW] Ht.
  - left. constructor.
  - right. destruct (sf_app_inv Ht) as (S & T1 & Hp & Hq & Hsub).
    destruct (heap_canonical_fun HG HW Hp) as (S' & t' & Hl & L & Hbody).
    eexists. eapply red_app. exact Hl.
  - right. destruct (sf_let_inv Ht) as (L & T1 & U0 & Hv & Hbody & Hsub).
    destruct (IHt1 γ G T1 (conj HG HW) Hv) as [Hn | [s' Hs]].
    + inversion Hn; subst.
      * eexists. apply red_let_path.
      * pick_fresh_gen (dom γ) x. exists (γ & x ~ v, open_trm x t2). apply red_let_val. notin_solve.
    + destruct s' as [γ' t']. eexists. apply red_let_tgt. exact Hs.
  - left. constructor.
Qed.

(** * Safety *)

Definition sf_diverges (s: sta * trm) : Prop := infseq red s.

Lemma sf_infseq_or_stuck : forall s,
  infseq red s \/ exists s', star red s s' /\ forall s'', ~ red s' s''.
Proof.
  intros s. destruct (classic (exists s', star red s s' /\ forall s'', ~ red s' s'')) as [H | H].
  - right. exact H.
  - left.
    assert (Hall: forall s0, (forall s', star red s0 s' -> exists s'', red s' s'') -> infseq red s0).
    { cofix CH. intros s0 Hs0.
      destruct (Hs0 s0 (star_refl _ s0)) as [s1 H1].
      refine (@infseq_step _ red s0 s1 H1 (CH s1 _)).
      intros s' Hs'. apply Hs0. eapply star_step; eauto. }
    apply Hall. intros s' Hs'.
    apply NNPP. intros Hn. apply H. exists s'. split; auto.
    intros s'' Hs''. apply Hn. eauto.
Qed.

Lemma sf_preservation_star : forall T s s', star red s s' ->
  forall G, sf_inv (fst s) G -> G ⊢ snd s : T ->
  exists G', sf_inv (fst s') G' /\ G' ⊢ snd s' : T.
Proof.
  intros T s s' H. induction H; intros G Hi Ht.
  - eauto.
  - destruct (sf_preservation H Hi Ht) as (G' & _ & Hi' & Ht').
    eapply IHstar; eauto.
Qed.

Theorem safety_main t T :
  empty ⊢ t : T ->
  sf_diverges (empty, t) \/
  (exists γ u G, (empty, t) ⟼* (γ, u) /\
            norm_form u /\
            G ⊢ u : T /\
            γ ⫶ G /\
            wf G /\
            inert G).
Proof.
  intros Ht.
  destruct (sf_infseq_or_stuck (empty, t)) as [Hinf | ([γ u] & Hstar & Hstuck)].
  - left. exact Hinf.
  - right.
    assert (Hi: sf_inv empty empty) by (split; [apply good_empty | apply wfe_empty]).
    destruct (sf_preservation_star Hstar (G := empty) Hi Ht) as (G & [HG HW] & Hu).
    simpl in *.
    exists γ, u, G. repeat split; auto.
    + destruct (sf_progress (conj HG HW) Hu) as [Hn | [s' Hs]]; auto.
      exfalso. eapply Hstuck; eauto.
    + eapply good_heap_well_typed; eauto.
    + eapply good_heap_inert; eauto.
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

  Proof. intros H. exact (safety_main H). Qed.
End Safety.
