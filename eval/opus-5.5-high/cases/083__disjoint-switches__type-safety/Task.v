Require Import TLC.LibLN.

Require Import Program.Equality.

Require Import Coq.Lists.ListSet.

Require Import Lists.List.

Require Import equivalence.

Inductive Ord : typ -> Prop :=
| o_int   : Ord t_int
| o_arrow : forall t1 t2, Ord (t_arrow t1 t2)
| o_unit  : Ord t_unit
| o_prim  : forall i, Ord (t_prim i).

Definition DisjSpec PG A B := forall C, Ord C -> not (declarative_subtyping PG C (t_and A B)).

Notation "PG ||- A *s B" := (DisjSpec PG A B) (at level 80).

Module Typing_part.

Export Notations.

Inductive exp : Set :=
 | e_var_b  : nat -> exp
 | e_var_f  : var -> exp
 | e_lit    : nat -> exp
 | e_abs    : exp -> exp
 | e_app    : exp -> exp -> exp
 | e_typeof : exp -> typ -> exp -> typ -> exp -> exp
 | e_null   : exp
 | e_new    : MetatheoryAtom.Atom.atom -> exp.

Notation "x ~: T" := (x ~ T)
 (at level 23, left associativity) : env_scope.

Definition env := LibEnv.env typ.

Fixpoint open_exp_wrt_exp_rec (k:nat) (e_5:exp) (e__6:exp) {struct e__6}: exp :=
  match e__6 with
  | (e_var_b nat) => If (k = nat) then e_5 else (e_var_b nat)
  | (e_var_f x) => e_var_f x
  | (e_lit i5) => e_lit i5
  | (e_abs e) => e_abs (open_exp_wrt_exp_rec (S k) e_5 e)
  | (e_app e1 e2) => e_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | (e_typeof e A e1 B e2) => e_typeof (open_exp_wrt_exp_rec k e_5 e) A (open_exp_wrt_exp_rec (S k) e_5 e1) B (open_exp_wrt_exp_rec (S k) e_5 e2)
  | (e_null) => e_null
  | e_new A  => e_new A
end.

Definition open_exp_wrt_exp e_5 e__6 := open_exp_wrt_exp_rec 0 e__6 e_5.

Notation "t 'open_ee_var' x" := (open_exp_wrt_exp t (e_var_f x)) (at level 67).

Inductive lc_exp : exp -> Prop :=
 | lc_e_var_f : forall (x:var),
     (lc_exp (e_var_f x))
 | lc_e_lit : forall i5,
     (lc_exp (e_lit i5))
 | lc_e_abs : forall (L:vars) (e:exp),
      ( forall x , x \notin  L  -> lc_exp  ( open_exp_wrt_exp e (e_var_f x) )  )  ->
     (lc_exp (e_abs e))
 | lc_e_app : forall (e1 e2:exp),
     (lc_exp e1) ->
     (lc_exp e2) ->
     (lc_exp (e_app e1 e2))
 | lc_e_typeof : forall (L:vars) (e:exp) (A:typ) (e1:exp) (B:typ) (e2:exp),
     (lc_exp e) ->
     ( forall x , x \notin  L  -> lc_exp  ( open_exp_wrt_exp e1 (e_var_f x) )  ) ->
     ( forall x , x \notin  L  -> lc_exp  ( open_exp_wrt_exp e2 (e_var_f x) )  ) ->
     (lc_exp (e_typeof e A e1 B e2))
 | lec_e_null :
     lc_exp e_null
 | lc_e_new : forall A,
     lc_exp (e_new A).

Inductive value : exp -> Prop :=
 | val_int : forall i5,
     value (e_lit i5)
 | val_abs : forall e,
     lc_exp (e_abs e) ->
     value (e_abs e)
 | val_null :
     value e_null
 | val_new  : forall P,
     value  (e_new P).

Inductive findtype : exp -> typ -> Prop :=
 | findtype_int : forall i5,
     findtype (e_lit i5) t_int
 | findtype_arrow : forall (e:exp),
     lc_exp (e_abs e) ->
     findtype  (e_abs e) (t_arrow t_top t_bot)
 | findtype_null :
     findtype e_null t_unit
 | find_type_new : forall P,
     findtype (e_new P) (t_prim P).

Inductive typing (PG:envp) : env -> exp -> typ -> Prop :=
 | typ_lit : forall (G:env) i5,
      ok  G  ->
      okenvp PG ->
     typing PG G (e_lit i5) t_int
 | typ_null : forall G,
      ok G ->
      okenvp PG ->
      typing PG G e_null t_unit
 | typ_var : forall (G:env) (x:var) (A:typ),
      ok  G  ->
      okenvp PG ->
      wft PG A ->
      binds  x A G  ->
     typing PG G (e_var_f x) A
 | typ_app : forall (G:env) (e1 e2:exp) (B A:typ),
     okenvp PG -> wft PG A -> wft PG B ->
     typing PG G e1 (t_arrow A B) ->
     typing PG G e2 A ->
     typing PG G (e_app e1 e2) B
 | typ_sub : forall (G:env) (e:exp) (A B:typ),
     typing PG G e B ->
     declarative_subtyping PG B A ->
     typing PG G e A
 | typ_abs : forall (L:vars) (G:env) (e:exp) (A B:typ),
      okenvp PG -> wft PG A -> wft PG B ->
      ( forall x , x \notin  L  -> typing PG (G & x ~: A )   ( open_exp_wrt_exp e (e_var_f x) ) B )  ->
     typing PG G (e_abs e) (t_arrow A B)
 | typ_typeof : forall (L:vars) (G:env) (e:exp) (A:typ) (e1:exp) (B:typ) (e2:exp) (C:typ),
     typing PG G e (t_union A B) ->
     ( forall x , x \notin  L  -> typing PG  (G & x ~: A )   ( open_exp_wrt_exp e1 (e_var_f x) ) C ) ->
     ( forall x , x \notin  L  -> typing PG  (G & x ~: B )   ( open_exp_wrt_exp e2 (e_var_f x) ) C ) ->
     PG ||- A *s B ->
     typing PG G (e_typeof e A e1 B e2) C
 | typ_prim : forall i G,
    ok G ->
    okenvp PG -> wft PG (t_prim i) ->
     typing PG G (e_new i) (t_prim i).

Reserved Notation "PG ||- e --> e'" (at level 80).

Inductive step (PG:envp) : exp -> exp -> Prop :=
 | step_appl : forall (e1 e2 e1':exp),
     lc_exp e2 ->
     PG ||- e1 --> e1' ->
     PG ||- (e_app e1 e2) --> (e_app e1' e2)
 | step_appr : forall (v e e':exp),
     value v ->
     PG ||- e --> e' ->
     PG ||- (e_app v e) --> (e_app v e')
 | step_beta : forall (e:exp) (v:exp),
     lc_exp (e_abs e) ->
     value v ->
     PG ||- e_app  (e_abs e) v --> (open_exp_wrt_exp e v)
 | step_typeof : forall (e:exp) (A:typ) (e1:exp) (B:typ) (e2 e':exp),
     lc_exp (e_typeof e A e1 B e2) ->
     PG ||- e --> e' ->
     PG ||- (e_typeof e A e1 B e2) --> (e_typeof e' A e1 B e2)
 | step_typeofl : forall (v:exp) (A:typ) (e1:exp) (B:typ) (e2:exp) (C:typ),
     lc_exp (e_typeof v A e1 B e2) ->
     value v ->
     findtype v C ->
     declarative_subtyping PG C A ->
     PG ||- (e_typeof v A e1 B e2) -->  (open_exp_wrt_exp e1 v)
 | step_typeofr : forall (v:exp) (A:typ) (e1:exp) (B:typ) (e2:exp) (C:typ),
    lc_exp (e_typeof v A e1 B e2) ->
     value v ->
     findtype v C ->
     declarative_subtyping PG C B ->
     PG ||- (e_typeof v A e1 B e2) -->  (open_exp_wrt_exp  e2 v )
where "PG ||- e --> e'" := (step PG e e') : env_scope.

Require Import Program.Equality.

(** * Helper infrastructure *)

Fixpoint fv_exp (e:exp) : vars :=
  match e with
  | e_var_b _ => \{}
  | e_var_f x => \{x}
  | e_lit _ => \{}
  | e_abs e => fv_exp e
  | e_app e1 e2 => fv_exp e1 \u fv_exp e2
  | e_typeof e A e1 B e2 => fv_exp e \u fv_exp e1 \u fv_exp e2
  | e_null => \{}
  | e_new _ => \{}
  end.

Fixpoint subst_exp (z:var) (u:exp) (e:exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f x => If x = z then u else e_var_f x
  | e_lit i => e_lit i
  | e_abs e => e_abs (subst_exp z u e)
  | e_app e1 e2 => e_app (subst_exp z u e1) (subst_exp z u e2)
  | e_typeof e A e1 B e2 =>
      e_typeof (subst_exp z u e) A (subst_exp z u e1) B (subst_exp z u e2)
  | e_null => e_null
  | e_new a => e_new a
  end.

Ltac gather_vars :=
  let A := gather_vars_with (fun x : vars => x) in
  let B := gather_vars_with (fun x : var => \{x}) in
  let C := gather_vars_with (fun x : env => dom x) in
  let D := gather_vars_with (fun x : exp => fv_exp x) in
  constr:(A \u B \u C \u D).

Ltac pick_fresh x :=
  let L := gather_vars in (pick_fresh_gen L x).

Tactic Notation "apply_fresh" constr(T) "as" ident(x) :=
  apply_fresh_base T gather_vars x.

Lemma open_rec_core : forall e j v i u, i <> j ->
  open_exp_wrt_exp_rec j v e = open_exp_wrt_exp_rec i u (open_exp_wrt_exp_rec j v e) ->
  e = open_exp_wrt_exp_rec i u e.
Proof.
  induction e; introv Neq Equ; simpl in *; inversion Equ; f_equal; eauto.
  repeat (case_if; simpl in *; subst); auto; false.
Qed.

Lemma open_rec_lc : forall u, lc_exp u -> forall k t,
  open_exp_wrt_exp_rec k t u = u.
Proof.
  induction 1; intros; simpl; f_equal; auto.
  - pick_fresh x. symmetry. apply open_rec_core with (j:=0) (v:=e_var_f x); auto.
    symmetry. apply H0. auto.
  - pick_fresh x. symmetry. apply open_rec_core with (j:=0) (v:=e_var_f x); auto.
    symmetry. apply H1. auto.
  - pick_fresh x. symmetry. apply open_rec_core with (j:=0) (v:=e_var_f x); auto.
    symmetry. apply H3. auto.
Qed.

Lemma subst_open_rec : forall x u w e k, lc_exp u ->
  subst_exp x u (open_exp_wrt_exp_rec k w e) =
  open_exp_wrt_exp_rec k (subst_exp x u w) (subst_exp x u e).
Proof.
  induction e; intros; simpl; f_equal; auto.
  all: repeat (case_if; simpl); auto; rewrite open_rec_lc; auto.
Qed.

Lemma subst_open_var : forall x y u e, y <> x -> lc_exp u ->
  open_exp_wrt_exp (subst_exp x u e) (e_var_f y) =
  subst_exp x u (open_exp_wrt_exp e (e_var_f y)).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite subst_open_rec; auto.
  simpl. case_if; try solve [false]; auto.
Qed.

Lemma subst_intro_rec : forall x u e k, x \notin fv_exp e ->
  open_exp_wrt_exp_rec k u e = subst_exp x u (open_exp_wrt_exp_rec k (e_var_f x) e).
Proof.
  induction e; intros; simpl in *; f_equal; auto.
  all: repeat (case_if; simpl in *); subst; auto; try solve [false].
  all: exfalso; apply H; apply in_singleton_self.
Qed.

Lemma subst_intro : forall x u e, x \notin fv_exp e ->
  open_exp_wrt_exp e u = subst_exp x u (open_exp_wrt_exp e (e_var_f x)).
Proof. intros. unfold open_exp_wrt_exp. apply subst_intro_rec; auto. Qed.

Lemma typing_lc : forall PG G e T, typing PG G e T -> lc_exp e.
Proof.
  induction 1.
  - apply lc_e_lit.
  - apply lec_e_null.
  - apply lc_e_var_f.
  - apply lc_e_app; auto.
  - auto.
  - apply lc_e_abs with (L:=L); auto.
  - apply lc_e_typeof with (L:=L); auto.
  - apply lc_e_new.
Qed.

Lemma wft_weaken : forall PG A p, wft PG A -> wft (p :: PG) A.
Proof.
  induction 1; try solve [constructor; auto].
  apply wft_prim with (A:=A). simpl. right. auto.
Qed.

Lemma okenvp_binds_wft : forall PG, okenvp PG -> forall i A,
  List.In (i, A) PG -> wft PG A.
Proof.
  induction 1; simpl; intros i0 A0 Hin; try solve [false].
  - destruct Hin as [Heq|Hin].
    + inversion Heq; subst. constructor.
    + apply wft_weaken. eauto.
  - destruct Hin as [Heq|Hin].
    + inversion Heq; subst. apply wft_weaken. auto.
    + apply wft_weaken. eauto.
Qed.

Lemma okenvp_binds_form : forall PG, okenvp PG -> forall i A,
  List.In (i, A) PG -> A = t_top \/ exists j, A = t_prim j.
Proof.
  induction 1; simpl; intros i0 A0 Hin; try solve [false].
  - destruct Hin as [Heq|Hin].
    + inversion Heq; subst. auto.
    + eauto.
  - destruct Hin as [Heq|Hin].
    + inversion Heq; subst. eauto.
    + eauto.
Qed.

Lemma sub_regular : forall PG A B, declarative_subtyping PG A B ->
  okenvp PG /\ wft PG A /\ wft PG B.
Proof.
  induction 1; intuition auto using wft_arrow, wft_and, wft_or, wft_top, wft_bot.
  all: try solve [inversion H1; auto | inversion H2; auto | inversion H3; auto].
  all: try solve [apply wft_prim with (A:=A); auto].
  all: eapply okenvp_binds_wft; eauto.
Qed.

Lemma typing_regular : forall PG G e T, typing PG G e T ->
  ok G /\ okenvp PG /\ wft PG T.
Proof.
  induction 1; try solve [intuition auto using wft_arrow, wft_int, wft_unit].
  - destruct (sub_regular _ _ _ H0) as (?&?&?). intuition auto.
  - pick_fresh x. destruct (H3 x) as (Hok&?&?); auto.
    splits; auto using wft_arrow; eapply ok_concat_inv_l; eauto.
  - destruct IHtyping as (?&?&?). splits; auto.
    pick_fresh x. destruct (H1 x) as (?&?&?); auto.
Qed.

Lemma typing_weaken : forall PG G E F e T,
  typing PG (E & G) e T ->
  ok (E & F & G) ->
  typing PG (E & F & G) e T.
Proof.
  introv Typ. gen_eq H: (E & G). gen G.
  induction Typ; intros G' EQ Ok; subst.
  - apply typ_lit; auto.
  - apply typ_null; auto.
  - apply typ_var; auto. apply binds_weaken; auto.
  - apply typ_app with (A:=A); eauto.
  - apply typ_sub with (B:=B); eauto.
  - apply_fresh (typ_abs PG) as y; auto.
    rewrite <- concat_assoc. apply H3; auto.
    + rewrite concat_assoc. auto.
    + rewrite concat_assoc. apply ok_push; auto.
  - apply_fresh (typ_typeof PG) as y; eauto.
    + rewrite <- concat_assoc. apply H0; auto.
      * rewrite concat_assoc. auto.
      * rewrite concat_assoc. apply ok_push; auto.
    + rewrite <- concat_assoc. apply H2; auto.
      * rewrite concat_assoc. auto.
      * rewrite concat_assoc. apply ok_push; auto.
  - apply typ_prim; auto.
Qed.

Lemma typing_subst : forall PG F E e T z u U,
  typing PG (E & z ~ U & F) e T ->
  typing PG E u U ->
  typing PG (E & F) (subst_exp z u e) T.
Proof.
  introv Typt Typu. gen_eq G: (E & z ~ U & F). gen F.
  assert (Hlc: lc_exp u) by (eapply typing_lc; eauto).
  induction Typt; intros F' Equ; subst; simpl.
  - apply typ_lit; auto; eapply ok_remove; eauto.
  - apply typ_null; auto; eapply ok_remove; eauto.
  - case_if.
    + subst. lets: binds_middle_eq_inv H2 H. subst.
      rewrite <- (concat_empty_r (E & F')).
      apply typing_weaken; rewrite concat_empty_r; auto;
      eapply ok_remove; eauto.
    + apply typ_var; auto.
      all: try solve [eapply ok_remove; eauto].
      eapply binds_remove; eauto.
  - apply typ_app with (A:=A); eauto.
  - apply typ_sub with (B:=B); eauto.
  - apply_fresh (typ_abs PG) as y; auto.
    rewrite subst_open_var; auto.
    rewrite <- concat_assoc. apply H3; auto.
    rewrite concat_assoc. auto.
  - apply_fresh (typ_typeof PG) as y; eauto.
    + rewrite subst_open_var; auto.
      rewrite <- concat_assoc. apply H0; auto.
      rewrite concat_assoc. auto.
    + rewrite subst_open_var; auto.
      rewrite <- concat_assoc. apply H2; auto.
      rewrite concat_assoc. auto.
  - apply typ_prim; auto; eapply ok_remove; eauto.
Qed.

Lemma typing_subst_open : forall PG L E e A T v,
  (forall x, x \notin L -> typing PG (E & x ~: A) (open_exp_wrt_exp e (e_var_f x)) T) ->
  typing PG E v A ->
  typing PG E (open_exp_wrt_exp e v) T.
Proof.
  intros. pick_fresh x. rewrite (subst_intro x); auto.
  rewrite <- (concat_empty_r E).
  apply typing_subst with (U:=A); try rewrite concat_empty_r; auto.
Qed.

(** Semantic interpretation of types used to invert declarative subtyping. *)

Fixpoint sem (b : typ -> Prop) (T : typ) : Prop :=
  match T with
  | t_top => True
  | t_bot => False
  | t_and A B => sem b A /\ sem b B
  | t_union A B => sem b A \/ sem b B
  | _ => b T
  end.

Lemma sem_sub : forall PG (b : typ -> Prop),
  (forall A C B D, b (t_arrow A C) -> declarative_subtyping PG B A ->
     declarative_subtyping PG C D -> b (t_arrow B D)) ->
  (forall A B1 B2, b (t_arrow A B1) -> b (t_arrow A B2) -> b (t_arrow A (t_and B1 B2))) ->
  (forall A1 A2 B, b (t_arrow A1 B) -> b (t_arrow A2 B) -> b (t_arrow (t_union A1 A2) B)) ->
  (forall i A, okenvp PG -> List.In (i, A) PG -> b (t_prim i) -> sem b A) ->
  forall S T, declarative_subtyping PG S T -> sem b S -> sem b T.
Proof.
  introv H1 H2 H3 H4 Hs. induction Hs; simpl; intros; intuition eauto.
Qed.

Lemma sem_complete : forall PG (b : typ -> Prop) a T,
  okenvp PG -> wft PG a ->
  (forall X, b X -> declarative_subtyping PG a X) ->
  wft PG T -> sem b T -> declarative_subtyping PG a T.
Proof.
  introv Hok Ha Hb Hw. induction Hw; simpl; intros Hs; try solve [apply Hb; auto].
  - apply DS_top; auto.
  - false.
  - destruct Hs.
    + apply DS_trans with (B:=A); auto. apply DS_orl; auto.
    + apply DS_trans with (B:=B); auto. apply DS_orr; auto.
  - destruct Hs. apply DS_and; auto.
Qed.

Definition notarrow (T:typ) : Prop :=
  match T with t_arrow _ _ => False | _ => True end.

Definition batom PG a T := declarative_subtyping PG a T /\ notarrow T.

Definition barr PG A0 B0 T :=
  match T with
  | t_arrow A B => declarative_subtyping PG A A0 /\ declarative_subtyping PG B0 B
  | _ => False
  end.

Lemma sem_batom : forall PG a T, declarative_subtyping PG a T ->
  (a = t_int \/ a = t_unit \/ exists i, a = t_prim i) ->
  sem (batom PG a) T.
Proof.
  introv Hs Ha. destruct (sub_regular _ _ _ Hs) as (Hok&Hwa&_).
  apply sem_sub with (PG:=PG) (S:=a); auto.
  - unfold batom. simpl. intros. intuition.
  - unfold batom. simpl. intros. intuition.
  - unfold batom. simpl. intros. intuition.
  - introv Hok' Hin [Hb _]. destruct (okenvp_binds_form _ Hok' _ _ Hin) as [?|[j ?]];
      subst; simpl; auto.
    unfold batom. split; simpl; auto. apply DS_trans with (B:=t_prim i); auto.
    apply DS_prim; auto.
  - destruct Ha as [?|[?|[i ?]]]; subst; simpl; unfold batom; simpl; split; auto;
      apply DS_refl; auto.
Qed.

Lemma sem_barr : forall PG A0 B0 S T, declarative_subtyping PG S T ->
  sem (barr PG A0 B0) S -> sem (barr PG A0 B0) T.
Proof.
  intros. apply sem_sub with (PG:=PG) (S:=S); auto.
  - simpl. intros. intuition eauto using DS_trans.
  - simpl. intros. intuition eauto using DS_and.
  - simpl. intros. intuition eauto using DS_or.
  - simpl. intros. false.
Qed.

Lemma batom_complete : forall PG a T,
  okenvp PG -> wft PG a -> wft PG T -> sem (batom PG a) T ->
  declarative_subtyping PG a T.
Proof.
  intros. apply sem_complete with (b:=batom PG a); auto.
  unfold batom. intros X [? ?]. auto.
Qed.

Lemma barr_complete : forall PG A0 B0 T,
  okenvp PG -> wft PG A0 -> wft PG B0 -> wft PG T -> sem (barr PG A0 B0) T ->
  declarative_subtyping PG (t_arrow A0 B0) T.
Proof.
  intros. apply sem_complete with (b:=barr PG A0 B0); auto using wft_arrow.
  intros X HX. destruct X; simpl in HX; try solve [false]. destruct HX.
  apply DS_arrow; auto.
Qed.

(** Typing inversions for values. *)

Lemma typing_lit_inv : forall PG G i T, typing PG G (e_lit i) T ->
  declarative_subtyping PG t_int T.
Proof.
  introv Ht. gen_eq e: (e_lit i). induction Ht; intros EQ; subst; try discriminate.
  - apply DS_refl; auto. apply wft_int.
  - apply DS_trans with (B:=B); auto.
Qed.

Lemma typing_null_inv : forall PG G T, typing PG G e_null T ->
  declarative_subtyping PG t_unit T.
Proof.
  introv Ht. gen_eq e: e_null. induction Ht; intros EQ; subst; try discriminate.
  - apply DS_refl; auto. apply wft_unit.
  - apply DS_trans with (B:=B); auto.
Qed.

Lemma typing_new_inv : forall PG G i T, typing PG G (e_new i) T ->
  declarative_subtyping PG (t_prim i) T.
Proof.
  introv Ht. gen_eq e: (e_new i). induction Ht; intros EQ; subst; try discriminate.
  - apply DS_trans with (B:=B); auto.
  - inversion EQ; subst. apply DS_refl; auto.
Qed.

Lemma typing_abs_inv : forall PG G e T, typing PG G (e_abs e) T ->
  exists L A0 B0, okenvp PG /\ wft PG A0 /\ wft PG B0 /\
    (forall x, x \notin L ->
       typing PG (G & x ~: A0) (open_exp_wrt_exp e (e_var_f x)) B0) /\
    sem (barr PG A0 B0) T.
Proof.
  introv Ht. gen_eq e0: (e_abs e). induction Ht; intros EQ; subst; try discriminate.
  - destruct IHHt as (L&A0&B0&?&?&?&?&?); auto. exists L A0 B0. splits; auto.
    apply sem_barr with (S:=B); auto.
  - inversion EQ; subst. exists L A B. splits; auto.
    simpl. split; apply DS_refl; auto.
Qed.

Lemma canonical_arrow : forall PG G v A B, value v ->
  typing PG G v (t_arrow A B) -> exists e, v = e_abs e.
Proof.
  introv Hv Ht. inversion Hv; subst; eauto.
  - lets Hs: typing_lit_inv Ht. lets Hm: sem_batom Hs.
    destruct Hm as [_ Hf]; auto. simpl in Hf. false.
  - lets Hs: typing_null_inv Ht. lets Hm: sem_batom Hs.
    destruct Hm as [_ Hf]; auto. simpl in Hf. false.
  - lets Hs: typing_new_inv Ht. lets Hm: sem_batom Hs.
    destruct Hm as [_ Hf]; eauto. simpl in Hf. false.
Qed.

Lemma value_findtype : forall v, value v -> exists C, findtype v C.
Proof.
  introv Hv. inversion Hv; subst; eexists.
  - apply findtype_int.
  - apply findtype_arrow; auto.
  - apply findtype_null.
  - apply find_type_new.
Qed.

Lemma top_bot_sub_arrow : forall PG A0 B0, okenvp PG -> wft PG A0 -> wft PG B0 ->
  declarative_subtyping PG (t_arrow t_top t_bot) (t_arrow A0 B0).
Proof.
  intros. apply DS_arrow; [apply DS_top | apply DS_bot]; auto.
Qed.

Lemma value_union_findtype : forall PG G v A B C,
  value v -> typing PG G v (t_union A B) -> findtype v C ->
  declarative_subtyping PG C A \/ declarative_subtyping PG C B.
Proof.
  introv Hv Ht Hf.
  destruct (typing_regular _ _ _ _ Ht) as (Hok&Hpg&Hw). inversion Hw; subst.
  inversion Hf; subst.
  - lets Hs: typing_lit_inv Ht. lets Hm: sem_batom Hs.
    destruct (sub_regular _ _ _ Hs) as (_&Hwa&_).
    destruct Hm as [Hm|Hm]; auto; [left|right]; apply batom_complete; auto.
  - destruct (typing_abs_inv _ _ _ _ Ht) as (L&A0&B0&?&?&?&?&Hm). simpl in Hm.
    destruct Hm as [Hm|Hm]; [left|right];
      apply DS_trans with (B:=t_arrow A0 B0); auto using top_bot_sub_arrow;
      apply barr_complete; auto.
  - lets Hs: typing_null_inv Ht. lets Hm: sem_batom Hs.
    destruct (sub_regular _ _ _ Hs) as (_&Hwa&_).
    destruct Hm as [Hm|Hm]; auto; [left|right]; apply batom_complete; auto.
  - lets Hs: typing_new_inv Ht. lets Hm: sem_batom Hs.
    destruct (sub_regular _ _ _ Hs) as (_&Hwa&_).
    destruct Hm as [Hm|Hm]; eauto; [left|right]; apply batom_complete; auto.
Qed.

Lemma value_branch_typing : forall PG G v A B C,
  value v -> typing PG G v (t_union A B) -> PG ||- A *s B -> findtype v C ->
  declarative_subtyping PG C A -> typing PG G v A.
Proof.
  introv Hv Ht Hd Hf Hs.
  destruct (typing_regular _ _ _ _ Ht) as (Hok&Hpg&Hw). inversion Hw; subst.
  inversion Hf; subst.
  - apply typ_sub with (B:=t_int); auto. apply typ_lit; auto.
  - destruct (typing_abs_inv _ _ _ _ Ht) as (L&A0&B0&?&?&?&?&Hm). simpl in Hm.
    destruct Hm as [Hm|Hm].
    + apply typ_sub with (B:=t_arrow A0 B0).
      * apply typ_abs with (L:=L); auto.
      * apply barr_complete; auto.
    + false. apply (Hd (t_arrow t_top t_bot) (o_arrow _ _)).
      apply DS_and; auto.
      apply DS_trans with (B:=t_arrow A0 B0); auto using top_bot_sub_arrow.
      apply barr_complete; auto.
  - apply typ_sub with (B:=t_unit); auto. apply typ_null; auto.
  - apply typ_sub with (B:=t_prim P); auto. apply typ_prim; auto.
    destruct (sub_regular _ _ _ Hs) as (_&?&_). auto.
Qed.

Lemma disj_sym : forall PG A B, okenvp PG -> wft PG A -> wft PG B ->
  PG ||- A *s B -> PG ||- B *s A.
Proof.
  unfold DisjSpec. introv Hok HA HB Hd Ho Hs. apply (Hd C Ho).
  apply DS_trans with (B:=t_and B A); auto.
  apply DS_and; [apply DS_andr | apply DS_andl]; auto.
Qed.

Lemma typing_union_sym : forall PG G e A B, typing PG G e (t_union A B) ->
  typing PG G e (t_union B A).
Proof.
  intros. destruct (typing_regular _ _ _ _ H) as (_&?&Hw). inversion Hw; subst.
  apply typ_sub with (B:=t_union A B); auto.
  apply DS_or; [apply DS_orr | apply DS_orl]; auto.
Qed.

Theorem preservation : forall PG E e e' T,
  typing PG E e T ->
  PG ||- e --> e' ->
  typing PG E e' T.
Proof.
  introv Ht. gen e'. induction Ht; introv Hst; try solve [inversion Hst].
  - inversion Hst; subst.
    + apply typ_app with (A:=A); auto.
    + apply typ_app with (A:=A); auto.
    + destruct (typing_abs_inv _ _ _ _ Ht1) as (L&A0&B0&?&?&?&Hb&Hm).
      simpl in Hm. destruct Hm.
      apply typ_sub with (B:=B0); auto.
      apply typing_subst_open with (L:=L) (A:=A0); auto.
      apply typ_sub with (B:=A); auto.
  - apply typ_sub with (B:=B); auto.
  - destruct (typing_regular _ _ _ _ Ht) as (_&Hpg&Hw). inversion Hw; subst.
    inversion Hst; subst.
    + apply typ_typeof with (L:=L) (A:=A) (B:=B); auto.
    + apply typing_subst_open with (L:=L) (A:=A); auto.
      eapply value_branch_typing; eauto.
    + apply typing_subst_open with (L:=L) (A:=B); auto.
      eapply value_branch_typing with (B:=A); eauto.
      * apply typing_union_sym; auto.
      * apply disj_sym; auto.
Qed.


Theorem progress : forall PG e T,
    typing PG empty e T -> (value e) \/ (exists e', PG ||- e --> e').
Proof.
  introv Ht. gen_eq G: (empty : env). induction Ht; intros EQ; subst;
  repeat match goal with H: _ = _ -> _ |- _ => specialize (H eq_refl) end.
  - left. apply val_int.
  - left. apply val_null.
  - false. apply (binds_empty_inv H2).
  - right. destruct IHHt1 as [Hv1|[e1' He1]]; auto.
    + destruct IHHt2 as [Hv2|[e2' He2]]; auto.
      * destruct (canonical_arrow _ _ _ _ _ Hv1 Ht1) as [e ?]; subst.
        exists (open_exp_wrt_exp e e2). apply step_beta; auto. inversion Hv1; auto.
      * exists (e_app e1 e2'). apply step_appr; auto.
    + exists (e_app e1' e2). apply step_appl; auto. eapply typing_lc; eauto.
  - exact IHHt.
  - left. apply val_abs. apply (typing_lc PG empty _ (t_arrow A B)).
    apply typ_abs with (L:=L); auto.
  - right. assert (Hlc: lc_exp (e_typeof e A e1 B e2)).
    { eapply typing_lc. apply typ_typeof with (L:=L); eauto. }
    destruct IHHt as [Hv|[e' He]]; auto.
    + destruct (value_findtype _ Hv) as [C0 Hf].
      destruct (value_union_findtype _ _ _ _ _ _ Hv Ht Hf) as [Hs|Hs].
      * exists (open_exp_wrt_exp e1 e). eapply step_typeofl; eauto.
      * exists (open_exp_wrt_exp e2 e). eapply step_typeofr; eauto.
    + exists (e_typeof e' A e1 B e2). apply step_typeof; auto.
  - left. apply val_new.
Qed.

End Typing_part.
