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
Require Import Lia.

(* ---------- locally nameless infrastructure ---------- *)

Fixpoint fv_exp (e:exp) : vars :=
  match e with
  | e_var_b _ => \{}
  | e_var_f x => \{x}
  | e_lit _ => \{}
  | e_abs e1 => fv_exp e1
  | e_app e1 e2 => fv_exp e1 \u fv_exp e2
  | e_typeof e0 _ e1 _ e2 => fv_exp e0 \u fv_exp e1 \u fv_exp e2
  | e_null => \{}
  | e_new _ => \{}
  end.

Fixpoint subst_exp (z:var) (u:exp) (e:exp) : exp :=
  match e with
  | e_var_b n => e_var_b n
  | e_var_f x => If x = z then u else e_var_f x
  | e_lit i => e_lit i
  | e_abs e1 => e_abs (subst_exp z u e1)
  | e_app e1 e2 => e_app (subst_exp z u e1) (subst_exp z u e2)
  | e_typeof e0 A e1 B e2 =>
      e_typeof (subst_exp z u e0) A (subst_exp z u e1) B (subst_exp z u e2)
  | e_null => e_null
  | e_new P => e_new P
  end.

Lemma open_rec_rec : forall e i j u w,
  i <> j ->
  open_exp_wrt_exp_rec i u (open_exp_wrt_exp_rec j w e) = open_exp_wrt_exp_rec j w e ->
  open_exp_wrt_exp_rec i u e = e.
Proof.
  induction e; intros i j u w Hne H; simpl in *.
  - case_if as C1.
    + subst. case_if in H as C2; simpl in H; case_if in H; auto.
    + reflexivity.
  - auto.
  - auto.
  - inversion H. f_equal. eapply IHe; [|eauto]. lia.
  - inversion H. f_equal; eauto.
  - inversion H. f_equal; eauto; eapply IHe2 || eapply IHe3 || eapply IHe1; try lia; eauto.
  - auto.
  - auto.
Qed.

Lemma open_rec_lc : forall e, lc_exp e ->
  forall k u, open_exp_wrt_exp_rec k u e = e.
Proof.
  intros e H. induction H; intros k u; simpl; auto.
  - f_equal.
    destruct (var_fresh L) as [x Hx].
    eapply open_rec_rec with (j := 0) (w := e_var_f x); [lia|].
    unfold open_exp_wrt_exp in H0. apply H0; auto.
  - f_equal; auto.
  - destruct (var_fresh L) as [x Hx].
    f_equal; auto.
    + eapply open_rec_rec with (j := 0) (w := e_var_f x); [lia|].
      apply H1; auto.
    + eapply open_rec_rec with (j := 0) (w := e_var_f x); [lia|].
      apply H3; auto.
Qed.

Lemma subst_open_rec : forall z u, lc_exp u -> forall e k w,
  subst_exp z u (open_exp_wrt_exp_rec k w e) =
  open_exp_wrt_exp_rec k (subst_exp z u w) (subst_exp z u e).
Proof.
  intros z u Hu. induction e; intros k w; simpl; auto.
  - case_if; simpl; auto.
  - case_if; simpl; auto.
    symmetry. apply open_rec_lc; auto.
  - rewrite IHe; auto.
  - rewrite IHe1, IHe2; auto.
  - rewrite IHe1, IHe2, IHe3; auto.
Qed.

Lemma subst_open_var : forall z u x e, x <> z -> lc_exp u ->
  subst_exp z u (open_exp_wrt_exp e (e_var_f x)) =
  open_exp_wrt_exp (subst_exp z u e) (e_var_f x).
Proof.
  intros. unfold open_exp_wrt_exp. rewrite subst_open_rec; auto.
  simpl. case_if; auto.
Qed.

Lemma subst_intro : forall x u e k,
  x \notin fv_exp e ->
  open_exp_wrt_exp_rec k u e = subst_exp x u (open_exp_wrt_exp_rec k (e_var_f x) e).
Proof.
  intros x u. induction e; intros k Hx; simpl in *; auto.
  - case_if; simpl; auto. case_if; auto.
  - case_if; auto. exfalso. apply Hx. rewrite in_singleton. auto.
  - rewrite <- IHe; auto.
  - rewrite notin_union in Hx. destruct Hx. rewrite <- IHe1, <- IHe2; auto.
  - rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
    rewrite notin_union in Hx2. destruct Hx2.
    rewrite <- IHe1, <- IHe2, <- IHe3; auto.
Qed.

(* ---------- facts about environments, types, subtyping ---------- *)

Lemma wft_weaken_cons : forall PG A p, wft PG A -> wft (p :: PG) A.
Proof.
  intros PG A p H. induction H; try (constructor; auto).
  econstructor. simpl. right. eauto.
Qed.

Lemma okenvp_binds : forall PG, okenvp PG -> forall i A,
  Metatheory.EnvImpl.binds i A PG ->
  wft PG A /\ (A = t_top \/ exists j, A = t_prim j).
Proof.
  intros PG H. induction H; intros i0 A Hb.
  - inversion Hb.
  - unfold Metatheory.EnvImpl.binds in Hb. simpl in Hb.
    destruct Hb as [Hb | Hb].
    + inversion Hb; subst. split; [constructor | auto].
    + destruct (IHokenvp i0 A Hb) as [W1 W2].
      split; [apply wft_weaken_cons; auto | auto].
  - unfold Metatheory.EnvImpl.binds in Hb. simpl in Hb.
    destruct Hb as [Hb | Hb].
    + inversion Hb; subst. split.
      * apply wft_weaken_cons; auto.
      * right. eauto.
    + destruct (IHokenvp i0 A Hb) as [W1 W2].
      split; [apply wft_weaken_cons; auto | auto].
Qed.

Lemma sub_wf : forall PG S T, declarative_subtyping PG S T ->
  okenvp PG /\ wft PG S /\ wft PG T.
Proof.
  intros PG S T H. induction H;
    repeat match goal with
    | [ X : _ /\ _ |- _ ] => destruct X
    end;
    repeat split; auto; try (constructor; auto).
  all: try (econstructor; eassumption).
  all: try (destruct (okenvp_binds _ H _ _ H0); assumption).
Qed.

(* ---------- semantic models used for inversion of subtyping ---------- *)

Inductive pt : Set := pt_int | pt_unit | pt_prim (j : MetatheoryAtom.Atom.atom).

Definition ty_of (p : pt) : typ :=
  match p with
  | pt_int => t_int
  | pt_unit => t_unit
  | pt_prim j => t_prim j
  end.

Fixpoint semb (PG:envp) (p:pt) (T:typ) : Prop :=
  match T with
  | t_top => True
  | t_bot => False
  | t_int => p = pt_int
  | t_unit => p = pt_unit
  | t_prim k => match p with
                | pt_prim j => declarative_subtyping PG (t_prim j) (t_prim k)
                | _ => False
                end
  | t_arrow _ _ => False
  | t_and A B => semb PG p A /\ semb PG p B
  | t_union A B => semb PG p A \/ semb PG p B
  end.

Lemma semb_sound : forall PG S T, declarative_subtyping PG S T ->
  forall p, semb PG p S -> semb PG p T.
Proof.
  intros PG S T H. induction H; intros p Hs.
  - auto.
  - auto.
  - simpl. auto.
  - simpl in Hs. contradiction.
  - simpl in Hs. contradiction.
  - simpl. split; auto.
  - simpl in Hs. tauto.
  - simpl in Hs. tauto.
  - simpl in Hs. destruct Hs; auto.
  - simpl. auto.
  - simpl. auto.
  - simpl in Hs. tauto.
  - simpl in Hs. tauto.
  - simpl in *. tauto.
  - destruct (okenvp_binds _ H _ _ H0) as [W1 [W2 | [m W2]]]; subst.
    + simpl. auto.
    + simpl in *. destruct p; try contradiction.
      eapply DS_trans; [exact Hs|].
      apply DS_prim; auto.
Qed.

Lemma semb_complete : forall PG p T, okenvp PG -> wft PG (ty_of p) -> wft PG T ->
  semb PG p T -> declarative_subtyping PG (ty_of p) T.
Proof.
  intros PG p T Hok Hp. induction T; intros Hw Hs; simpl in Hs;
    inversion Hw; subst; try contradiction.
  - subst. simpl. apply DS_refl; auto.
  - apply DS_top; auto.
  - destruct Hs as [Hs | Hs].
    + eapply DS_trans; [apply IHT1; eauto | apply DS_orl; auto].
      all: eapply sub_wf; eauto.
    + eapply DS_trans; [apply IHT2; eauto | apply DS_orr; auto].
      all: eapply sub_wf; eauto.
  - destruct Hs. apply DS_and; auto.
  - subst. simpl. apply DS_refl; auto.
  - destruct p; try contradiction. simpl. auto.
Qed.

Fixpoint semr (PG:envp) (A' B' T:typ) : Prop :=
  match T with
  | t_top => True
  | t_arrow A B => declarative_subtyping PG A A' /\ declarative_subtyping PG B' B
  | t_and T1 T2 => semr PG A' B' T1 /\ semr PG A' B' T2
  | t_union T1 T2 => semr PG A' B' T1 \/ semr PG A' B' T2
  | _ => False
  end.

Lemma semr_sound : forall PG S T, declarative_subtyping PG S T ->
  forall A' B', semr PG A' B' S -> semr PG A' B' T.
Proof.
  intros PG S T H. induction H; intros A' B' Hs.
  - auto.
  - auto.
  - simpl. auto.
  - simpl in Hs. contradiction.
  - simpl in *. destruct Hs as [Hs1 Hs2]. split.
    + eapply DS_trans; [exact H | exact Hs1].
    + eapply DS_trans; [exact Hs2 | exact H0].
  - simpl. split; auto.
  - simpl in Hs. tauto.
  - simpl in Hs. tauto.
  - simpl in Hs. destruct Hs; auto.
  - simpl. auto.
  - simpl. auto.
  - simpl in *. destruct Hs as [[Hs1 Hs2] [Hs3 Hs4]]. split; auto.
    apply DS_and; auto.
  - simpl in *. destruct Hs as [[Hs1 Hs2] [Hs3 Hs4]]. split; auto.
    apply DS_or; auto.
  - simpl in *. tauto.
  - simpl in Hs. contradiction.
Qed.

Lemma semr_complete : forall PG A' B' T, okenvp PG -> wft PG A' -> wft PG B' ->
  wft PG T -> semr PG A' B' T -> declarative_subtyping PG (t_arrow A' B') T.
Proof.
  intros PG A' B' T Hok Hw1 Hw2. induction T; intros Hw Hs; simpl in Hs;
    inversion Hw; subst; try contradiction.
  - apply DS_top; auto. constructor; auto.
  - destruct Hs. apply DS_arrow; auto.
  - destruct Hs as [Hs | Hs].
    + eapply DS_trans; [apply IHT1; eauto | apply DS_orl; auto].
      all: eapply sub_wf; eauto.
    + eapply DS_trans; [apply IHT2; eauto | apply DS_orr; auto].
      all: eapply sub_wf; eauto.
  - destruct Hs. apply DS_and; auto.
Qed.

Lemma arrow_arrow : forall PG A' B' A B,
  declarative_subtyping PG (t_arrow A' B') (t_arrow A B) ->
  declarative_subtyping PG A A' /\ declarative_subtyping PG B' B.
Proof.
  intros PG A' B' A B H.
  pose proof (sub_wf _ _ _ H) as [Hok [Hw _]]. inversion Hw; subst.
  apply (semr_sound _ _ _ H A' B').
  simpl. split; apply DS_refl; auto.
Qed.

Lemma arrow_union : forall PG A' B' A B,
  declarative_subtyping PG (t_arrow A' B') (t_union A B) ->
  declarative_subtyping PG (t_arrow A' B') A \/ declarative_subtyping PG (t_arrow A' B') B.
Proof.
  intros PG A' B' A B H.
  pose proof (sub_wf _ _ _ H) as [Hok [Hw Hw2]]. inversion Hw; inversion Hw2; subst.
  assert (Hs := semr_sound _ _ _ H A' B').
  simpl in Hs. destruct Hs as [Hs | Hs].
  - split; apply DS_refl; auto.
  - left. apply semr_complete; auto.
  - right. apply semr_complete; auto.
Qed.

Lemma atom_union : forall PG p A B,
  declarative_subtyping PG (ty_of p) (t_union A B) ->
  declarative_subtyping PG (ty_of p) A \/ declarative_subtyping PG (ty_of p) B.
Proof.
  intros PG p A B H.
  pose proof (sub_wf _ _ _ H) as [Hok [Hw Hw2]]. inversion Hw2; subst.
  assert (Hs : semb PG p (t_union A B)).
  { eapply semb_sound; [exact H|]. destruct p; simpl; auto. apply DS_refl; auto. }
  simpl in Hs. destruct Hs as [Hs | Hs].
  - left. apply semb_complete; auto.
  - right. apply semb_complete; auto.
Qed.

Lemma atom_not_arrow : forall PG p A B,
  ~ declarative_subtyping PG (ty_of p) (t_arrow A B).
Proof.
  intros PG p A B H.
  pose proof (sub_wf _ _ _ H) as [Hok [Hw Hw2]].
  assert (Hs : semb PG p (t_arrow A B)).
  { eapply semb_sound; [exact H|]. destruct p; simpl; auto. apply DS_refl; auto. }
  simpl in Hs. contradiction.
Qed.

Lemma bot_arrow : forall PG A0 B0, okenvp PG -> wft PG A0 -> wft PG B0 ->
  declarative_subtyping PG (t_arrow t_top t_bot) (t_arrow A0 B0).
Proof.
  intros. apply DS_arrow; [apply DS_top | apply DS_bot]; auto.
Qed.

Lemma disj_swap : forall PG A B, PG ||- A *s B -> PG ||- B *s A.
Proof.
  intros PG A B H C Hc Hs. apply (H C Hc).
  pose proof (sub_wf _ _ _ Hs) as [Hok [Hw Hw2]]. inversion Hw2; subst.
  apply DS_and.
  - eapply DS_trans; [exact Hs | apply DS_andr; auto].
  - eapply DS_trans; [exact Hs | apply DS_andl; auto].
Qed.

(* ---------- typing infrastructure ---------- *)

Lemma typing_wf : forall PG G e T, typing PG G e T -> okenvp PG /\ wft PG T.
Proof.
  intros PG G e T H.
  induction H as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; auto.
  - split; auto. constructor.
  - split; auto. constructor.
  - destruct (sub_wf _ _ _ Hsub) as [? [? ?]]. auto.
  - split; auto. constructor; auto.
  - destruct (var_fresh L) as [x Hx]. apply IH1 with x; auto.
Qed.

Lemma typing_ok : forall PG G e T, typing PG G e T -> ok G.
Proof.
  intros PG G e T H.
  induction H as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; auto.
  destruct (var_fresh L) as [x Hx].
  pose proof (IH x Hx) as Hk. apply ok_concat_inv in Hk. tauto.
Qed.

Lemma typing_lc : forall PG G e T, typing PG G e T -> lc_exp e.
Proof.
  intros PG G e T H.
  induction H as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf].
  - apply lc_e_lit.
  - apply lec_e_null.
  - apply lc_e_var_f.
  - apply lc_e_app; auto.
  - auto.
  - apply lc_e_abs with L. auto.
  - apply lc_e_typeof with L; auto.
  - apply lc_e_new.
Qed.

Lemma typing_weaken_gen : forall PG H e T, typing PG H e T ->
  forall E F G, H = E & G -> ok (E & F & G) -> typing PG (E & F & G) e T.
Proof.
  intros PG H e T Ht.
  induction Ht as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; intros E0 F G0 Heq Hok0; subst.
  - apply typ_lit; auto.
  - apply typ_null; auto.
  - apply typ_var; auto. eapply binds_weaken; eauto.
  - apply typ_app with (A := A); auto.
  - apply typ_sub with (B := B); auto.
  - apply typ_abs with (L := L \u dom (E0 & F & G0)); auto.
    intros x Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
    rewrite <- concat_assoc. apply IH; auto.
    + rewrite concat_assoc. reflexivity.
    + rewrite concat_assoc. apply ok_push; auto.
  - apply typ_typeof with (L := L \u dom (E0 & F & G0)) (A := A) (B := B); auto.
    + intros x Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
      rewrite <- concat_assoc. apply IH1; auto.
      * rewrite concat_assoc. reflexivity.
      * rewrite concat_assoc. apply ok_push; auto.
    + intros x Hx. rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
      rewrite <- concat_assoc. apply IH2; auto.
      * rewrite concat_assoc. reflexivity.
      * rewrite concat_assoc. apply ok_push; auto.
  - apply typ_prim; auto.
Qed.

Lemma typing_weaken : forall PG E F e T,
  typing PG E e T -> ok (E & F) -> typing PG (E & F) e T.
Proof.
  intros PG E F e T H Hok.
  assert (H1 : E = E & empty) by (rewrite concat_empty_r; reflexivity).
  pose proof (typing_weaken_gen PG E e T H E F empty H1) as H2.
  rewrite concat_empty_r in H2. apply H2. auto.
Qed.

Lemma typing_subst_gen : forall PG H e T, typing PG H e T ->
  forall E F x U u, H = E & x ~: U & F -> typing PG E u U ->
  typing PG (E & F) (subst_exp x u e) T.
Proof.
  intros PG H e T Ht.
  induction Ht as [G i Hok Hpg | G Hok Hpg | G y A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; intros E F x U u Heq Hu; subst; simpl.
  - apply typ_lit; try (eapply ok_remove; eauto); auto.
  - apply typ_null; try (eapply ok_remove; eauto); auto.
  - case_if as C.
    + subst. assert (A = U) by (eapply binds_middle_eq_inv; eauto). subst.
      apply typing_weaken; auto; try (eapply ok_remove; eauto).
    + assert (Hok2 : ok (E & F)) by (eapply ok_remove; eauto).
      assert (Hb2 : binds y A (E & F)).
      { eapply binds_remove; [exact Hb|]. rewrite dom_single. apply notin_singleton. auto. }
      apply typ_var; auto.
  - eapply typ_app with (A := A); [auto|auto|auto| eapply IH1; eauto | eapply IH2; eauto].
  - eapply typ_sub with (B := B); [eapply IH; eauto | auto].
  - apply typ_abs with (L := L \u \{x}); auto.
    intros y Hy. rewrite notin_union in Hy. destruct Hy as [Hy1 Hy2].
    rewrite notin_singleton in Hy2.
    rewrite <- subst_open_var by first [exact Hy2 | exact (typing_lc _ _ _ _ Hu)].
    rewrite <- concat_assoc. apply IH with (U := U) (u := u); auto.
    rewrite concat_assoc. reflexivity.
  - apply typ_typeof with (L := L \u \{x}) (A := A) (B := B); eauto.
    + intros y Hy. rewrite notin_union in Hy. destruct Hy as [Hy1 Hy2].
      rewrite notin_singleton in Hy2.
      rewrite <- subst_open_var by first [exact Hy2 | exact (typing_lc _ _ _ _ Hu)].
      rewrite <- concat_assoc. apply IH1 with (U := U) (u := u); auto.
      rewrite concat_assoc. reflexivity.
    + intros y Hy. rewrite notin_union in Hy. destruct Hy as [Hy1 Hy2].
      rewrite notin_singleton in Hy2.
      rewrite <- subst_open_var by first [exact Hy2 | exact (typing_lc _ _ _ _ Hu)].
      rewrite <- concat_assoc. apply IH2 with (U := U) (u := u); auto.
      rewrite concat_assoc. reflexivity.
  - apply typ_prim; try (eapply ok_remove; eauto); auto.
Qed.

Lemma typing_open_intro : forall PG G x A e C v,
  typing PG (G & x ~: A) (open_exp_wrt_exp e (e_var_f x)) C ->
  x \notin fv_exp e -> typing PG G v A ->
  typing PG G (open_exp_wrt_exp e v) C.
Proof.
  intros. unfold open_exp_wrt_exp. rewrite subst_intro with (x := x); auto.
  assert (Hs := typing_subst_gen PG _ _ _ H G empty x A v).
  rewrite ! concat_empty_r in Hs. apply Hs; auto.
Qed.

(* ---------- inversion lemmas for typing ---------- *)

Lemma abs_inv : forall PG G e T, typing PG G e T -> forall e0, e = e_abs e0 ->
  exists L A0 B0, wft PG A0 /\ wft PG B0 /\
    (forall x, x \notin L -> typing PG (G & x ~: A0) (open_exp_wrt_exp e0 (e_var_f x)) B0) /\
    declarative_subtyping PG (t_arrow A0 B0) T.
Proof.
  intros PG G e T H.
  induction H as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; intros e0 Heq; try discriminate.
  - destruct (IH e0 Heq) as (L & A0 & B0 & W1 & W2 & W3 & W4).
    exists L, A0, B0. repeat split; auto. eapply DS_trans; eauto.
  - inversion Heq; subst. exists L, A, B. repeat split; auto.
    apply DS_refl; auto. constructor; auto.
Qed.

Lemma lit_inv : forall PG G e T, typing PG G e T -> forall i, e = e_lit i ->
  declarative_subtyping PG t_int T.
Proof.
  intros PG G e T H.
  induction H as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; intros e0 Heq; try discriminate.
  - apply DS_refl; auto. constructor.
  - eapply DS_trans; eauto.
Qed.

Lemma null_inv : forall PG G e T, typing PG G e T -> e = e_null ->
  declarative_subtyping PG t_unit T.
Proof.
  intros PG G e T H.
  induction H as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; intros Heq; try discriminate.
  - apply DS_refl; auto. constructor.
  - eapply DS_trans; eauto.
Qed.

Lemma new_inv : forall PG G e T, typing PG G e T -> forall P, e = e_new P ->
  declarative_subtyping PG (t_prim P) T.
Proof.
  intros PG G e T H.
  induction H as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; intros P Heq; try discriminate.
  - eapply DS_trans; eauto.
  - inversion Heq; subst. apply DS_refl; auto.
Qed.

Lemma typing_branch : forall PG G v A B C,
  typing PG G v (t_union A B) -> value v -> findtype v C ->
  declarative_subtyping PG C A -> PG ||- A *s B -> typing PG G v A.
Proof.
  intros PG G v A B C Ht Hv Hf Hs Hd.
  pose proof (typing_ok _ _ _ _ Ht) as Hok.
  pose proof (typing_wf _ _ _ _ Ht) as [Hpg Hw].
  pose proof (sub_wf _ _ _ Hs) as [_ [HwC HwA]].
  inversion Hf; subst.
  - eapply typ_sub; [apply typ_lit; eauto | exact Hs].
  - destruct (abs_inv _ _ _ _ Ht _ eq_refl) as (L & A0 & B0 & W1 & W2 & W3 & W4).
    destruct (arrow_union _ _ _ _ _ W4) as [W5 | W5].
    + eapply typ_sub; [apply typ_abs with (L := L) (A := A0) (B := B0); [exact Hpg | exact W1 | exact W2 | exact W3] | exact W5].
    + exfalso. apply (Hd (t_arrow t_top t_bot) (o_arrow t_top t_bot)).
      apply DS_and; [exact Hs |].
      eapply DS_trans; [exact (bot_arrow PG A0 B0 Hpg W1 W2) | exact W5].
  - eapply typ_sub; [apply typ_null; eauto | exact Hs].
  - eapply typ_sub; [apply typ_prim; eauto | exact Hs].
Qed.

Lemma typing_union_swap : forall PG G e A B,
  typing PG G e (t_union A B) -> typing PG G e (t_union B A).
Proof.
  intros PG G e A B H.
  pose proof (typing_wf _ _ _ _ H) as [Hpg Hw]. inversion Hw; subst.
  eapply typ_sub; [exact H|].
  apply DS_or; [apply DS_orr | apply DS_orl]; auto.
Qed.

Lemma pres_open : forall PG G L e1 A C v,
  (forall x, x \notin L -> typing PG (G & x ~: A) (open_exp_wrt_exp e1 (e_var_f x)) C) ->
  typing PG G v A -> typing PG G (open_exp_wrt_exp e1 v) C.
Proof.
  intros PG G L e1 A C v H Hv.
  destruct (var_fresh (L \u fv_exp e1)) as [x Hx].
  rewrite notin_union in Hx. destruct Hx as [Hx1 Hx2].
  eapply typing_open_intro; eauto.
Qed.

Theorem preservation : forall PG E e e' T,
  typing PG E e T ->
  PG ||- e --> e' ->
  typing PG E e' T.
Proof.
  intros PG E e e' T Ht. revert e'.
  induction Ht as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf]; intros e' Hs.
  - inversion Hs.
  - inversion Hs.
  - inversion Hs.
  - inversion Hs; subst.
    + apply typ_app with (A := A); auto.
    + apply typ_app with (A := A); auto.
    + destruct (abs_inv _ _ _ _ Ht1 _ eq_refl) as (L & A0 & B0 & W1 & W2 & W3 & W4).
      destruct (arrow_arrow _ _ _ _ _ W4) as [W5 W6].
      eapply typ_sub; [|exact W6].
      eapply pres_open; [exact W3|].
      eapply typ_sub; [exact Ht2 | exact W5].
  - eapply typ_sub; [apply IH; exact Hs | exact Hsub].
  - inversion Hs.
  - inversion Hs; subst.
    + apply typ_typeof with (L := L) (A := A) (B := B); auto.
    + eapply pres_open; [exact H1|].
      eapply typing_branch; eauto.
    + eapply pres_open; [exact H2|].
      eapply typing_branch; eauto using disj_swap, typing_union_swap.
  - inversion Hs.
Qed.

Lemma value_union_inv : forall PG G v A B,
  typing PG G v (t_union A B) -> value v ->
  exists C, findtype v C /\
    (declarative_subtyping PG C A \/ declarative_subtyping PG C B).
Proof.
  intros PG G v A B Ht Hv.
  pose proof (typing_wf _ _ _ _ Ht) as [Hpg Hw].
  inversion Hv; subst.
  - exists t_int. split; [constructor|].
    exact (atom_union PG pt_int A B (lit_inv _ _ _ _ Ht _ eq_refl)).
  - destruct (abs_inv _ _ _ _ Ht _ eq_refl) as (L & A0 & B0 & W1 & W2 & W3 & W4).
    exists (t_arrow t_top t_bot). split; [constructor; auto|].
    destruct (arrow_union _ _ _ _ _ W4) as [W5 | W5].
    + left. eapply DS_trans; [exact (bot_arrow PG A0 B0 Hpg W1 W2) | exact W5].
    + right. eapply DS_trans; [exact (bot_arrow PG A0 B0 Hpg W1 W2) | exact W5].
  - exists t_unit. split; [constructor|].
    exact (atom_union PG pt_unit A B (null_inv _ _ _ _ Ht eq_refl)).
  - exists (t_prim P). split; [constructor|].
    exact (atom_union PG (pt_prim P) A B (new_inv _ _ _ _ Ht _ eq_refl)).
Qed.

Lemma canon_arrow : forall PG G v A B,
  typing PG G v (t_arrow A B) -> value v -> exists e0, v = e_abs e0.
Proof.
  intros PG G v A B Ht Hv. inversion Hv; subst.
  - exfalso. exact (atom_not_arrow PG pt_int A B (lit_inv _ _ _ _ Ht _ eq_refl)).
  - eauto.
  - exfalso. exact (atom_not_arrow PG pt_unit A B (null_inv _ _ _ _ Ht eq_refl)).
  - exfalso. exact (atom_not_arrow PG (pt_prim P) A B (new_inv _ _ _ _ Ht _ eq_refl)).
Qed.

Theorem progress : forall PG e T,
    typing PG empty e T -> (value e) \/ (exists e', PG ||- e --> e').
Proof.
  intros PG e T Ht. remember (@empty typ) as G eqn:HG.
  induction Ht as [G i Hok Hpg | G Hok Hpg | G x A Hok Hpg Hwf Hb
    | G e1 e2 B A Hpg HwA HwB Ht1 IH1 Ht2 IH2 | G e A B Ht IH Hsub
    | L G e A B Hpg HwA HwB Hb IH | L G e A e1 B e2 C Ht IH H1 IH1 H2 IH2 Hd
    | i G Hok Hpg Hwf].
  - left. constructor.
  - left. constructor.
  - exfalso. subst. eapply binds_empty_inv; eauto.
  - right. destruct (IH1 HG) as [V1 | [e1' S1]].
    + destruct (IH2 HG) as [V2 | [e2' S2]].
      * destruct (canon_arrow _ _ _ _ _ Ht1 V1) as [e0 ->].
        exists (open_exp_wrt_exp e0 e2). apply step_beta; auto.
        eapply typing_lc; eauto.
      * exists (e_app e1 e2'). apply step_appr; auto.
    + exists (e_app e1' e2). apply step_appl; auto.
      eapply typing_lc; eauto.
  - auto.
  - left. constructor. apply lc_e_abs with L. intros x Hx.
    eapply typing_lc; eauto.
  - right.
    assert (Hlc : lc_exp (e_typeof e A e1 B e2)).
    { apply lc_e_typeof with L.
      - eapply typing_lc; eauto.
      - intros x Hx. eapply typing_lc; eauto.
      - intros x Hx. eapply typing_lc; eauto. }
    destruct (IH HG) as [V | [e' S]].
    + destruct (value_union_inv _ _ _ _ _ Ht V) as (C0 & Hf & [Hs | Hs]).
      * exists (open_exp_wrt_exp e1 e). eapply step_typeofl; eauto.
      * exists (open_exp_wrt_exp e2 e). eapply step_typeofr; eauto.
    + exists (e_typeof e' A e1 B e2). apply step_typeof; auto.
  - left. constructor.
Qed.

End Typing_part.
