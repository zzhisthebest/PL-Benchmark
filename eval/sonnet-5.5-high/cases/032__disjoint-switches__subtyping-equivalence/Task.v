Require Import Metalib.Metatheory.

Require Import Lia.

Inductive typ : Set :=
 | t_int : typ
 | t_top : typ
 | t_bot : typ
 | t_arrow : typ -> typ -> typ
 | t_union : typ -> typ -> typ
 | t_and : typ -> typ -> typ
 | t_unit : typ
 | t_prim (n:var).

Definition envp : Set := list ( atom * typ ).

Inductive wft (PG:envp) : typ -> Prop :=
  | wft_top :
      wft PG t_top
  | wft_bot :
      wft PG t_bot
  | wft_int :
      wft PG t_int
  | wft_arrow : forall A B,
      wft PG A ->
      wft PG B ->
      wft PG (t_arrow A B)
  | wft_or : forall A B,
      wft PG A ->
      wft PG B ->
      wft PG (t_union A B)
  | wft_and : forall A B,
      wft PG A ->
      wft PG B ->
      wft PG (t_and A B)
  | wft_unit :
      wft PG t_unit
  | wft_prim : forall i A,
      binds i A PG ->
      wft PG (t_prim i).

Inductive okenvp : envp -> Prop :=
  | okenvp_empty :
      okenvp nil
  | okenvp_cons : forall (PG:envp) (i:var),
      okenvp PG ->
      i `notin` (dom PG) ->
      okenvp ((i, t_top) :: PG)
  | okenvp_sub : forall (PG:envp) (i j:var),
      okenvp PG ->
      wft PG (t_prim j) ->
      i `notin` (dom PG) ->
      okenvp ((i, (t_prim j)) :: PG).

Inductive declarative_subtyping (PG: envp) : typ -> typ -> Prop :=
 | DS_refl : forall (A:typ),
     okenvp PG ->
     wft PG A ->
     declarative_subtyping PG A A
 | DS_trans : forall (A C B:typ),
     declarative_subtyping PG A B ->
     declarative_subtyping PG B C ->
     declarative_subtyping PG A C
 | DS_top : forall (A:typ),
     okenvp PG ->
     wft PG A ->
     declarative_subtyping PG A t_top
 | DS_bot : forall (A:typ),
     okenvp PG ->
     wft PG A ->
     declarative_subtyping PG t_bot A
 | DS_arrow : forall (A C B D:typ),
     declarative_subtyping PG B A ->
     declarative_subtyping PG C D ->
     declarative_subtyping PG (t_arrow A C) (t_arrow B D)
 | DS_and : forall (A B C:typ),
     declarative_subtyping PG A B ->
     declarative_subtyping PG A C ->
     declarative_subtyping PG A (t_and B C)
 | DS_andl : forall (A B:typ),
     okenvp PG ->
     wft PG A -> wft PG B ->
     declarative_subtyping PG (t_and A B) A
 | DS_andr : forall (A B:typ),
     okenvp PG ->
     wft PG A -> wft PG B ->
     declarative_subtyping PG (t_and A B) B
 | DS_or : forall (A B C:typ),
     declarative_subtyping PG A C ->
     declarative_subtyping PG B C ->
     declarative_subtyping PG (t_union A B) C
 | DS_orl : forall (A B:typ),
     okenvp PG ->
     wft PG A -> wft PG B ->
     declarative_subtyping PG A (t_union A B)
 | DS_orr : forall (B A:typ),
     okenvp PG ->
     wft PG A -> wft PG B ->
     declarative_subtyping PG B (t_union A B)
 | DS_distArr : forall (A B1 B2:typ),
     okenvp PG ->
     wft PG A -> wft PG B1 -> wft PG B2 ->
     declarative_subtyping PG (t_and  (t_arrow A B1)   (t_arrow A B2) ) (t_arrow A (t_and B1 B2))
| DS_distArrU : forall (A1 B A2:typ),
     okenvp PG ->
     wft PG A1 -> wft PG A2 -> wft PG B ->
     declarative_subtyping PG (t_and  (t_arrow A1 B)   (t_arrow A2 B) ) (t_arrow (t_union A1 A2) B)
 | DS_distOr : forall (A1 B A2:typ),
     okenvp PG ->
     wft PG A1 -> wft PG A2 -> wft PG B ->
     declarative_subtyping PG (t_and  (t_union A1 B)   (t_union A2 B) ) (t_union  (t_and A1 A2)  B)
 | DS_prim : forall i A,
     okenvp PG ->
     binds i A PG ->
     declarative_subtyping PG (t_prim i) A.

Inductive ordu : typ -> Prop :=
 | OU_top :
     ordu t_top
 | OU_bot :
     ordu t_bot
 | OU_int :
     ordu t_int
 | OU_arrow : forall (A B:typ),
     ordu (t_arrow A B)
 | OU_and : forall (A B:typ),
     ordu A ->
     ordu B ->
     ordu (t_and A B)
 | OU_null :
     ordu t_unit
 | OU_prim : forall (i:var),
     ordu (t_prim i).

Inductive ordi : typ -> Prop :=
 | OI_top :
     ordi t_top
 | OI_bot :
     ordi t_bot
 | OI_int :
     ordi t_int
 | OI_arrow : forall (A B:typ),
     ordu A ->
     ordi B ->
     ordi (t_arrow A B)
 | OI_or : forall (A B:typ),
     ordi A ->
     ordi B ->
     ordi (t_union A B)
 | OI_null :
     ordi t_unit
 | OI_prim : forall (i:var),
     ordi (t_prim i).

Inductive splu : typ -> typ -> typ -> Prop :=
 | SpU_or : forall (A B:typ),
     splu (t_union A B) A B
 | SpU_andl : forall (A B A1 A2:typ),
     splu A A1 A2 ->
     splu (t_and A B) (t_and A1 B) (t_and A2 B)
 | SpU_andr : forall (A B B1 B2:typ),
     ordu A ->
     splu B B1 B2 ->
     splu (t_and A B) (t_and A B1) (t_and A B2).

Inductive spli : typ -> typ -> typ -> Prop :=
 | SpI_and : forall (A B:typ),
     spli (t_and A B) A B
 | SpI_arrow : forall (A B C D:typ),
     spli B C D ->
     spli (t_arrow A B) (t_arrow A C) (t_arrow A D)
 | SpI_arrowUnion : forall (A D B C:typ),
     ordi D ->
     splu A B C ->
     spli (t_arrow A D) (t_arrow B D) (t_arrow C D)
 | SpI_orl : forall (A B A1 A2:typ),
     spli A A1 A2 ->
     spli (t_union A B) (t_union A1 B) (t_union A2 B)
 | SpI_orr : forall (A B B1 B2:typ),
     ordi A ->
     spli B B1 B2 ->
     spli (t_union A B) (t_union A B1) (t_union A B2).

Inductive algo_sub : envp -> typ -> typ -> Prop :=
 | AS_refl : forall PG A,
     okenvp PG ->
     wft PG A ->
     algo_sub PG A A
 | AS_prim_neq : forall PG i A n1 n2,
     okenvp ((i, A) :: PG) ->

     i <> n1 ->
     algo_sub PG (t_prim n1) (t_prim n2) ->
     algo_sub (((i, A))::PG) (t_prim n1) (t_prim n2)
 | AS_prim_eq : forall PG j n1 n2,
     okenvp (((n1,t_prim j))::PG) ->

     algo_sub PG (t_prim j) (t_prim n2) ->
     algo_sub (((n1,t_prim j))::PG) (t_prim n1) (t_prim n2)
 | AS_top : forall PG (A:typ),
     okenvp PG ->
     wft PG A ->
     algo_sub PG A t_top
 | AS_bot : forall PG (A:typ),
     okenvp PG ->
     wft PG A ->
     algo_sub PG t_bot A
 | AS_arrow : forall PG (A1 A2 B1 B2:typ),
     algo_sub PG B1 A1 ->
     algo_sub PG A2 B2 ->
     algo_sub PG (t_arrow A1 A2) (t_arrow B1 B2)
 | AS_and : forall PG (A B B1 B2:typ),
     spli B B1 B2 ->
     algo_sub PG A B1 ->
     algo_sub PG A B2 ->
     algo_sub PG A B
 | AS_andl : forall PG (A B A1 A2:typ),
     wft PG A2 ->
     spli A A1 A2 ->
     algo_sub PG A1 B ->
     algo_sub PG A B
 | AS_andr : forall PG (A B A1 A2:typ),
     wft PG A1 ->
     spli A A1 A2 ->
     algo_sub PG A2 B ->
     algo_sub PG A B
 | AS_or : forall PG (A B A1 A2:typ),
     splu A A1 A2 ->
     algo_sub PG A1 B ->
     algo_sub PG A2 B ->
     algo_sub PG A B
 | AS_orl : forall PG (A B B1 B2:typ),
     wft PG B2 ->
     splu B B1 B2 ->
     algo_sub PG A B1 ->
     algo_sub PG A B
 | AS_orr : forall PG (A B B1 B2:typ),
     wft PG B1 ->
     splu B B1 B2 ->
     algo_sub PG A B2 ->
     algo_sub PG A B.

(** ---------- helper lemmas ---------- *)

Fixpoint size (A:typ) : nat :=
  match A with
  | t_arrow a b => S (size a + size b)
  | t_union a b => S (size a + size b)
  | t_and a b => S (size a + size b)
  | _ => 1
  end.

Lemma size_pos : forall A, 1 <= size A.
Proof. destruct A; simpl; lia. Qed.

Lemma ordu_splu : forall A, ordu A -> forall A1 A2, splu A A1 A2 -> False.
Proof.
  intros A H. induction H; intros A1 A2 S; inversion S; subst; eauto.
Qed.

Lemma ordi_spli : forall A, ordi A -> forall A1 A2, spli A A1 A2 -> False.
Proof.
  intros A H. induction H; intros A1 A2 S; inversion S; subst; eauto using ordu_splu.
Qed.

Lemma splu_det : forall A B C, splu A B C -> forall B' C', splu A B' C' -> B = B' /\ C = C'.
Proof.
  intros A B C H. induction H; intros B' C' H'; inversion H'; subst; eauto;
    try (exfalso; eauto using ordu_splu; fail);
    try (clear H; edestruct IHsplu as [? ?]; [eassumption|]; subst; auto; fail).
Qed.

Lemma spli_det : forall A B C, spli A B C -> forall B' C', spli A B' C' -> B = B' /\ C = C'.
Proof.
  intros A B C H. induction H; intros B' C' H'; inversion H'; subst; eauto;
    try (exfalso; eauto using ordi_spli, ordu_splu; fail);
    try (clear H; edestruct IHspli as [? ?]; [eassumption|]; subst; auto; fail);
    try (destruct (splu_det _ _ _ H0 _ _ H6) as [? ?]; subst; auto; fail).
Qed.

Lemma splu_size : forall A A1 A2, splu A A1 A2 -> size A1 < size A /\ size A2 < size A.
Proof.
  intros A A1 A2 H. induction H; simpl in *; lia.
Qed.

Lemma spli_size : forall A A1 A2, spli A A1 A2 -> size A1 < size A /\ size A2 < size A.
Proof.
  intros A A1 A2 H. induction H; simpl in *; try lia.
  - pose proof (splu_size _ _ _ H0). lia.
Qed.

Lemma splu_or_ordu : forall A, (exists A1 A2, splu A A1 A2) \/ ordu A.
Proof.
  induction A; try (right; constructor; fail).
  - left; eexists; eexists; constructor.
  - destruct IHA1 as [(A1' & A2' & H) | H1].
    + left; eexists; eexists; constructor; eauto.
    + destruct IHA2 as [(B1' & B2' & H) | H2].
      * left; eexists; eexists; apply SpU_andr; eauto.
      * right; constructor; auto.
Qed.

Lemma spli_or_ordi : forall A, (exists A1 A2, spli A A1 A2) \/ ordi A.
Proof.
  induction A; try (right; constructor; fail).
  - destruct IHA2 as [(B1' & B2' & H) | H2].
    + left; eexists; eexists; constructor; eauto.
    + destruct (splu_or_ordu A1) as [(C1 & C2 & H) | H1].
      * left; eexists; eexists; apply SpI_arrowUnion; eauto.
      * right; constructor; auto.
  - destruct IHA1 as [(A1' & A2' & H) | H1].
    + left; eexists; eexists; constructor; eauto.
    + destruct IHA2 as [(B1' & B2' & H) | H2].
      * left; eexists; eexists; apply SpI_orr; eauto.
      * right; constructor; auto.
  - left; eexists; eexists; constructor.
Qed.

Lemma ordu_spli : forall A A1 A2, ordu A -> spli A A1 A2 -> ordu A1 /\ ordu A2.
Proof.
  intros A A1 A2 H S. inversion S; subst; try (inversion H; fail).
  - inversion H; subst; auto.
  - split; constructor.
  - split; constructor.
Qed.

Lemma ordi_splu : forall A A1 A2, ordi A -> splu A A1 A2 -> ordi A1 /\ ordi A2.
Proof.
  intros A A1 A2 H S. inversion S; subst.
  - inversion H; subst; auto.
  - inversion H.
  - inversion H.
Qed.

(** well-formedness *)

Lemma wft_cons : forall PG A x T, wft PG A -> wft ((x,T)::PG) A.
Proof.
  intros PG A x T H. induction H; try constructor; auto.
  eapply wft_prim. apply binds_cons; eauto.
Qed.

Lemma wft_and_iff : forall PG A B, wft PG (t_and A B) <-> wft PG A /\ wft PG B.
Proof. intros; split; intros H; [inversion H; auto | destruct H; constructor; auto]. Qed.
Lemma wft_union_iff : forall PG A B, wft PG (t_union A B) <-> wft PG A /\ wft PG B.
Proof. intros; split; intros H; [inversion H; auto | destruct H; constructor; auto]. Qed.
Lemma wft_arrow_iff : forall PG A B, wft PG (t_arrow A B) <-> wft PG A /\ wft PG B.
Proof. intros; split; intros H; [inversion H; auto | destruct H; constructor; auto]. Qed.

Lemma splu_wft : forall A A1 A2, splu A A1 A2 -> forall PG, wft PG A <-> (wft PG A1 /\ wft PG A2).
Proof.
  intros A A1 A2 H. induction H; intros PG;
    rewrite ?wft_and_iff, ?wft_union_iff, ?wft_arrow_iff;
    try (specialize (IHsplu PG)); tauto.
Qed.

Lemma spli_wft : forall A A1 A2, spli A A1 A2 -> forall PG, wft PG A <-> (wft PG A1 /\ wft PG A2).
Proof.
  intros A A1 A2 H. induction H; intros PG;
    rewrite ?wft_and_iff, ?wft_union_iff, ?wft_arrow_iff;
    try (specialize (IHspli PG)); try (rewrite (splu_wft _ _ _ H0 PG)); tauto.
Qed.

Lemma algo_wf : forall PG A B, algo_sub PG A B -> okenvp PG /\ wft PG A /\ wft PG B.
Proof.
  intros PG A B H.
  induction H as [PG A Hok Hw | PG i A n1 n2 Hok Hne H IH | PG j n1 n2 Hok H IH
    | PG A Hok Hw | PG A Hok Hw | PG A1 A2 B1 B2 H1 IH1 H2 IH2
    | PG A B B1 B2 Hs H1 IH1 H2 IH2 | PG A B A1 A2 Hw Hs H IH | PG A B A1 A2 Hw Hs H IH
    | PG A B A1 A2 Hs H1 IH1 H2 IH2 | PG A B B1 B2 Hw Hs H IH | PG A B B1 B2 Hw Hs H IH].
  - auto.
  - destruct IH as [_ [h1 h2]]. repeat split; auto using wft_cons.
  - destruct IH as [_ [h1 h2]]. repeat split; auto using wft_cons.
    eapply wft_prim. apply binds_cons_2; reflexivity.
  - auto using wft_top.
  - auto using wft_bot.
  - destruct IH1 as [? [? ?]]; destruct IH2 as [? [? ?]].
    repeat split; auto; rewrite wft_arrow_iff; auto.
  - destruct IH1 as [? [? ?]]; destruct IH2 as [? [? ?]].
    repeat split; auto; rewrite (spli_wft _ _ _ Hs); auto.
  - destruct IH as [? [? ?]]. repeat split; auto; rewrite (spli_wft _ _ _ Hs); auto.
  - destruct IH as [? [? ?]]. repeat split; auto; rewrite (spli_wft _ _ _ Hs); auto.
  - destruct IH1 as [? [? ?]]; destruct IH2 as [? [? ?]].
    repeat split; auto; rewrite (splu_wft _ _ _ Hs); auto.
  - destruct IH as [? [? ?]]. repeat split; auto; rewrite (splu_wft _ _ _ Hs); auto.
  - destruct IH as [? [? ?]]. repeat split; auto; rewrite (splu_wft _ _ _ Hs); auto.
Qed.

Lemma algo_refl : forall PG A, okenvp PG -> wft PG A -> algo_sub PG A A.
Proof. intros; apply AS_refl; auto. Qed.

Lemma splu_sub : forall A A1 A2, splu A A1 A2 -> forall PG, okenvp PG -> wft PG A ->
  algo_sub PG A1 A /\ algo_sub PG A2 A.
Proof.
  intros A A1 A2 H.
  induction H as [A B | A B A1 A2 Hs IH | A B B1 B2 Ho Hs IH]; intros PG Hok Hw;
    rewrite ?wft_and_iff, ?wft_union_iff in Hw; destruct Hw as [Hw1 Hw2].
  - split.
    + eapply AS_orl; [|constructor | apply AS_refl; auto]; auto.
    + eapply AS_orr; [|constructor | apply AS_refl; auto]; auto.
  - pose proof (splu_wft _ _ _ Hs PG) as Hwa.
    destruct (IH PG Hok Hw1) as [I1 I2]. apply Hwa in Hw1 as [Hw3 Hw4].
    split; (eapply AS_and; [constructor | | ]).
    + eapply AS_andl; [|constructor | auto]; auto.
    + eapply AS_andr; [|constructor | apply AS_refl; auto]; auto.
    + eapply AS_andl; [|constructor | auto]; auto.
    + eapply AS_andr; [|constructor | apply AS_refl; auto]; auto.
  - pose proof (splu_wft _ _ _ Hs PG) as Hwa.
    destruct (IH PG Hok Hw2) as [I1 I2]. apply Hwa in Hw2 as [Hw3 Hw4].
    split; (eapply AS_and; [constructor | | ]).
    + eapply AS_andl; [|constructor | apply AS_refl; auto]; auto.
    + eapply AS_andr; [|constructor | auto]; auto.
    + eapply AS_andl; [|constructor | apply AS_refl; auto]; auto.
    + eapply AS_andr; [|constructor | auto]; auto.
Qed.

Lemma algo_ok : forall PG A B, algo_sub PG A B -> okenvp PG.
Proof. intros; apply (algo_wf _ _ _ H). Qed.
Lemma algo_wft_l : forall PG A B, algo_sub PG A B -> wft PG A.
Proof. intros; apply (algo_wf _ _ _ H). Qed.
Lemma algo_wft_r : forall PG A B, algo_sub PG A B -> wft PG B.
Proof. intros; apply (algo_wf _ _ _ H). Qed.
Hint Resolve algo_ok algo_wft_l algo_wft_r : core.

Lemma spli_sub : forall A A1 A2, spli A A1 A2 -> forall PG, okenvp PG -> wft PG A ->
  algo_sub PG A A1 /\ algo_sub PG A A2.
Proof.
  intros A A1 A2 H.
  induction H as [A B | A B C D Hs IH | A D B C Ho Hs | A B A1 A2 Hs IH | A B B1 B2 Ho Hs IH];
    intros PG Hok Hw.
  - rewrite wft_and_iff in Hw. destruct Hw as [Hw1 Hw2]. split.
    + eapply AS_andl; [|constructor | apply AS_refl; auto]; auto.
    + eapply AS_andr; [|constructor | apply AS_refl; auto]; auto.
  - rewrite wft_arrow_iff in Hw. destruct Hw as [Hw1 Hw2].
    destruct (IH PG Hok Hw2) as [I1 I2]. split; apply AS_arrow; auto using AS_refl.
  - rewrite wft_arrow_iff in Hw. destruct Hw as [Hw1 Hw2].
    destruct (splu_sub _ _ _ Hs PG Hok Hw1) as [I1 I2]. split; apply AS_arrow; auto using AS_refl.
  - rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
    destruct (IH PG Hok Hw1) as [I1 I2]. split.
    + apply AS_or with (A1 := A) (A2 := B); [constructor | | ].
      * eapply AS_orl; [|constructor|exact I1]; auto.
      * eapply AS_orr; [exact (algo_wft_r _ _ _ I1) |constructor|apply AS_refl; auto].
    + apply AS_or with (A1 := A) (A2 := B); [constructor | | ].
      * eapply AS_orl; [|constructor|exact I2]; auto.
      * eapply AS_orr; [exact (algo_wft_r _ _ _ I2) |constructor|apply AS_refl; auto].
  - rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
    destruct (IH PG Hok Hw2) as [I1 I2]. split.
    + apply AS_or with (A1 := A) (A2 := B); [constructor | | ].
      * eapply AS_orl; [exact (algo_wft_r _ _ _ I1) |constructor|apply AS_refl; auto].
      * eapply AS_orr; [|constructor|exact I1]; auto.
    + apply AS_or with (A1 := A) (A2 := B); [constructor | | ].
      * eapply AS_orl; [exact (algo_wft_r _ _ _ I2) |constructor|apply AS_refl; auto].
      * eapply AS_orr; [|constructor|exact I2]; auto.
Qed.

Lemma splu_inv : forall PG A B, algo_sub PG A B -> forall A1 A2, splu A A1 A2 ->
  algo_sub PG A1 B /\ algo_sub PG A2 B.
Proof.
  intros PG A B H.
  induction H as [PG A Hok Hw | PG i A n1 n2 Hok Hne H IH | PG j n1 n2 Hok H IH
    | PG A Hok Hw | PG A Hok Hw | PG A1 A2 B1 B2 H1 IH1 H2 IH2
    | PG A B B1 B2 Hs H1 IH1 H2 IH2 | PG A B A1 A2 Hw Hs H IH | PG A B A1 A2 Hw Hs H IH
    | PG A B A1 A2 Hs H1 IH1 H2 IH2 | PG A B B1 B2 Hw Hs H IH | PG A B B1 B2 Hw Hs H IH];
    intros X1 X2 Hu.
  - exact (splu_sub _ _ _ Hu PG Hok Hw).
  - inversion Hu.
  - inversion Hu.
  - apply (splu_wft _ _ _ Hu PG) in Hw. destruct Hw. split; apply AS_top; auto.
  - inversion Hu.
  - inversion Hu.
  - destruct (IH1 _ _ Hu); destruct (IH2 _ _ Hu). split; eapply AS_and; eauto.
  - (* andl *)
    inversion Hs; subst; inversion Hu; subst.
    + destruct (IH _ _ H4) as [I1 I2]. split; [eapply AS_andl; [exact Hw | constructor | exact I1] | eapply AS_andl; [exact Hw | constructor | exact I2]].
    + pose proof (proj1 (splu_wft _ _ _ H5 PG) Hw) as [Hw1 Hw2].
      split; [eapply AS_andl; [exact Hw1 | constructor | exact H] | eapply AS_andl; [exact Hw2 | constructor | exact H]].
    + destruct (IH _ _ (SpU_or A3 X2)) as [I1 I2]. rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
      split; [eapply AS_andl; [exact Hw1 | exact H0 | exact I1] | exact I2].
    + destruct (IH _ _ (SpU_or X1 B1)) as [I1 I2]. rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
      split; [exact I1 | eapply AS_andl; [exact Hw2 | exact H1 | exact I2]].
  - (* andr *)
    inversion Hs; subst; inversion Hu; subst.
    + pose proof (proj1 (splu_wft _ _ _ H4 PG) Hw) as [Hw1 Hw2].
      split; [eapply AS_andr; [exact Hw1 | constructor | exact H] | eapply AS_andr; [exact Hw2 | constructor | exact H]].
    + destruct (IH _ _ H5) as [I1 I2]. split; [eapply AS_andr; [exact Hw | constructor | exact I1] | eapply AS_andr; [exact Hw | constructor | exact I2]].
    + destruct (IH _ _ (SpU_or A4 X2)) as [I1 I2]. rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
      split; [eapply AS_andr; [exact Hw1 | exact H0 | exact I1] | exact I2].
    + destruct (IH _ _ (SpU_or X1 B2)) as [I1 I2]. rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
      split; [exact I1 | eapply AS_andr; [exact Hw2 | exact H1 | exact I2]].
  - destruct (splu_det _ _ _ Hs _ _ Hu) as [? ?]; subst. split; assumption.
  - destruct (IH _ _ Hu) as [I1 I2]. split; [eapply AS_orl; eassumption | eapply AS_orl; eassumption].
  - destruct (IH _ _ Hu) as [I1 I2]. split; [eapply AS_orr; eassumption | eapply AS_orr; eassumption].
Qed.

Lemma spli_inv : forall PG A B, algo_sub PG A B -> forall B1 B2, spli B B1 B2 ->
  algo_sub PG A B1 /\ algo_sub PG A B2.
Proof.
  intros PG A B H.
  induction H as [PG A Hok Hw | PG i A n1 n2 Hok Hne H IH | PG j n1 n2 Hok H IH
    | PG A Hok Hw | PG A Hok Hw | PG A1 A2 B1 B2 H1 IH1 H2 IH2
    | PG A B B1 B2 Hs H1 IH1 H2 IH2 | PG A B A1 A2 Hw Hs H IH | PG A B A1 A2 Hw Hs H IH
    | PG A B A1 A2 Hs H1 IH1 H2 IH2 | PG A B B1 B2 Hw Hs H IH | PG A B B1 B2 Hw Hs H IH];
    intros Y1 Y2 Hu.
  - exact (spli_sub _ _ _ Hu PG Hok Hw).
  - inversion Hu.
  - inversion Hu.
  - inversion Hu.
  - apply (spli_wft _ _ _ Hu PG) in Hw. destruct Hw. split; apply AS_bot; auto.
  - inversion Hu; subst.
    + destruct (IH2 _ _ H5) as [I1 I2]. split; apply AS_arrow; auto.
    + destruct (splu_inv _ _ _ H1 _ _ H6) as [I1 I2]. split; apply AS_arrow; auto.
  - destruct (spli_det _ _ _ Hs _ _ Hu) as [? ?]; subst. split; assumption.
  - destruct (IH _ _ Hu) as [I1 I2]. split; [eapply AS_andl; [exact Hw | exact Hs | exact I1] | eapply AS_andl; [exact Hw | exact Hs | exact I2]].
  - destruct (IH _ _ Hu) as [I1 I2]. split; [eapply AS_andr; [exact Hw | exact Hs | exact I1] | eapply AS_andr; [exact Hw | exact Hs | exact I2]].
  - destruct (IH1 _ _ Hu) as [I1 I2]. destruct (IH2 _ _ Hu) as [I3 I4].
    split; [eapply AS_or; [exact Hs | exact I1 | exact I3] | eapply AS_or; [exact Hs | exact I2 | exact I4]].
  - inversion Hs; subst; inversion Hu; subst.
    + destruct (IH _ _ H4) as [I1 I2].
      split; [eapply AS_orl; [exact Hw | constructor | exact I1] | eapply AS_orl; [exact Hw | constructor | exact I2]].
    + pose proof (proj1 (spli_wft _ _ _ H5 PG) Hw) as [W0 W3].
      split; [eapply AS_orl; [exact W0 | constructor | exact H] | eapply AS_orl; [exact W3 | constructor | exact H]].
    + rewrite wft_and_iff in Hw. destruct Hw as [Hw1 Hw2].
      destruct (IH _ _ (SpI_and A1 Y2)) as [I1 I2].
      split; [eapply AS_orl; [exact Hw1 | exact H0 | exact I1] | exact I2].
    + rewrite wft_and_iff in Hw. destruct Hw as [Hw1 Hw2].
      destruct (IH _ _ (SpI_and Y1 B3)) as [I1 I2].
      split; [exact I1 | eapply AS_orl; [exact Hw2 | exact H1 | exact I2]].
  - inversion Hs; subst; inversion Hu; subst.
    + pose proof (proj1 (spli_wft _ _ _ H4 PG) Hw) as [W0 W3].
      split; [eapply AS_orr; [exact W0 | constructor | exact H] | eapply AS_orr; [exact W3 | constructor | exact H]].
    + destruct (IH _ _ H5) as [I1 I2].
      split; [eapply AS_orr; [exact Hw | constructor | exact I1] | eapply AS_orr; [exact Hw | constructor | exact I2]].
    + rewrite wft_and_iff in Hw. destruct Hw as [Hw1 Hw2].
      destruct (IH _ _ (SpI_and A2 Y2)) as [I1 I2].
      split; [eapply AS_orr; [exact Hw1 | exact H0 | exact I1] | exact I2].
    + rewrite wft_and_iff in Hw. destruct Hw as [Hw1 Hw2].
      destruct (IH _ _ (SpI_and Y1 B4)) as [I1 I2].
      split; [exact I1 | eapply AS_orr; [exact Hw2 | exact H1 | exact I2]].
Qed.

Lemma prime_u : forall PG A B, algo_sub PG A B -> ordu A -> forall B1 B2, splu B B1 B2 ->
  algo_sub PG A B1 \/ algo_sub PG A B2.
Proof.
  intros PG A B H.
  induction H as [PG A Hok Hw | PG i A n1 n2 Hok Hne H IH | PG j n1 n2 Hok H IH
    | PG A Hok Hw | PG A Hok Hw | PG A1 A2 B1 B2 H1 IH1 H2 IH2
    | PG A B B1 B2 Hs H1 IH1 H2 IH2 | PG A B A1 A2 Hw Hs H IH | PG A B A1 A2 Hw Hs H IH
    | PG A B A1 A2 Hs H1 IH1 H2 IH2 | PG A B B1 B2 Hw Hs H IH | PG A B B1 B2 Hw Hs H IH];
    intros Ho Y1 Y2 Hu.
  - exfalso; eapply ordu_splu; eassumption.
  - inversion Hu.
  - inversion Hu.
  - inversion Hu.
  - apply (splu_wft _ _ _ Hu PG) in Hw. destruct Hw. left; apply AS_bot; auto.
  - inversion Hu.
  - inversion Hu; subst; inversion Hs; subst.
    + destruct (IH1 Ho _ _ (SpU_or A1 Y2)) as [I1|I1]; [destruct (IH2 Ho _ _ (SpU_or A2 Y2)) as [I2|I2]|].
      * left; eapply AS_and; [exact H5 | exact I1 | exact I2].
      * right; exact I2.
      * right; exact I1.
    + destruct (IH1 Ho _ _ (SpU_or Y1 B0)) as [I1|I1]; [left; exact I1|].
      destruct (IH2 Ho _ _ (SpU_or Y1 B3)) as [I2|I2]; [left; exact I2|].
      right; eapply AS_and; [exact H6 | exact I1 | exact I2].
    + destruct (IH1 Ho _ _ H) as [I|I]; [left|right]; eapply AS_and; [constructor | exact I | exact H2 | constructor | exact I | exact H2].
    + destruct (IH2 Ho _ _ H0) as [I|I]; [left|right]; eapply AS_and; [constructor | exact H1 | exact I | constructor | exact H1 | exact I].
  - destruct (ordu_spli _ _ _ Ho Hs) as [O1 O2].
    destruct (IH O1 _ _ Hu) as [I|I]; [left|right]; eapply AS_andl; eassumption.
  - destruct (ordu_spli _ _ _ Ho Hs) as [O1 O2].
    destruct (IH O2 _ _ Hu) as [I|I]; [left|right]; eapply AS_andr; eassumption.
  - exfalso; eapply ordu_splu; eassumption.
  - destruct (splu_det _ _ _ Hs _ _ Hu) as [? ?]; subst. left; exact H.
  - destruct (splu_det _ _ _ Hs _ _ Hu) as [? ?]; subst. right; exact H.
Qed.

Lemma prime_i : forall PG A B, algo_sub PG A B -> ordi B -> forall A1 A2, spli A A1 A2 ->
  algo_sub PG A1 B \/ algo_sub PG A2 B.
Proof.
  intros PG A B H.
  induction H as [PG A Hok Hw | PG i A n1 n2 Hok Hne H IH | PG j n1 n2 Hok H IH
    | PG A Hok Hw | PG A Hok Hw | PG A1 A2 B1 B2 H1 IH1 H2 IH2
    | PG A B B1 B2 Hs H1 IH1 H2 IH2 | PG A B A1 A2 Hw Hs H IH | PG A B A1 A2 Hw Hs H IH
    | PG A B A1 A2 Hs H1 IH1 H2 IH2 | PG A B B1 B2 Hw Hs H IH | PG A B B1 B2 Hw Hs H IH];
    intros Ho Y1 Y2 Hu.
  - exfalso; eapply ordi_spli; eassumption.
  - inversion Hu.
  - inversion Hu.
  - apply (spli_wft _ _ _ Hu PG) in Hw. destruct Hw. left; apply AS_top; auto.
  - inversion Hu.
  - inversion Ho; subst. inversion Hu; subst.
    + destruct (IH2 H4 _ _ H7) as [I|I]; [left|right]; apply AS_arrow; assumption.
    + destruct (prime_u _ _ _ H1 H3 _ _ H8) as [I|I]; [left|right]; apply AS_arrow; assumption.
  - exfalso; eapply ordi_spli; eassumption.
  - destruct (spli_det _ _ _ Hs _ _ Hu) as [? ?]; subst. left; exact H.
  - destruct (spli_det _ _ _ Hs _ _ Hu) as [? ?]; subst. right; exact H.
  - inversion Hs; subst; inversion Hu; subst.
    + destruct (IH1 Ho _ _ H5) as [I|I]; [left|right]; eapply AS_or; [constructor | exact I | exact H2 | constructor | exact I | exact H2].
    + destruct (IH2 Ho _ _ H6) as [I|I]; [left|right]; eapply AS_or; [constructor | exact H1 | exact I | constructor | exact H1 | exact I].
    + destruct (IH1 Ho _ _ (SpI_and A3 Y2)) as [I1|I1]; [|right; exact I1].
      destruct (IH2 Ho _ _ (SpI_and A4 Y2)) as [I2|I2]; [|right; exact I2].
      left; eapply AS_or; [exact H | exact I1 | exact I2].
    + destruct (IH1 Ho _ _ (SpI_and Y1 B1)) as [I1|I1]; [left; exact I1|].
      destruct (IH2 Ho _ _ (SpI_and Y1 B2)) as [I2|I2]; [left; exact I2|].
      right; eapply AS_or; [exact H0 | exact I1 | exact I2].
  - destruct (ordi_splu _ _ _ Ho Hs) as [O1 O2].
    destruct (IH O1 _ _ Hu) as [I|I]; [left|right]; eapply AS_orl; [exact Hw | exact Hs | exact I | exact Hw | exact Hs | exact I].
  - destruct (ordi_splu _ _ _ Ho Hs) as [O1 O2].
    destruct (IH O2 _ _ Hu) as [I|I]; [left|right]; eapply AS_orr; [exact Hw | exact Hs | exact I | exact Hw | exact Hs | exact I].
Qed.

Ltac nosplit :=
  match goal with
  | H : spli _ _ _ |- _ => solve [inversion H]
  | H : splu _ _ _ |- _ => solve [inversion H]
  end.

Lemma okenv_cons_inv : forall PG x T, okenvp ((x,T)::PG) -> okenvp PG /\ x `notin` dom PG.
Proof. intros. inversion H; subst; auto. Qed.

Lemma wft_prim_in : forall PG i, wft PG (t_prim i) -> i `in` dom PG.
Proof. intros. inversion H; subst. eapply binds_In; eauto. Qed.

Lemma prim_tail : forall PG x T i k, okenvp ((x,T)::PG) -> wft PG (t_prim i) ->
  algo_sub ((x,T)::PG) (t_prim i) (t_prim k) -> algo_sub PG (t_prim i) (t_prim k).
Proof.
  intros PG x T i k Hok Hw H.
  inversion H; subst; try nosplit.
  - apply AS_refl; [apply (okenv_cons_inv _ _ _ Hok) | assumption].
  - assumption.
  - exfalso. apply wft_prim_in in Hw. destruct (okenv_cons_inv _ _ _ Hok) as [_ Hn]. contradiction.
Qed.

Lemma prim_trans : forall PG A B, algo_sub PG A B -> forall i j, A = t_prim i -> B = t_prim j ->
  forall k, algo_sub PG (t_prim j) (t_prim k) -> algo_sub PG (t_prim i) (t_prim k).
Proof.
  intros PG A B H.
  induction H as [PG A Hok Hw | PG i A n1 n2 Hok Hne H IH | PG j n1 n2 Hok H IH
    | PG A Hok Hw | PG A Hok Hw | PG A1 A2 B1 B2 H1 IH1 H2 IH2
    | PG A B B1 B2 Hs H1 IH1 H2 IH2 | PG A B A1 A2 Hw Hs H IH | PG A B A1 A2 Hw Hs H IH
    | PG A B A1 A2 Hs H1 IH1 H2 IH2 | PG A B B1 B2 Hw Hs H IH | PG A B B1 B2 Hw Hs H IH];
    intros i' j' EA EB k Hk; try discriminate.
  - rewrite EA in EB. inversion EB; subst. exact Hk.
  - inversion EA; inversion EB; subst.
    pose proof (prim_tail _ _ _ _ _ Hok (algo_wft_r _ _ _ H) Hk) as Hk'.
    apply AS_prim_neq; [exact Hok | exact Hne | eapply IH; [reflexivity | reflexivity | exact Hk']].
  - inversion EA; inversion EB; subst.
    pose proof (prim_tail _ _ _ _ _ Hok (algo_wft_r _ _ _ H) Hk) as Hk'.
    apply AS_prim_eq; [exact Hok | eapply IH; [reflexivity | reflexivity | exact Hk']].
  - subst. inversion Hs.
  - subst. inversion Hs.
  - subst. inversion Hs.
  - subst. inversion Hs.
  - subst. inversion Hs.
  - subst. inversion Hs.
Qed.

Lemma atom_inv : forall PG A B, algo_sub PG A B -> ordu A -> ordi A -> ordu B -> ordi B ->
  A = B \/ B = t_top \/ A = t_bot \/ (exists n1 n2, A = t_prim n1 /\ B = t_prim n2) \/
  (exists A1 A2 B1 B2, A = t_arrow A1 A2 /\ B = t_arrow B1 B2 /\ algo_sub PG B1 A1 /\ algo_sub PG A2 B2).
Proof.
  intros PG A B H H1 H2 H3 H4. inversion H; subst; try (exfalso; eauto using ordi_spli, ordu_splu; fail).
  - auto.
  - right; right; right; left; eauto.
  - right; right; right; left; eauto.
  - auto.
  - auto.
  - right; right; right; right; eauto 10.
Qed.

Lemma algo_trans_aux : forall n PG A B C, size A + size B + size C = n ->
  algo_sub PG A B -> algo_sub PG B C -> algo_sub PG A C.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  intros PG A B C Hn H1 H2.
  destruct (splu_or_ordu A) as [(A1 & A2 & Hu) | OA].
  { destruct (splu_inv _ _ _ H1 _ _ Hu) as [I1 I2]. destruct (splu_size _ _ _ Hu).
    eapply AS_or; [exact Hu | | ].
    - eapply IH; [|reflexivity|exact I1|exact H2]. lia.
    - eapply IH; [|reflexivity|exact I2|exact H2]. lia. }
  destruct (spli_or_ordi C) as [(C1 & C2 & Hc) | OC].
  { destruct (spli_inv _ _ _ H2 _ _ Hc) as [J1 J2]. destruct (spli_size _ _ _ Hc).
    eapply AS_and; [exact Hc | | ].
    - eapply IH; [|reflexivity|exact H1|exact J1]. lia.
    - eapply IH; [|reflexivity|exact H1|exact J2]. lia. }
  destruct (splu_or_ordu B) as [(B1 & B2 & Hb) | OB].
  { destruct (prime_u _ _ _ H1 OA _ _ Hb) as [I|I]; destruct (splu_inv _ _ _ H2 _ _ Hb) as [J1 J2];
      destruct (splu_size _ _ _ Hb).
    - eapply IH; [|reflexivity|exact I|exact J1]. lia.
    - eapply IH; [|reflexivity|exact I|exact J2]. lia. }
  destruct (spli_or_ordi B) as [(B1 & B2 & Hb) | OBi].
  { destruct (prime_i _ _ _ H2 OC _ _ Hb) as [J|J]; destruct (spli_inv _ _ _ H1 _ _ Hb) as [I1 I2];
      destruct (spli_size _ _ _ Hb).
    - eapply IH; [|reflexivity|exact I1|exact J]. lia.
    - eapply IH; [|reflexivity|exact I2|exact J]. lia. }
  destruct (splu_or_ordu C) as [(C1 & C2 & Hc) | OCu].
  { destruct (prime_u _ _ _ H2 OB _ _ Hc) as [J|J]; destruct (splu_size _ _ _ Hc);
      pose proof (proj2 (proj2 (algo_wf _ _ _ H2))) as Hwc;
      apply (splu_wft _ _ _ Hc PG) in Hwc; destruct Hwc as [Hw1 Hw2].
    - eapply AS_orl; [exact Hw2 | exact Hc | ].
      eapply IH; [|reflexivity|exact H1|exact J]. lia.
    - eapply AS_orr; [exact Hw1 | exact Hc | ].
      eapply IH; [|reflexivity|exact H1|exact J]. lia. }
  destruct (spli_or_ordi A) as [(A1 & A2 & Ha) | OAi].
  { destruct (prime_i _ _ _ H1 OBi _ _ Ha) as [I|I]; destruct (spli_size _ _ _ Ha);
      pose proof (proj1 (proj2 (algo_wf _ _ _ H1))) as Hwa;
      apply (spli_wft _ _ _ Ha PG) in Hwa; destruct Hwa as [Hw1 Hw2].
    - eapply AS_andl; [exact Hw2 | exact Ha | ].
      eapply IH; [|reflexivity|exact I|exact H2]. lia.
    - eapply AS_andr; [exact Hw1 | exact Ha | ].
      eapply IH; [|reflexivity|exact I|exact H2]. lia. }
  (* all atomic *)
  destruct (atom_inv _ _ _ H1 OA OAi OB OBi) as [E | [E | [E | [E | E]]]].
  - subst. exact H2.
  - subst. destruct (atom_inv _ _ _ H2 OB OBi OCu OC) as [F | [F | [F | [F | F]]]].
    + subst. exact H1.
    + subst. exact H1.
    + discriminate.
    + destruct F as (? & ? & F1 & F2). discriminate.
    + destruct F as (? & ? & ? & ? & F1 & F2 & F3 & F4). discriminate.
  - subst. apply AS_bot; eauto.
  - destruct E as (n1 & n2 & E1 & E2). subst.
    destruct (atom_inv _ _ _ H2 OB OBi OCu OC) as [F | [F | [F | [F | F]]]].
    + subst. exact H1.
    + subst. apply AS_top; eauto.
    + discriminate.
    + destruct F as (m1 & m2 & F1 & F2). inversion F1; subst.
      eapply prim_trans; [exact H1 | reflexivity | reflexivity | exact H2].
    + destruct F as (? & ? & ? & ? & F1 & F2 & F3 & F4). discriminate.
  - destruct E as (A1 & A2 & B1 & B2 & E1 & E2 & E3 & E4). subst.
    destruct (atom_inv _ _ _ H2 OB OBi OCu OC) as [F | [F | [F | [F | F]]]].
    + subst. exact H1.
    + subst. apply AS_top; eauto.
    + discriminate.
    + destruct F as (? & ? & F1 & F2). discriminate.
    + destruct F as (B1' & B2' & C1 & C2 & F1 & F2 & F3 & F4). subst. inversion F1; subst.
      pose proof (size_pos A1). pose proof (size_pos A2). pose proof (size_pos B1').
      pose proof (size_pos B2'). pose proof (size_pos C1). pose proof (size_pos C2).
      apply AS_arrow.
      * eapply IH; [|reflexivity|exact F3|exact E3]. simpl; lia.
      * eapply IH; [|reflexivity|exact E4|exact F4]. simpl; lia.
Qed.

Lemma algo_trans : forall PG A B C, algo_sub PG A B -> algo_sub PG B C -> algo_sub PG A C.
Proof. intros; eapply algo_trans_aux; eauto. Qed.

Hint Constructors wft : core.

Lemma decl_weak : forall PG A B, declarative_subtyping PG A B ->
  forall x T, okenvp ((x,T)::PG) -> declarative_subtyping ((x,T)::PG) A B.
Proof.
  intros PG A B H. induction H; intros x T Hok;
    try (constructor; auto using wft_cons; fail);
    try (eapply DS_trans; eauto; fail);
    try (constructor; eauto; fail).
Qed.

Section decl_lemmas.
Variable PG : envp.
Variable Hok : okenvp PG.
Notation D := (declarative_subtyping PG).

Lemma d_refl : forall A, wft PG A -> D A A.
Proof. intros; apply DS_refl; auto. Qed.

Lemma d_and_comm : forall a b, wft PG a -> wft PG b -> D (t_and a b) (t_and b a).
Proof. intros. apply DS_and; [apply DS_andr | apply DS_andl]; auto. Qed.

Lemma d_or_comm : forall a b, wft PG a -> wft PG b -> D (t_union a b) (t_union b a).
Proof. intros. apply DS_or; [apply DS_orr | apply DS_orl]; auto. Qed.

Lemma d_dist_l : forall a b c, wft PG a -> wft PG b -> wft PG c ->
  D (t_and a (t_union b c)) (t_union (t_and a b) (t_and a c)).
Proof.
  intros a b c Wa Wb Wc.
  assert (P1 : D (t_and a (t_union b c)) (t_and (t_union a c) (t_union b c))).
  { apply DS_and.
    - eapply DS_trans; [apply DS_andl | apply DS_orl]; auto.
    - apply DS_andr; auto. }
  assert (P2 : D (t_and (t_union a c) (t_union b c)) (t_union (t_and a b) c)).
  { apply DS_distOr; auto. }
  assert (P3 : D (t_and a (t_union b c)) (t_and a (t_union (t_and a b) c))).
  { apply DS_and; [apply DS_andl; auto | eapply DS_trans; [exact P1 | exact P2]]. }
  assert (P4 : D (t_and a (t_union (t_and a b) c)) (t_and (t_union a (t_and a b)) (t_union c (t_and a b)))).
  { apply DS_and.
    - eapply DS_trans; [apply DS_andl | apply DS_orl]; auto.
    - eapply DS_trans; [apply DS_andr | apply d_or_comm]; auto. }
  assert (P5 : D (t_and (t_union a (t_and a b)) (t_union c (t_and a b))) (t_union (t_and a c) (t_and a b))).
  { apply DS_distOr; auto. }
  assert (P6 : D (t_union (t_and a c) (t_and a b)) (t_union (t_and a b) (t_and a c))).
  { apply d_or_comm; auto. }
  eapply DS_trans; [exact P3 | ].
  eapply DS_trans; [exact P4 | ].
  eapply DS_trans; [exact P5 | exact P6].
Qed.

Lemma d_dist_r : forall a b c, wft PG a -> wft PG b -> wft PG c ->
  D (t_and (t_union a b) c) (t_union (t_and a c) (t_and b c)).
Proof.
  intros a b c Wa Wb Wc.
  eapply DS_trans; [apply d_and_comm; auto | ].
  eapply DS_trans; [apply d_dist_l; auto | ].
  apply DS_or.
  - eapply DS_trans; [apply d_and_comm; auto | apply DS_orl; auto].
  - eapply DS_trans; [apply d_and_comm; auto | apply DS_orr; auto].
Qed.

Lemma splu_decl : forall A A1 A2, splu A A1 A2 -> wft PG A ->
  D A1 A /\ D A2 A /\ D A (t_union A1 A2).
Proof.
  intros A A1 A2 H.
  induction H as [A B | A B A1 A2 Hs IH | A B B1 B2 Ho Hs IH]; intros Hw;
    rewrite ?wft_and_iff, ?wft_union_iff in Hw; destruct Hw as [Hw1 Hw2].
  - repeat split; auto using DS_orl, DS_orr, DS_refl.
  - pose proof (proj1 (splu_wft _ _ _ Hs PG) Hw1) as [W1 W2].
    destruct (IH Hw1) as [I1 [I2 I3]].
    repeat split.
    + apply DS_and; [eapply DS_trans; [apply DS_andl | exact I1] | apply DS_andr]; auto.
    + apply DS_and; [eapply DS_trans; [apply DS_andl | exact I2] | apply DS_andr]; auto.
    + eapply DS_trans; [|apply d_dist_r; auto].
      apply DS_and; [eapply DS_trans; [apply DS_andl | exact I3] | apply DS_andr]; auto.
  - pose proof (proj1 (splu_wft _ _ _ Hs PG) Hw2) as [W1 W2].
    destruct (IH Hw2) as [I1 [I2 I3]].
    repeat split.
    + apply DS_and; [apply DS_andl | eapply DS_trans; [apply DS_andr | exact I1]]; auto.
    + apply DS_and; [apply DS_andl | eapply DS_trans; [apply DS_andr | exact I2]]; auto.
    + eapply DS_trans; [|apply d_dist_l; auto].
      apply DS_and; [apply DS_andl | eapply DS_trans; [apply DS_andr | exact I3]]; auto.
Qed.

Lemma spli_decl : forall A A1 A2, spli A A1 A2 -> wft PG A ->
  D A A1 /\ D A A2 /\ D (t_and A1 A2) A.
Proof.
  intros A A1 A2 H.
  induction H as [A B | A B C D' Hs IH | A D' B C Ho Hs | A B A1 A2 Hs IH | A B B1 B2 Ho Hs IH]; intros Hw.
  - rewrite wft_and_iff in Hw. destruct Hw as [Hw1 Hw2].
    repeat split; auto using DS_andl, DS_andr, DS_refl.
  - rewrite wft_arrow_iff in Hw. destruct Hw as [Hw1 Hw2].
    pose proof (proj1 (spli_wft _ _ _ Hs PG) Hw2) as [W1 W2].
    destruct (IH Hw2) as [I1 [I2 I3]].
    repeat split.
    + apply DS_arrow; [apply d_refl | ]; auto.
    + apply DS_arrow; [apply d_refl | ]; auto.
    + eapply DS_trans; [apply DS_distArr; auto|].
      apply DS_arrow; [apply d_refl | ]; auto.
  - rewrite wft_arrow_iff in Hw. destruct Hw as [Hw1 Hw2].
    pose proof (proj1 (splu_wft _ _ _ Hs PG) Hw1) as [W1 W2].
    destruct (splu_decl _ _ _ Hs Hw1) as [I1 [I2 I3]].
    repeat split.
    + apply DS_arrow; [exact I1 | apply d_refl; auto].
    + apply DS_arrow; [exact I2 | apply d_refl; auto].
    + eapply DS_trans; [apply DS_distArrU; auto|].
      apply DS_arrow; [exact I3 | apply d_refl; auto].
  - rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
    pose proof (proj1 (spli_wft _ _ _ Hs PG) Hw1) as [W1 W2].
    destruct (IH Hw1) as [I1 [I2 I3]].
    repeat split.
    + apply DS_or; [eapply DS_trans; [exact I1 | apply DS_orl] | apply DS_orr]; auto.
    + apply DS_or; [eapply DS_trans; [exact I2 | apply DS_orl] | apply DS_orr]; auto.
    + eapply DS_trans; [apply DS_distOr; auto|].
      apply DS_or; [eapply DS_trans; [exact I3 | apply DS_orl] | apply DS_orr]; auto.
  - rewrite wft_union_iff in Hw. destruct Hw as [Hw1 Hw2].
    pose proof (proj1 (spli_wft _ _ _ Hs PG) Hw2) as [W1 W2].
    destruct (IH Hw2) as [I1 [I2 I3]].
    repeat split.
    + apply DS_or; [apply DS_orl | eapply DS_trans; [exact I1 | apply DS_orr]]; auto.
    + apply DS_or; [apply DS_orl | eapply DS_trans; [exact I2 | apply DS_orr]]; auto.
    + assert (Q1 : D (t_and (t_union A B1) (t_union A B2)) (t_and (t_union B1 A) (t_union B2 A))).
      { apply DS_and.
        - eapply DS_trans; [apply DS_andl | apply d_or_comm]; auto.
        - eapply DS_trans; [apply DS_andr | apply d_or_comm]; auto. }
      assert (Q2 : D (t_and (t_union B1 A) (t_union B2 A)) (t_union (t_and B1 B2) A)).
      { apply DS_distOr; auto. }
      assert (Q3 : D (t_union (t_and B1 B2) A) (t_union A B)).
      { apply DS_or; [eapply DS_trans; [exact I3 | apply DS_orr] | apply DS_orl]; auto. }
      eapply DS_trans; [exact Q1 | ].
      eapply DS_trans; [exact Q2 | exact Q3].
Qed.

End decl_lemmas.

Lemma algo2decl : forall PG A B, algo_sub PG A B -> declarative_subtyping PG A B.
Proof.
  intros PG A B H.
  induction H as [PG A Hok Hw | PG i A n1 n2 Hok Hne H IH | PG j n1 n2 Hok H IH
    | PG A Hok Hw | PG A Hok Hw | PG A1 A2 B1 B2 H1 IH1 H2 IH2
    | PG A B B1 B2 Hs H1 IH1 H2 IH2 | PG A B A1 A2 Hw Hs H IH | PG A B A1 A2 Hw Hs H IH
    | PG A B A1 A2 Hs H1 IH1 H2 IH2 | PG A B B1 B2 Hw Hs H IH | PG A B B1 B2 Hw Hs H IH].
  - apply DS_refl; auto.
  - apply decl_weak; auto.
  - eapply DS_trans; [apply DS_prim; [exact Hok | apply binds_cons_2; reflexivity] | apply decl_weak; auto].
  - apply DS_top; auto.
  - apply DS_bot; auto.
  - apply DS_arrow; auto.
  - pose proof (algo_ok _ _ _ H1) as Hok.
    pose proof (algo_wft_r _ _ _ H1) as W1. pose proof (algo_wft_r _ _ _ H2) as W2.
    assert (WB : wft PG B) by (rewrite (spli_wft _ _ _ Hs); auto).
    destruct (spli_decl PG Hok _ _ _ Hs WB) as [_ [_ I3]].
    eapply DS_trans; [apply DS_and; [exact IH1 | exact IH2] | exact I3].
  - pose proof (algo_ok _ _ _ H) as Hok.
    pose proof (algo_wft_l _ _ _ H) as W1.
    assert (WA : wft PG A) by (rewrite (spli_wft _ _ _ Hs); auto).
    destruct (spli_decl PG Hok _ _ _ Hs WA) as [I1 _].
    eapply DS_trans; [exact I1 | exact IH].
  - pose proof (algo_ok _ _ _ H) as Hok.
    pose proof (algo_wft_l _ _ _ H) as W1.
    assert (WA : wft PG A) by (rewrite (spli_wft _ _ _ Hs); auto).
    destruct (spli_decl PG Hok _ _ _ Hs WA) as [_ [I2 _]].
    eapply DS_trans; [exact I2 | exact IH].
  - pose proof (algo_ok _ _ _ H1) as Hok.
    pose proof (algo_wft_l _ _ _ H1) as W1. pose proof (algo_wft_l _ _ _ H2) as W2.
    assert (WA : wft PG A) by (rewrite (splu_wft _ _ _ Hs); auto).
    destruct (splu_decl PG Hok _ _ _ Hs WA) as [_ [_ I3]].
    eapply DS_trans; [exact I3 | apply DS_or; [exact IH1 | exact IH2]].
  - pose proof (algo_ok _ _ _ H) as Hok.
    pose proof (algo_wft_r _ _ _ H) as W1.
    assert (WB : wft PG B) by (rewrite (splu_wft _ _ _ Hs); auto).
    destruct (splu_decl PG Hok _ _ _ Hs WB) as [I1 _].
    eapply DS_trans; [exact IH | exact I1].
  - pose proof (algo_ok _ _ _ H) as Hok.
    pose proof (algo_wft_r _ _ _ H) as W1.
    assert (WB : wft PG B) by (rewrite (splu_wft _ _ _ Hs); auto).
    destruct (splu_decl PG Hok _ _ _ Hs WB) as [_ [I2 _]].
    eapply DS_trans; [exact IH | exact I2].
Qed.

Lemma okenv_binds : forall PG, okenvp PG -> forall i A, binds i A PG ->
  A = t_top \/ exists j, A = t_prim j.
Proof.
  intros PG Hok. induction Hok; intros k A Hb.
  - inversion Hb.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb]; subst; eauto.
  - apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb]; subst; eauto.
Qed.

Lemma algo_prim : forall PG, okenvp PG -> forall i A, binds i A PG -> algo_sub PG (t_prim i) A.
Proof.
  intros PG Hok. induction Hok as [|PG i' Hok IH Hn|PG i' j' Hok IH Hw Hn]; intros k A Hb.
  - inversion Hb.
  - pose proof (okenvp_cons _ _ Hok Hn) as Hok'.
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb]; subst.
    + apply AS_top; [exact Hok' | eapply wft_prim; apply binds_cons_2; reflexivity].
    + assert (k <> i') by (intro; subst; apply Hn; eapply binds_In; eauto).
      destruct (okenv_binds _ Hok _ _ Hb) as [? | [j ?]]; subst.
      * apply AS_top; [exact Hok' | eapply wft_prim; apply binds_cons; exact Hb].
      * apply AS_prim_neq; auto.
  - pose proof (okenvp_sub _ _ _ Hok Hw Hn) as Hok'.
    apply binds_cons_iff in Hb. destruct Hb as [[? ?] | Hb]; subst.
    + apply AS_prim_eq; [exact Hok' | apply AS_refl; auto].
    + assert (k <> i') by (intro; subst; apply Hn; eapply binds_In; eauto).
      destruct (okenv_binds _ Hok _ _ Hb) as [? | [j ?]]; subst.
      * apply AS_top; [exact Hok' | eapply wft_prim; apply binds_cons; exact Hb].
      * apply AS_prim_neq; auto.
Qed.

Lemma distArrU_algo : forall n B, size B = n -> forall PG A1 A2, okenvp PG ->
  wft PG A1 -> wft PG A2 -> wft PG B ->
  algo_sub PG (t_and (t_arrow A1 B) (t_arrow A2 B)) (t_arrow (t_union A1 A2) B).
Proof.
  intro n. induction n as [n IH] using lt_wf_ind.
  intros B Hn PG A1 A2 Hok W1 W2 WB.
  destruct (spli_or_ordi B) as [(B1 & B2 & Hb) | OB].
  - destruct (spli_size _ _ _ Hb). pose proof (proj1 (spli_wft _ _ _ Hb PG) WB) as [WB1 WB2].
    destruct (spli_sub _ _ _ Hb PG Hok WB) as [S1 S2].
    assert (Hx : forall C, wft PG C -> algo_sub PG B C ->
      algo_sub PG (t_and (t_arrow A1 B) (t_arrow A2 B)) (t_and (t_arrow A1 C) (t_arrow A2 C))).
    { intros C WC SC. eapply AS_and; [constructor | | ].
      - eapply AS_andl; [|constructor|]; [auto | apply AS_arrow; auto using AS_refl].
      - eapply AS_andr; [|constructor|]; [auto | apply AS_arrow; auto using AS_refl]. }
    eapply AS_and; [apply SpI_arrow; exact Hb | | ].
    + eapply algo_trans; [apply Hx; [exact WB1 | exact S1] | ].
      eapply IH; [|reflexivity|exact Hok|exact W1|exact W2|exact WB1]. lia.
    + eapply algo_trans; [apply Hx; [exact WB2 | exact S2] | ].
      eapply IH; [|reflexivity|exact Hok|exact W1|exact W2|exact WB2]. lia.
  - eapply AS_and; [apply SpI_arrowUnion; [exact OB | constructor] | | ].
    + eapply AS_andl; [|constructor|apply AS_refl]; auto.
    + eapply AS_andr; [|constructor|apply AS_refl]; auto.
Qed.

Lemma decl2algo : forall PG A B, declarative_subtyping PG A B -> algo_sub PG A B.
Proof.
  intros PG A B H. induction H.
  - apply AS_refl; auto.
  - eapply algo_trans; eauto.
  - apply AS_top; auto.
  - apply AS_bot; auto.
  - apply AS_arrow; auto.
  - eapply AS_and; [constructor | auto | auto].
  - eapply AS_andl; [|constructor|apply AS_refl]; auto.
  - eapply AS_andr; [|constructor|apply AS_refl]; auto.
  - eapply AS_or; [constructor | auto | auto].
  - eapply AS_orl; [|constructor|apply AS_refl]; auto.
  - eapply AS_orr; [|constructor|apply AS_refl]; auto.
  - eapply AS_and; [apply SpI_arrow; constructor | | ].
    + eapply AS_andl; [|constructor|apply AS_refl]; auto.
    + eapply AS_andr; [|constructor|apply AS_refl]; auto.
  - eapply distArrU_algo; eauto.
  - eapply AS_and; [apply SpI_orl; constructor | | ].
    + eapply AS_andl; [|constructor|apply AS_refl]; auto.
    + eapply AS_andr; [|constructor|apply AS_refl]; auto.
  - apply algo_prim; auto.
Qed.

Theorem dsub2asub: forall G A B,
    declarative_subtyping G A B <-> algo_sub G A B.
Proof.
  intros; split; [apply decl2algo | apply algo2decl].
Qed.

Lemma dec_binds : forall PG i, (exists A : typ, binds i A PG) \/ ~ (exists A : typ, binds i A PG).
Proof.
  induction PG as [|[a T] PG IH]; intros i.
  - right. intros [A H]. inversion H.
  - destruct (eq_dec i a) as [E|NE].
    + subst. left. exists T. apply binds_cons_2; reflexivity.
    + destruct (IH i) as [[A H]|H].
      * left. exists A. apply binds_cons; auto.
      * right. intros [A H']. apply binds_cons_iff in H'. destruct H' as [[? ?]|H']; [contradiction|].
        apply H. eauto.
Qed.

Lemma dec_wft : forall PG A, wft PG A \/ ~ wft PG A.
Proof.
  intros PG. induction A.
  - left; constructor.
  - left; constructor.
  - left; constructor.
  - destruct IHA1, IHA2; [left; apply wft_arrow; auto | right; intro Hx; inversion Hx; auto | right; intro Hx; inversion Hx; auto | right; intro Hx; inversion Hx; auto].
  - destruct IHA1, IHA2; [left; apply wft_or; auto | right; intro Hx; inversion Hx; auto | right; intro Hx; inversion Hx; auto | right; intro Hx; inversion Hx; auto].
  - destruct IHA1, IHA2; [left; apply wft_and; auto | right; intro Hx; inversion Hx; auto | right; intro Hx; inversion Hx; auto | right; intro Hx; inversion Hx; auto].
  - left; constructor.
  - destruct (dec_binds PG n) as [[A H]|H].
    + left; eapply wft_prim; eauto.
    + right; intro H'; inversion H'; subst. apply H; eauto.
Qed.

Lemma okenv_cons_inv2 : forall PG x T, okenvp ((x,T)::PG) ->
  okenvp PG /\ x `notin` dom PG /\ (T = t_top \/ exists j, T = t_prim j /\ wft PG (t_prim j)).
Proof.
  intros. inversion H; subst.
  - split; [auto | split; [auto | left; reflexivity]].
  - split; [auto | split; [auto | right; eauto]].
Qed.

Lemma dec_okenv : forall PG, okenvp PG \/ ~ okenvp PG.
Proof.
  induction PG as [|[a T] PG IH].
  - left; constructor.
  - destruct IH as [Hok|Hok]; [|right; intro H; apply Hok; apply (okenv_cons_inv2 _ _ _ H)].
    destruct (dec_binds PG a) as [[A H]|H].
    + right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [Hn _]]. apply Hn. eapply binds_In; eauto.
    + assert (Hn : a `notin` dom PG).
      { intro Hin. apply H. apply binds_In_inv in Hin. exact Hin. }
      destruct T as [| | | | | | | j].
      * right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [_ [E | [? [E _]]]]]; discriminate.
      * left; constructor; auto.
      * right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [_ [E | [? [E _]]]]]; discriminate.
      * right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [_ [E | [? [E _]]]]]; discriminate.
      * right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [_ [E | [? [E _]]]]]; discriminate.
      * right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [_ [E | [? [E _]]]]]; discriminate.
      * right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [_ [E | [? [E _]]]]]; discriminate.
      * destruct (dec_wft PG (t_prim j)) as [W|W].
        { left; eapply okenvp_sub; eauto. }
        { right; intro H'. destruct (okenv_cons_inv2 _ _ _ H') as [_ [_ [E | [? [E W']]]]]; [discriminate|].
          inversion E; subst. contradiction. }
Qed.

Lemma dec_prim : forall PG n1 n2, algo_sub PG (t_prim n1) (t_prim n2) \/ ~ algo_sub PG (t_prim n1) (t_prim n2).
Proof.
  induction PG as [|[i T] PG IH]; intros n1 n2.
  - right. intro H. pose proof (algo_wft_l _ _ _ H) as Hw. inversion Hw; subst. inversion H1.
  - destruct (dec_okenv ((i,T)::PG)) as [Hok | Hno]; [| right; intro H; apply Hno; exact (algo_ok _ _ _ H)].
    destruct (eq_dec n1 n2) as [E | NE].
    + subst. destruct (dec_wft ((i,T)::PG) (t_prim n2)) as [W|W].
      * left; apply AS_refl; auto.
      * right; intro H; apply W; eauto.
    + destruct (eq_dec i n1) as [Ei | Ni].
      * subst. destruct T as [| | | | | | | j]; try (right; intro H; inversion H; subst; try nosplit; congruence).
        destruct (IH j n2) as [D|D].
        { left; apply AS_prim_eq; auto. }
        { right; intro H; inversion H; subst; try nosplit; try congruence; contradiction. }
      * destruct (IH n1 n2) as [D|D].
        { left; apply AS_prim_neq; auto. }
        { right; intro H; inversion H; subst; try nosplit; try congruence; contradiction. }
Qed.

Lemma ordi_arrow_inv : forall A B, ordi (t_arrow A B) -> ordu A /\ ordi B.
Proof. intros A B H. inversion H; auto. Qed.

Lemma arrow_atom_inv : forall PG A1 A2 B1 B2, algo_sub PG (t_arrow A1 A2) (t_arrow B1 B2) ->
  ordu A1 -> ordi A2 -> ordu B1 -> ordi B2 ->
  algo_sub PG B1 A1 /\ algo_sub PG A2 B2.
Proof.
  intros PG A1 A2 B1 B2 H O1 O2 O3 O4.
  pose proof (algo_wf _ _ _ H) as [Hok [Wa Wb]].
  rewrite wft_arrow_iff in Wa, Wb. destruct Wa, Wb.
  destruct (atom_inv _ _ _ H (OU_arrow _ _) (OI_arrow _ _ O1 O2) (OU_arrow _ _) (OI_arrow _ _ O3 O4))
    as [E | [E | [E | [E | E]]]]; try congruence.
  - inversion E; subst. split; apply AS_refl; auto.
  - destruct E as (? & ? & E1 & E2). congruence.
  - destruct E as (C1 & C2 & D1 & D2 & E1 & E2 & E3 & E4). inversion E1; inversion E2; subst. auto.
Qed.

Lemma dec_aux : forall n PG A B, size A + size B = n -> algo_sub PG A B \/ ~ algo_sub PG A B.
Proof.
  intro n. induction n as [n IH] using lt_wf_ind. intros PG A B Hn.
  destruct (dec_okenv PG) as [Hok | Hok]; [|right; intro H; apply Hok; eauto].
  destruct (dec_wft PG A) as [Wa|Wa]; [|right; intro H; apply Wa; eauto].
  destruct (dec_wft PG B) as [Wb|Wb]; [|right; intro H; apply Wb; eauto].
  destruct (splu_or_ordu A) as [(A1 & A2 & Hu) | OA].
  { destruct (splu_size _ _ _ Hu).
    destruct (IH (size A1 + size B) ltac:(lia) PG A1 B eq_refl) as [D1|D1].
    - destruct (IH (size A2 + size B) ltac:(lia) PG A2 B eq_refl) as [D2|D2].
      + left. eapply AS_or; eassumption.
      + right. intro Hx. destruct (splu_inv _ _ _ Hx _ _ Hu). contradiction.
    - right. intro Hx. destruct (splu_inv _ _ _ Hx _ _ Hu). contradiction. }
  destruct (spli_or_ordi B) as [(B1 & B2 & Hb) | OBi].
  { destruct (spli_size _ _ _ Hb).
    destruct (IH (size A + size B1) ltac:(lia) PG A B1 eq_refl) as [D1|D1].
    - destruct (IH (size A + size B2) ltac:(lia) PG A B2 eq_refl) as [D2|D2].
      + left. eapply AS_and; eassumption.
      + right. intro Hx. destruct (spli_inv _ _ _ Hx _ _ Hb). contradiction.
    - right. intro Hx. destruct (spli_inv _ _ _ Hx _ _ Hb). contradiction. }
  destruct (splu_or_ordu B) as [(B1 & B2 & Hb) | OBu].
  { destruct (splu_size _ _ _ Hb). pose proof (proj1 (splu_wft _ _ _ Hb PG) Wb) as [W1 W2].
    destruct (IH (size A + size B1) ltac:(lia) PG A B1 eq_refl) as [D1|D1].
    - left. eapply AS_orl; [exact W2 | exact Hb | exact D1].
    - destruct (IH (size A + size B2) ltac:(lia) PG A B2 eq_refl) as [D2|D2].
      + left. eapply AS_orr; [exact W1 | exact Hb | exact D2].
      + right. intro Hx. destruct (prime_u _ _ _ Hx OA _ _ Hb); contradiction. }
  destruct (spli_or_ordi A) as [(A1 & A2 & Ha) | OAi].
  { destruct (spli_size _ _ _ Ha). pose proof (proj1 (spli_wft _ _ _ Ha PG) Wa) as [W1 W2].
    destruct (IH (size A1 + size B) ltac:(lia) PG A1 B eq_refl) as [D1|D1].
    - left. eapply AS_andl; [exact W2 | exact Ha | exact D1].
    - destruct (IH (size A2 + size B) ltac:(lia) PG A2 B eq_refl) as [D2|D2].
      + left. eapply AS_andr; [exact W1 | exact Ha | exact D2].
      + right. intro Hx. destruct (prime_i _ _ _ Hx OBi _ _ Ha); contradiction. }
  (* atomic *)
  destruct A as [| | | A1 A2 | | | | n1]; destruct B as [| | | B1 B2 | | | | n2];
    try (exfalso; inversion OA; fail);
    try (exfalso; inversion OAi; fail);
    try (exfalso; inversion OBu; fail);
    try (exfalso; inversion OBi; fail);
    try (left; apply AS_top; auto; fail);
    try (left; apply AS_bot; auto; fail);
    try (left; apply AS_refl; auto; fail);
    try (right; intro H; solve [destruct (atom_inv _ _ _ H OA OAi OBu OBi) as [E | [E | [E | [E | E]]]];
      try congruence;
      try (destruct E as (? & ? & E1 & E2); congruence);
      try (destruct E as (? & ? & ? & ? & E1 & E2 & E3 & E4); congruence)]).
  - destruct (ordi_arrow_inv _ _ OAi) as [P1 P2]. destruct (ordi_arrow_inv _ _ OBi) as [P3 P4].
    destruct (IH (size B1 + size A1) ltac:(simpl in Hn; lia) PG B1 A1 eq_refl) as [D1|D1].
    + destruct (IH (size A2 + size B2) ltac:(simpl in Hn; lia) PG A2 B2 eq_refl) as [D2|D2].
      * left. apply AS_arrow; assumption.
      * right. intro H. apply D2. exact (proj2 (arrow_atom_inv _ _ _ _ _ H P1 P2 P3 P4)).
    + right. intro H. apply D1. exact (proj1 (arrow_atom_inv _ _ _ _ _ H P1 P2 P3 P4)).
  - apply dec_prim.
Qed.

Theorem decidability : forall G A B,
    algo_sub G A B \/ not (algo_sub G A B).
Proof.
  intros. eapply dec_aux; reflexivity.
Qed.
