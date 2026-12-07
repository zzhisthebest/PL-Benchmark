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


(* ===================== Basic facts ===================== *)

#[local] Hint Constructors wft ordu ordi spli splu : core.

Fixpoint tsize (A:typ) : nat :=
  match A with
  | t_arrow A B => 1 + tsize A + tsize B
  | t_union A B => 1 + tsize A + tsize B
  | t_and A B => 1 + tsize A + tsize B
  | _ => 1
  end.

Lemma tsize_pos : forall A, 1 <= tsize A.
Proof. destruct A; simpl; lia. Qed.

Lemma splu_size : forall A A1 A2, splu A A1 A2 -> tsize A1 < tsize A /\ tsize A2 < tsize A.
Proof. intros A A1 A2 H; induction H; simpl in *; lia. Qed.

Lemma spli_size : forall A A1 A2, spli A A1 A2 -> tsize A1 < tsize A /\ tsize A2 < tsize A.
Proof. intros A A1 A2 H; induction H; simpl in *;
  try match goal with H: splu _ _ _ |- _ => apply splu_size in H end; lia. Qed.

Lemma ordu_or_splu : forall A, ordu A \/ exists A1 A2, splu A A1 A2.
Proof.
  induction A; try solve [left; constructor].
  - right; eauto.
  - destruct IHA1 as [H1|[? [? H1]]].
    + destruct IHA2 as [H2|[? [? H2]]].
      * left; constructor; auto.
      * right; eauto.
    + right; eauto.
Qed.

Lemma ordi_or_spli : forall A, ordi A \/ exists A1 A2, spli A A1 A2.
Proof.
  induction A; try solve [left; constructor].
  - destruct IHA2 as [H2|[? [? H2]]].
    + destruct (ordu_or_splu A1) as [H1|[? [? H1]]].
      * left; constructor; auto.
      * right; eauto.
    + right; eauto.
  - destruct IHA1 as [H1|[? [? H1]]].
    + destruct IHA2 as [H2|[? [? H2]]].
      * left; constructor; auto.
      * right; eauto.
    + right; eauto.
  - right; eauto.
Qed.

Lemma ordu_splu_false : forall A A1 A2, splu A A1 A2 -> ordu A -> False.
Proof. intros A A1 A2 H; induction H; intros Ho; inversion Ho; subst; auto. Qed.

Lemma ordi_spli_false : forall A A1 A2, spli A A1 A2 -> ordi A -> False.
Proof. intros A A1 A2 H; induction H; intros Ho; inversion Ho; subst; eauto using ordu_splu_false. Qed.

Lemma splu_unique : forall A A1 A2 B1 B2, splu A A1 A2 -> splu A B1 B2 -> A1 = B1 /\ A2 = B2.
Proof.
  intros A A1 A2 B1 B2 H; generalize dependent B2; generalize dependent B1.
  induction H; intros C1 C2 H'; inversion H'; subst; auto;
  try solve [exfalso; eauto using ordu_splu_false];
  match goal with IH: forall _ _, splu ?X _ _ -> _, H: splu ?X _ _ |- _ =>
    destruct (IH _ _ H); subst; auto end.
Qed.

Lemma spli_unique : forall A A1 A2 B1 B2, spli A A1 A2 -> spli A B1 B2 -> A1 = B1 /\ A2 = B2.
Proof.
  intros A A1 A2 B1 B2 H; generalize dependent B2; generalize dependent B1.
  induction H; intros C1 C2 H'; inversion H'; subst; auto;
  try solve [exfalso; eauto using ordi_spli_false];
  match goal with
  | IH: forall _ _, spli ?X _ _ -> _, H: spli ?X _ _ |- _ =>
    destruct (IH _ _ H); subst; auto
  | H1: splu ?X _ _, H: splu ?X _ _ |- _ =>
    destruct (splu_unique _ _ _ _ _ H1 H); subst; auto
  end.
Qed.

Lemma ordu_spli : forall A A1 A2, spli A A1 A2 -> ordu A -> ordu A1 /\ ordu A2.
Proof. intros A A1 A2 H Ho; inversion H; subst; inversion Ho; subst; split; auto. Qed.

Lemma ordi_splu : forall A A1 A2, splu A A1 A2 -> ordi A -> ordi A1 /\ ordi A2.
Proof. intros A A1 A2 H Ho; inversion H; subst; inversion Ho; subst; split; auto. Qed.

(* ===================== Well-formedness ===================== *)

Lemma wft_weaken : forall PG x A, wft PG A -> wft (x :: PG) A.
Proof.
  intros PG x A H; induction H; eauto.
  destruct x. eapply wft_prim with (A:=A). simpl. right. auto.
Qed.

Lemma splu_wft : forall PG A A1 A2, splu A A1 A2 -> wft PG A -> wft PG A1 /\ wft PG A2.
Proof.
  intros PG A A1 A2 H; induction H; intros Hw; inversion Hw; subst;
  split; intuition eauto.
Qed.

Ltac inv_wft :=
  repeat match goal with
  | H: wft _ (t_and _ _) |- _ => inversion H; subst; clear H
  | H: wft _ (t_union _ _) |- _ => inversion H; subst; clear H
  | H: wft _ (t_arrow _ _) |- _ => inversion H; subst; clear H
  end.

Lemma splu_wft_rev : forall PG A A1 A2, splu A A1 A2 -> wft PG A1 -> wft PG A2 -> wft PG A.
Proof.
  intros PG A A1 A2 H; induction H; intros Hw1 Hw2; inv_wft; auto.
Qed.

Lemma spli_wft : forall PG A A1 A2, spli A A1 A2 -> wft PG A -> wft PG A1 /\ wft PG A2.
Proof.
  intros PG A A1 A2 H; induction H; intros Hw; inversion Hw; subst;
  try match goal with H: splu _ _ _, Hw: wft _ _ |- _ => destruct (splu_wft _ _ _ _ H Hw) end;
  split; intuition eauto.
Qed.

Lemma spli_wft_rev : forall PG A A1 A2, spli A A1 A2 -> wft PG A1 -> wft PG A2 -> wft PG A.
Proof.
  intros PG A A1 A2 H; induction H; intros Hw1 Hw2; inv_wft; eauto using splu_wft_rev.
Qed.

Lemma okenvp_binds : forall PG i A, okenvp PG -> binds i A PG ->
  A = t_top \/ (exists j, A = t_prim j /\ wft PG (t_prim j)).
Proof.
  intros PG i A H; induction H; intros Hb.
  - inversion Hb.
  - apply binds_cons_1 in Hb. destruct Hb as [[? ?]|Hb]; subst; auto.
    destruct (IHokenvp Hb) as [?|[j [? ?]]]; subst; auto.
    right; exists j; split; auto using wft_weaken.
  - apply binds_cons_1 in Hb. destruct Hb as [[? ?]|Hb]; subst; auto.
    + right; exists j; split; auto using wft_weaken.
    + destruct (IHokenvp Hb) as [?|[j' [? ?]]]; subst; auto.
      right; exists j'; split; auto using wft_weaken.
Qed.

Lemma okenvp_binds_wft : forall PG i A, okenvp PG -> binds i A PG -> wft PG A.
Proof.
  intros PG i A H Hb. destruct (okenvp_binds _ _ _ H Hb) as [?|[j [? ?]]]; subst; auto.
Qed.

Lemma okenvp_cons_inv : forall PG i X, okenvp ((i, X) :: PG) -> okenvp PG /\ i `notin` dom PG.
Proof. intros PG i X H; inversion H; subst; auto. Qed.

Lemma algo_reg : forall PG A B, algo_sub PG A B -> okenvp PG /\ wft PG A /\ wft PG B.
Proof.
  intros PG A B H; induction H; intuition eauto using wft_weaken, spli_wft_rev, splu_wft_rev.
Qed.

Lemma algo_okenvp : forall PG A B, algo_sub PG A B -> okenvp PG.
Proof. intros; edestruct algo_reg; eauto. Qed.
Lemma algo_wft_l : forall PG A B, algo_sub PG A B -> wft PG A.
Proof. intros; edestruct algo_reg as [? [? ?]]; eauto. Qed.
Lemma algo_wft_r : forall PG A B, algo_sub PG A B -> wft PG B.
Proof. intros; edestruct algo_reg as [? [? ?]]; eauto. Qed.
Lemma spli_wft1 : forall PG A A1 A2, spli A A1 A2 -> wft PG A -> wft PG A1.
Proof. intros; edestruct spli_wft; eauto. Qed.
Lemma spli_wft2 : forall PG A A1 A2, spli A A1 A2 -> wft PG A -> wft PG A2.
Proof. intros; edestruct spli_wft; eauto. Qed.
Lemma splu_wft1 : forall PG A A1 A2, splu A A1 A2 -> wft PG A -> wft PG A1.
Proof. intros; edestruct splu_wft; eauto. Qed.
Lemma splu_wft2 : forall PG A A1 A2, splu A A1 A2 -> wft PG A -> wft PG A2.
Proof. intros; edestruct splu_wft; eauto. Qed.


(* ===================== Algorithmic subtyping: inversion ===================== *)

Lemma wft_and_inv : forall PG A B, wft PG (t_and A B) -> wft PG A /\ wft PG B.
Proof. intros PG A B H; inversion H; auto. Qed.
Lemma wft_union_inv : forall PG A B, wft PG (t_union A B) -> wft PG A /\ wft PG B.
Proof. intros PG A B H; inversion H; auto. Qed.
Lemma wft_arrow_inv : forall PG A B, wft PG (t_arrow A B) -> wft PG A /\ wft PG B.
Proof. intros PG A B H; inversion H; auto. Qed.

Ltac add_hyp P pf := lazymatch goal with _ : P |- _ => fail | _ => pose proof pf end.

Ltac regs := repeat match goal with
  | H: algo_sub ?G ?A ?B |- _ => add_hyp (wft G A) (algo_wft_l _ _ _ H)
  | H: algo_sub ?G ?A ?B |- _ => add_hyp (wft G B) (algo_wft_r _ _ _ H)
  | H: algo_sub ?G ?A ?B |- _ => add_hyp (okenvp G) (algo_okenvp _ _ _ H)
  | H: spli ?A ?A1 ?A2, W: wft ?G ?A |- _ => add_hyp (wft G A1) (spli_wft1 _ _ _ _ H W)
  | H: spli ?A ?A1 ?A2, W: wft ?G ?A |- _ => add_hyp (wft G A2) (spli_wft2 _ _ _ _ H W)
  | H: splu ?A ?A1 ?A2, W: wft ?G ?A |- _ => add_hyp (wft G A1) (splu_wft1 _ _ _ _ H W)
  | H: splu ?A ?A1 ?A2, W: wft ?G ?A |- _ => add_hyp (wft G A2) (splu_wft2 _ _ _ _ H W)
  | W: wft ?G (t_and ?A ?B) |- _ => add_hyp (wft G A) (proj1 (wft_and_inv _ _ _ W))
  | W: wft ?G (t_and ?A ?B) |- _ => add_hyp (wft G B) (proj2 (wft_and_inv _ _ _ W))
  | W: wft ?G (t_union ?A ?B) |- _ => add_hyp (wft G A) (proj1 (wft_union_inv _ _ _ W))
  | W: wft ?G (t_union ?A ?B) |- _ => add_hyp (wft G B) (proj2 (wft_union_inv _ _ _ W))
  | W: wft ?G (t_arrow ?A ?B) |- _ => add_hyp (wft G A) (proj1 (wft_arrow_inv _ _ _ W))
  | W: wft ?G (t_arrow ?A ?B) |- _ => add_hyp (wft G B) (proj2 (wft_arrow_inv _ _ _ W))
  end.

Lemma asub_andl : forall PG A B A1 A2, spli A A1 A2 -> algo_sub PG A1 B -> wft PG A2 -> algo_sub PG A B.
Proof. intros; eapply AS_andl; eauto. Qed.
Lemma asub_andr : forall PG A B A1 A2, spli A A1 A2 -> algo_sub PG A2 B -> wft PG A1 -> algo_sub PG A B.
Proof. intros; eapply AS_andr; eauto. Qed.
Lemma asub_orl : forall PG A B B1 B2, splu B B1 B2 -> algo_sub PG A B1 -> wft PG B2 -> algo_sub PG A B.
Proof. intros; eapply AS_orl; eauto. Qed.
Lemma asub_orr : forall PG A B B1 B2, splu B B1 B2 -> algo_sub PG A B2 -> wft PG B1 -> algo_sub PG A B.
Proof. intros; eapply AS_orr; eauto. Qed.

#[local] Hint Resolve asub_andl asub_andr asub_orl asub_orr AS_and AS_or AS_arrow AS_top AS_bot AS_refl : asub.

Ltac inst_ih :=
  repeat match goal with
  | IH: forall _ _, spli ?X _ _ -> _ , Hs: spli ?X ?a ?b |- _ =>
      let h := fresh "IHi" in pose proof (IH _ _ Hs) as h; clear IH
  | IH: forall _ _, splu ?X _ _ -> _ , Hs: splu ?X ?a ?b |- _ =>
      let h := fresh "IHu" in pose proof (IH _ _ Hs) as h; clear IH
  | IH: forall _ _, splu (t_union ?P ?Q) _ _ -> _ |- _ =>
      let h := fresh "IHu" in pose proof (IH _ _ (SpU_or P Q)) as h; clear IH
  | IH: forall _ _, spli (t_and ?P ?Q) _ _ -> _ |- _ =>
      let h := fresh "IHi" in pose proof (IH _ _ (SpI_and P Q)) as h; clear IH
  end.

Ltac uniq := match goal with
  | H1: spli ?X ?a ?b, H2: spli ?X ?c ?d |- _ =>
      assert_fails (constr_eq a c; constr_eq b d); destruct (spli_unique _ _ _ _ _ H1 H2); subst
  | H1: splu ?X ?a ?b, H2: splu ?X ?c ?d |- _ =>
      assert_fails (constr_eq a c; constr_eq b d); destruct (splu_unique _ _ _ _ _ H1 H2); subst
  end.

Ltac destr := repeat match goal with H: _ /\ _ |- _ => destruct H end.

Ltac fin := inst_ih; destr; regs; try split; eauto with asub.

Lemma algo_spli_l : forall PG A A1 A2, spli A A1 A2 -> okenvp PG -> wft PG A ->
  algo_sub PG A A1 /\ algo_sub PG A A2.
Proof. intros; regs; split; eauto with asub. Qed.

Lemma algo_splu_r : forall PG A A1 A2, splu A A1 A2 -> okenvp PG -> wft PG A ->
  algo_sub PG A1 A /\ algo_sub PG A2 A.
Proof. intros; regs; split; eauto with asub. Qed.

Lemma algo_split_inv : forall PG A B, algo_sub PG A B ->
  (forall B1 B2, spli B B1 B2 -> algo_sub PG A B1 /\ algo_sub PG A B2) /\
  (forall A1 A2, splu A A1 A2 -> algo_sub PG A1 B /\ algo_sub PG A2 B).
Proof.
  intros PG A B H. induction H; destr; split; intros X Y Hs; try solve [inversion Hs].
  - apply algo_spli_l; auto.
  - apply algo_splu_r; auto.
  - regs; split; auto with asub.
  - regs; split; auto with asub.
  - inversion Hs; subst; fin.
  - uniq; split; auto.
  - fin.
  - fin.
  - inversion Hs; subst; match goal with H1: spli _ _ _ |- _ => inversion H1; subst end; fin.
  - fin.
  - inversion Hs; subst; match goal with H1: spli _ _ _ |- _ => inversion H1; subst end; fin.
  - fin.
  - uniq; split; auto.
  - inversion H0; subst; inversion Hs; subst; fin.
  - fin.
  - inversion H0; subst; inversion Hs; subst; fin.
  - fin.
Qed.

Lemma ordu_and_inv : forall A B, ordu (t_and A B) -> ordu A /\ ordu B.
Proof. intros A B H; inversion H; auto. Qed.
Lemma ordi_arrow_inv : forall A B, ordi (t_arrow A B) -> ordu A /\ ordi B.
Proof. intros A B H; inversion H; auto. Qed.
Lemma ordi_union_inv : forall A B, ordi (t_union A B) -> ordi A /\ ordi B.
Proof. intros A B H; inversion H; auto. Qed.

Ltac ords := repeat match goal with
  | H: spli ?A ?A1 ?A2, W: ordu ?A |- _ => add_hyp (ordu A1) (proj1 (ordu_spli _ _ _ H W))
  | H: spli ?A ?A1 ?A2, W: ordu ?A |- _ => add_hyp (ordu A2) (proj2 (ordu_spli _ _ _ H W))
  | H: splu ?A ?A1 ?A2, W: ordi ?A |- _ => add_hyp (ordi A1) (proj1 (ordi_splu _ _ _ H W))
  | H: splu ?A ?A1 ?A2, W: ordi ?A |- _ => add_hyp (ordi A2) (proj2 (ordi_splu _ _ _ H W))
  | W: ordu (t_and ?A ?B) |- _ => add_hyp (ordu A) (proj1 (ordu_and_inv _ _ W))
  | W: ordu (t_and ?A ?B) |- _ => add_hyp (ordu B) (proj2 (ordu_and_inv _ _ W))
  | W: ordi (t_arrow ?A ?B) |- _ => add_hyp (ordu A) (proj1 (ordi_arrow_inv _ _ W))
  | W: ordi (t_arrow ?A ?B) |- _ => add_hyp (ordi B) (proj2 (ordi_arrow_inv _ _ W))
  | W: ordi (t_union ?A ?B) |- _ => add_hyp (ordi A) (proj1 (ordi_union_inv _ _ W))
  | W: ordi (t_union ?A ?B) |- _ => add_hyp (ordi B) (proj2 (ordi_union_inv _ _ W))
  end.

Ltac spec_ord := repeat match goal with
  | IH: ordu ?X -> _, W: ordu ?X |- _ => specialize (IH W)
  | IH: ordi ?X -> _, W: ordi ?X |- _ => specialize (IH W)
  | IH: ordu ?X -> _ |- _ => clear IH
  | IH: ordi ?X -> _ |- _ => clear IH
  end.

Ltac contra := exfalso; match goal with
  | H: splu ?A _ _, W: ordu ?A |- _ => exact (ordu_splu_false _ _ _ H W)
  | H: spli ?A _ _, W: ordi ?A |- _ => exact (ordi_spli_false _ _ _ H W)
  end.

Ltac fin2 := ords; spec_ord; inst_ih; regs;
  repeat match goal with H: _ \/ _ |- _ => destruct H end;
  first [left; solve [eauto with asub] | right; solve [eauto with asub]].

Lemma algo_ord_inv : forall PG A B, algo_sub PG A B ->
  (ordu A -> forall B1 B2, splu B B1 B2 -> algo_sub PG A B1 \/ algo_sub PG A B2) /\
  (ordi B -> forall A1 A2, spli A A1 A2 -> algo_sub PG A1 B \/ algo_sub PG A2 B).
Proof.
  intros PG A B H. induction H; destr; split; intros Ho X Y Hs; try solve [inversion Hs]; try contra.
  - regs; left; auto with asub.
  - regs; left; auto with asub.
  - inversion Hs; subst; fin2.
  - inversion H; subst; inversion Hs; subst; fin2.
  - fin2.
  - uniq; left; auto.
  - fin2.
  - uniq; right; auto.
  - inversion H; subst; inversion Hs; subst; fin2.
  - uniq; left; auto.
  - fin2.
  - uniq; right; auto.
  - fin2.
Qed.

(* ===================== Transitivity ===================== *)

Ltac sizes := repeat match goal with
  | H: spli ?A ?A1 ?A2 |- _ => add_hyp (tsize A1 < tsize A /\ tsize A2 < tsize A) (spli_size _ _ _ H)
  | H: splu ?A ?A1 ?A2 |- _ => add_hyp (tsize A1 < tsize A /\ tsize A2 < tsize A) (splu_size _ _ _ H)
  end; destr; cbn [tsize] in *.

Lemma wft_prim_dom : forall PG i, wft PG (t_prim i) -> i `in` dom PG.
Proof. intros PG i H; inversion H; subst; eauto using binds_In. Qed.

Lemma algo_prim_inv : forall PG n1 n2, algo_sub PG (t_prim n1) (t_prim n2) ->
  (n1 = n2 /\ okenvp PG /\ wft PG (t_prim n1)) \/
  (exists i X PG', PG = (i, X) :: PG' /\ i <> n1 /\ okenvp PG /\ algo_sub PG' (t_prim n1) (t_prim n2)) \/
  (exists j PG', PG = (n1, t_prim j) :: PG' /\ okenvp PG /\ algo_sub PG' (t_prim j) (t_prim n2)).
Proof.
  intros PG n1 n2 H; inversion H; subst;
  try solve [match goal with H: spli _ _ _ |- _ => inversion H end
            | match goal with H: splu _ _ _ |- _ => inversion H end].
  - left; auto.
  - right; left; eauto 10.
  - right; right; eauto 10.
Qed.

Lemma prim_trans : forall PG n0 n1 n2, algo_sub PG (t_prim n0) (t_prim n1) ->
  algo_sub PG (t_prim n1) (t_prim n2) -> algo_sub PG (t_prim n0) (t_prim n2).
Proof.
  induction PG as [|[i X] PG IH]; intros n0 n1 n2 H1 H2;
  apply algo_prim_inv in H1; apply algo_prim_inv in H2.
  - destruct H1 as [[? [? ?]]|[[? [? [? [? ?]]]]|[? [? [? ?]]]]]; try discriminate; subst.
    destruct H2 as [[? [? ?]]|[[? [? [? [? ?]]]]|[? [? [? ?]]]]]; try discriminate; subst.
    apply AS_refl; auto.
  - destruct H1 as [[? [? ?]]|[[i1 [X1 [PG1 [E1 [N1 [Ok1 S1]]]]]]|[j1 [PG1 [E1 [Ok1 S1]]]]]];
    destruct H2 as [[? [? ?]]|[[i2 [X2 [PG2 [E2 [N2 [Ok2 S2]]]]]]|[j2 [PG2 [E2 [Ok2 S2]]]]]];
    subst; try (inversion E1; subst); try (inversion E2; subst);
    try solve [apply AS_refl; auto | eauto using AS_prim_neq, AS_prim_eq | eauto].
    apply okenvp_cons_inv in Ok1 as [_ Hn]. apply algo_wft_r, wft_prim_dom in S1. contradiction.
Qed.

Lemma prim_left : forall PG n0 n C, algo_sub PG (t_prim n0) (t_prim n) ->
  algo_sub PG (t_prim n) C -> algo_sub PG (t_prim n0) C.
Proof.
  intros PG n0 n C H1 H2. remember (t_prim n) as B eqn:EB.
  induction H2; subst; try discriminate;
  try solve [match goal with H: spli (t_prim _) _ _ |- _ => inversion H end
            | match goal with H: splu (t_prim _) _ _ |- _ => inversion H end].
  - auto.
  - eapply prim_trans; eauto using AS_prim_neq.
  - eapply prim_trans; eauto using AS_prim_eq.
  - apply AS_top; regs; auto.
  - eapply AS_and; eauto.
  - eapply asub_orl; eauto.
  - eapply asub_orr; eauto.
Qed.

Lemma mid_prim : forall PG A n C, algo_sub PG A (t_prim n) ->
  algo_sub PG (t_prim n) C -> algo_sub PG A C.
Proof.
  intros PG A n C H1 H2. remember (t_prim n) as B eqn:EB.
  induction H1; subst; try discriminate;
  try solve [match goal with H: spli (t_prim _) _ _ |- _ => inversion H end
            | match goal with H: splu (t_prim _) _ _ |- _ => inversion H end].
  - auto.
  - eapply prim_left; eauto using AS_prim_neq.
  - eapply prim_left; eauto using AS_prim_eq.
  - apply AS_bot; regs; auto.
  - eapply asub_andl; eauto.
  - eapply asub_andr; eauto.
  - eapply AS_or; eauto.
Qed.

Lemma mid_bot : forall PG A C, algo_sub PG A t_bot -> wft PG C -> algo_sub PG A C.
Proof.
  intros PG A C H1 HC. remember t_bot as B eqn:EB.
  induction H1; subst; try discriminate;
  try solve [match goal with H: spli t_bot _ _ |- _ => inversion H end
            | match goal with H: splu t_bot _ _ |- _ => inversion H end].
  - apply AS_bot; auto.
  - apply AS_bot; auto.
  - eapply asub_andl; eauto.
  - eapply asub_andr; eauto.
  - eapply AS_or; eauto.
Qed.

Lemma trans_aux : forall n B, tsize B < n -> forall m PG A C, tsize A + tsize C < m ->
  algo_sub PG A B -> algo_sub PG B C -> algo_sub PG A C.
Proof.
  induction n as [|n IHn]; intros B HB; [lia|].
  assert (IHn' : forall PG A' B' C', tsize B' < n -> algo_sub PG A' B' -> algo_sub PG B' C' -> algo_sub PG A' C')
    by (intros; eapply IHn with (m := S (tsize A' + tsize C')); eauto).
  clear IHn.
  induction m as [|m IHm]; intros PG A C Hm H1 H2; [lia|].
  destruct (ordi_or_spli C) as [HoC|[C1 [C2 HsC]]].
  2: { destruct (proj1 (algo_split_inv _ _ _ H2) _ _ HsC). sizes.
       eapply AS_and; eauto; eapply IHm; eauto; cbn [tsize] in *; lia. }
  destruct (ordu_or_splu A) as [HoA|[A1 [A2 HsA]]].
  2: { destruct (proj2 (algo_split_inv _ _ _ H1) _ _ HsA). sizes.
       eapply AS_or; eauto; eapply IHm; eauto; cbn [tsize] in *; lia. }
  destruct (ordu_or_splu B) as [HoB|[B1 [B2 HsB]]].
  2: { destruct (proj2 (algo_split_inv _ _ _ H2) _ _ HsB). sizes.
       destruct (proj1 (algo_ord_inv _ _ _ H1) HoA _ _ HsB); [eapply (IHn' _ _ B1)|eapply (IHn' _ _ B2)]; eauto; cbn [tsize] in *; lia. }
  destruct (ordi_or_spli B) as [HiB|[B1 [B2 HsB]]].
  2: { destruct (proj1 (algo_split_inv _ _ _ H1) _ _ HsB). sizes.
       destruct (proj2 (algo_ord_inv _ _ _ H2) HoC _ _ HsB); [eapply (IHn' _ _ B1)|eapply (IHn' _ _ B2)]; eauto; cbn [tsize] in *; lia. }
  inversion H2; subst; try contra.
  - auto.
  - eapply mid_prim; eauto.
  - eapply mid_prim; eauto.
  - apply AS_top; regs; auto.
  - eapply mid_bot; eauto.
  - inversion H1; subst; try contra;
    try solve [match goal with H: splu (t_arrow _ _) _ _ |- _ => inversion H end].
    + auto.
    + apply AS_bot; regs; auto.
    + cbn [tsize] in *. apply AS_arrow; [eapply (IHn' _ _ A1)|eapply (IHn' _ _ A2)]; eauto; cbn [tsize] in *; lia.
    + sizes. eapply asub_andl; [eassumption| |regs; eassumption]; eapply IHm; [|eassumption|eassumption]; cbn [tsize] in *; lia.
    + sizes. eapply asub_andr; [eassumption| |regs; eassumption]; eapply IHm; [|eassumption|eassumption]; cbn [tsize] in *; lia.
  - sizes. eapply asub_orl; [eassumption| |regs; eassumption]; eapply IHm; [|eassumption|eassumption]; cbn [tsize] in *; lia.
  - sizes. eapply asub_orr; [eassumption| |regs; eassumption]; eapply IHm; [|eassumption|eassumption]; cbn [tsize] in *; lia.
Qed.

Lemma algo_trans : forall PG A B C, algo_sub PG A B -> algo_sub PG B C -> algo_sub PG A C.
Proof. intros. eapply (trans_aux (S (tsize B)) B) with (m := S (tsize A + tsize C)); eauto. Qed.

(* ===================== Declarative subtyping: derived rules ===================== *)

Notation D := declarative_subtyping.

Lemma dsub_reg : forall PG A B, D PG A B -> okenvp PG /\ wft PG A /\ wft PG B.
Proof.
  intros PG A B H; induction H; destr; repeat split; eauto using okenvp_binds_wft.
Qed.

Ltac dregs := repeat match goal with
  | H: D ?G ?A ?B |- _ => add_hyp (wft G A) (proj1 (proj2 (dsub_reg _ _ _ H)))
  | H: D ?G ?A ?B |- _ => add_hyp (wft G B) (proj2 (proj2 (dsub_reg _ _ _ H)))
  | H: D ?G ?A ?B |- _ => add_hyp (okenvp G) (proj1 (dsub_reg _ _ _ H))
  end; regs.

Lemma dsub_weaken : forall PG x A B, D PG A B -> okenvp (x :: PG) -> D (x :: PG) A B.
Proof.
  intros PG x A B H Ok; induction H; eauto using declarative_subtyping, wft_weaken.
  apply DS_prim; auto. unfold binds in *. simpl. auto.
Qed.

Lemma d_or_comm : forall PG A B, okenvp PG -> wft PG A -> wft PG B -> D PG (t_union A B) (t_union B A).
Proof. intros. apply DS_or; [apply DS_orr | apply DS_orl]; auto. Qed.

Lemma d_and_comm : forall PG A B, okenvp PG -> wft PG A -> wft PG B -> D PG (t_and A B) (t_and B A).
Proof. intros. apply DS_and; [apply DS_andr | apply DS_andl]; auto. Qed.

Lemma d_and_mono : forall PG A A' B B', D PG A A' -> D PG B B' -> D PG (t_and A B) (t_and A' B').
Proof.
  intros. dregs. apply DS_and.
  - eapply DS_trans; [apply DS_andl|]; eauto.
  - eapply DS_trans; [apply DS_andr|]; eauto.
Qed.

Lemma d_or_mono : forall PG A A' B B', D PG A A' -> D PG B B' -> D PG (t_union A B) (t_union A' B').
Proof.
  intros. dregs. apply DS_or.
  - eapply DS_trans; [|apply DS_orl]; eauto.
  - eapply DS_trans; [|apply DS_orr]; eauto.
Qed.

Lemma d_dist_l : forall PG X Y Z, okenvp PG -> wft PG X -> wft PG Y -> wft PG Z ->
  D PG (t_and (t_union Y Z) X) (t_union (t_and Y X) (t_and Z X)).
Proof.
  intros. eapply DS_trans; [|apply DS_distOr; auto].
  apply DS_and.
  - eapply DS_trans; [|apply d_or_comm; auto].
    eapply DS_trans; [|apply DS_distOr; auto].
    apply d_and_mono; [apply d_or_comm | apply DS_orl]; auto.
  - eapply DS_trans; [apply DS_andr; auto|]. apply DS_orl; auto.
Qed.

Lemma d_dist_r : forall PG X Y Z, okenvp PG -> wft PG X -> wft PG Y -> wft PG Z ->
  D PG (t_and X (t_union Y Z)) (t_union (t_and X Y) (t_and X Z)).
Proof.
  intros. eapply DS_trans; [apply d_and_comm; auto|].
  eapply DS_trans; [apply d_dist_l; auto|].
  apply d_or_mono; apply d_and_comm; auto.
Qed.

Lemma d_distOr_r : forall PG A B1 B2, okenvp PG -> wft PG A -> wft PG B1 -> wft PG B2 ->
  D PG (t_and (t_union A B1) (t_union A B2)) (t_union A (t_and B1 B2)).
Proof.
  intros. eapply DS_trans; [apply d_and_mono; apply d_or_comm; auto|].
  eapply DS_trans; [apply DS_distOr; auto|].
  apply d_or_comm; auto.
Qed.

Lemma splu_decl : forall PG A A1 A2, okenvp PG -> splu A A1 A2 -> wft PG A ->
  D PG A1 A /\ D PG A2 A /\ D PG A (t_union A1 A2).
Proof.
  intros PG A A1 A2 Ok H; induction H; intros W; inv_wft; regs.
  - repeat split; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
  - destruct IHsplu as [? [? ?]]; auto. repeat split.
    + apply d_and_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + apply d_and_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + eapply DS_trans; [apply d_and_mono; [eassumption|apply DS_refl; auto]|].
      apply d_dist_l; auto.
  - destruct IHsplu as [? [? ?]]; auto. repeat split.
    + apply d_and_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + apply d_and_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + eapply DS_trans; [apply d_and_mono; [apply DS_refl; auto|eassumption]|].
      apply d_dist_r; auto.
Qed.

Lemma spli_decl : forall PG A A1 A2, okenvp PG -> spli A A1 A2 -> wft PG A ->
  D PG A A1 /\ D PG A A2 /\ D PG (t_and A1 A2) A.
Proof.
  intros PG A A1 A2 Ok H; induction H; intros W; inv_wft; regs.
  - repeat split; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
  - destruct IHspli as [? [? ?]]; auto. repeat split.
    + apply DS_arrow; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + apply DS_arrow; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + eapply DS_trans; [apply DS_distArr; auto|].
      apply DS_arrow; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
  - destruct (splu_decl _ _ _ _ Ok H0) as [? [? ?]]; auto. repeat split.
    + apply DS_arrow; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + apply DS_arrow; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + eapply DS_trans; [apply DS_distArrU; auto|].
      apply DS_arrow; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
  - destruct IHspli as [? [? ?]]; auto. repeat split.
    + apply d_or_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + apply d_or_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + eapply DS_trans; [apply DS_distOr; auto|].
      apply d_or_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
  - destruct IHspli as [? [? ?]]; auto. repeat split.
    + apply d_or_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + apply d_or_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
    + eapply DS_trans; [apply d_distOr_r; auto|].
      apply d_or_mono; auto using DS_refl, DS_orl, DS_orr, DS_andl, DS_andr.
Qed.

Lemma algo_sound : forall PG A B, algo_sub PG A B -> D PG A B.
Proof.
  intros PG A B H; induction H; regs; dregs.
  - apply DS_refl; auto.
  - apply dsub_weaken; auto.
  - eapply DS_trans; [|apply dsub_weaken; eauto].
    apply DS_prim; auto; unfold binds; simpl; auto.
  - apply DS_top; auto.
  - apply DS_bot; auto.
  - apply DS_arrow; auto.
  - assert (wft PG B) by eauto using spli_wft_rev.
    destruct (spli_decl PG B B1 B2) as [? [? ?]]; auto.
    apply DS_trans with (B := t_and B1 B2); [apply DS_and|]; auto.
  - assert (wft PG A) by eauto using spli_wft_rev.
    destruct (spli_decl PG A A1 A2) as [? [? ?]]; auto.
    apply DS_trans with (B := A1); auto.
  - assert (wft PG A) by eauto using spli_wft_rev.
    destruct (spli_decl PG A A1 A2) as [? [? ?]]; auto.
    apply DS_trans with (B := A2); auto.
  - assert (wft PG A) by eauto using splu_wft_rev.
    destruct (splu_decl PG A A1 A2) as [? [? ?]]; auto.
    apply DS_trans with (B := t_union A1 A2); [|apply DS_or]; auto.
  - assert (wft PG B) by eauto using splu_wft_rev.
    destruct (splu_decl PG B B1 B2) as [? [? ?]]; auto.
    apply DS_trans with (B := B1); auto.
  - assert (wft PG B) by eauto using splu_wft_rev.
    destruct (splu_decl PG B B1 B2) as [? [? ?]]; auto.
    apply DS_trans with (B := B2); auto.
Qed.

(* ===================== Completeness ===================== *)

#[local] Hint Resolve AS_refl AS_arrow : core.

Lemma prim_binds_algo : forall PG i j, okenvp PG -> binds i (t_prim j) PG ->
  algo_sub PG (t_prim i) (t_prim j).
Proof.
  intros PG i j H; induction H; intros Hb.
  - inversion Hb.
  - apply binds_cons_1 in Hb as [[? ?]|Hb]; [discriminate|].
    apply AS_prim_neq; eauto using okenvp_cons, okenvp_sub, AS_refl.
    intro; subst. apply binds_In in Hb. contradiction.
  - apply binds_cons_1 in Hb as [[? E]|Hb].
    + inversion E; subst. apply AS_prim_eq; eauto using okenvp_cons, okenvp_sub, AS_refl.
    + apply AS_prim_neq; eauto using okenvp_cons, okenvp_sub, AS_refl.
      intro; subst. apply binds_In in Hb. contradiction.
Qed.

Lemma algo_distArrU : forall n B, tsize B < n -> forall PG A1 A2,
  okenvp PG -> wft PG A1 -> wft PG A2 -> wft PG B ->
  algo_sub PG (t_and (t_arrow A1 B) (t_arrow A2 B)) (t_arrow (t_union A1 A2) B).
Proof.
  induction n as [|n IHn]; intros B HB PG A1 A2 Ok W1 W2 WB; [lia|].
  destruct (ordi_or_spli B) as [Ho|[B1 [B2 Hs]]].
  - eapply AS_and; [apply SpI_arrowUnion; eauto|..].
    + eapply asub_andl; [apply SpI_and| |]; auto.
    + eapply asub_andr; [apply SpI_and| |]; auto.
  - destruct (algo_spli_l PG B B1 B2) as [S1 S2]; auto. regs. sizes.
    eapply AS_and; [apply SpI_arrow; eauto|..].
    + apply algo_trans with (B := t_and (t_arrow A1 B1) (t_arrow A2 B1)); [|apply IHn; auto; lia].
      eapply AS_and; [apply SpI_and|..].
      * eapply asub_andl; [apply SpI_and| |]; auto.
      * eapply asub_andr; [apply SpI_and| |]; auto.
    + apply algo_trans with (B := t_and (t_arrow A1 B2) (t_arrow A2 B2)); [|apply IHn; auto; lia].
      eapply AS_and; [apply SpI_and|..].
      * eapply asub_andl; [apply SpI_and| |]; auto.
      * eapply asub_andr; [apply SpI_and| |]; auto.
Qed.

Lemma algo_complete : forall PG A B, D PG A B -> algo_sub PG A B.
Proof.
  intros PG A B H; induction H; regs.
  - apply AS_refl; auto.
  - eapply algo_trans; eauto.
  - apply AS_top; auto.
  - apply AS_bot; auto.
  - apply AS_arrow; auto.
  - eapply AS_and; [apply SpI_and|..]; auto.
  - eapply asub_andl; [apply SpI_and| |]; auto.
  - eapply asub_andr; [apply SpI_and| |]; auto.
  - eapply AS_or; [apply SpU_or|..]; auto.
  - eapply asub_orl; [apply SpU_or| |]; auto.
  - eapply asub_orr; [apply SpU_or| |]; auto.
  - eapply AS_and; [apply SpI_arrow, SpI_and|..].
    + eapply asub_andl; [apply SpI_and| |]; auto.
    + eapply asub_andr; [apply SpI_and| |]; auto.
  - eapply algo_distArrU; eauto.
  - eapply AS_and; [apply SpI_orl, SpI_and|..].
    + eapply asub_andl; [apply SpI_and| |]; auto.
    + eapply asub_andr; [apply SpI_and| |]; auto.
  - destruct (okenvp_binds _ _ _ H H0) as [?|[j [? ?]]]; subst.
    + apply AS_top; eauto.
    + apply prim_binds_algo; auto.
Qed.

(* ===================== Decidability ===================== *)

Lemma dec_and : forall P Q : Prop, P \/ ~ P -> Q \/ ~ Q -> (P /\ Q) \/ ~ (P /\ Q).
Proof. tauto. Qed.
Lemma dec_or : forall P Q : Prop, P \/ ~ P -> Q \/ ~ Q -> (P \/ Q) \/ ~ (P \/ Q).
Proof. tauto. Qed.

Lemma typ_eq_dec : forall A B : typ, {A = B} + {A <> B}.
Proof. decide equality; apply eq_dec. Qed.

Lemma typ_eq_dec' : forall A B : typ, A = B \/ A <> B.
Proof. intros; destruct (typ_eq_dec A B); auto. Qed.

Lemma binds_dec : forall (PG:envp) i, (exists A, binds i A PG) \/ ~ (exists A, binds i A PG).
Proof.
  induction PG as [|[k X] PG IH]; intros i.
  - right; intros [A H]; inversion H.
  - destruct (i == k).
    + subst; left; exists X; left; reflexivity.
    + destruct (IH i) as [[A H]|H].
      * left; exists A; right; auto.
      * right; intros [A Hb]. apply binds_cons_1 in Hb as [[? ?]|Hb]; subst; eauto.
Qed.

Lemma wft_dec : forall PG A, wft PG A \/ ~ wft PG A.
Proof.
  intros PG A; induction A; try solve [left; auto].
  - destruct (dec_and _ _ IHA1 IHA2) as [[? ?]|H]; [left; auto|right; intro W; inversion W; auto].
  - destruct (dec_and _ _ IHA1 IHA2) as [[? ?]|H]; [left; auto|right; intro W; inversion W; auto].
  - destruct (dec_and _ _ IHA1 IHA2) as [[? ?]|H]; [left; auto|right; intro W; inversion W; auto].
  - destruct (binds_dec PG n) as [[X ?]|H]; [left; eauto|right; intro W; inversion W; eauto].
Qed.

Lemma okenvp_dec : forall PG, okenvp PG \/ ~ okenvp PG.
Proof.
  induction PG as [|[i X] PG IH].
  - left; constructor.
  - destruct IH as [Ok|NOk]; [|right; intro H; inversion H; auto].
    destruct (AtomSetProperties.In_dec i (dom PG)) as [Hin|Hn];
      [right; intro H; inversion H; auto|].
    destruct X as [| | |? ?|? ?|? ?| |j]; try solve [right; intro H; inversion H].
    + left; constructor; auto.
    + destruct (wft_dec PG (t_prim j)) as [W|W].
      * left; constructor; auto.
      * right; intro H; inversion H; auto.
Qed.

Lemma ex_spli_dec : forall B (P : typ -> typ -> Prop),
  (forall B1 B2, spli B B1 B2 -> P B1 B2 \/ ~ P B1 B2) ->
  (exists B1 B2, spli B B1 B2 /\ P B1 B2) \/ ~ (exists B1 B2, spli B B1 B2 /\ P B1 B2).
Proof.
  intros B P HP. destruct (ordi_or_spli B) as [Ho|[B1 [B2 Hs]]].
  - right; intros [B1 [B2 [Hs _]]]. eauto using ordi_spli_false.
  - destruct (HP _ _ Hs) as [HP'|HP'].
    + left; eauto.
    + right; intros [C1 [C2 [Hs' HC]]]. destruct (spli_unique _ _ _ _ _ Hs Hs'); subst; auto.
Qed.

Lemma ex_splu_dec : forall B (P : typ -> typ -> Prop),
  (forall B1 B2, splu B B1 B2 -> P B1 B2 \/ ~ P B1 B2) ->
  (exists B1 B2, splu B B1 B2 /\ P B1 B2) \/ ~ (exists B1 B2, splu B B1 B2 /\ P B1 B2).
Proof.
  intros B P HP. destruct (ordu_or_splu B) as [Ho|[B1 [B2 Hs]]].
  - right; intros [B1 [B2 [Hs _]]]. eauto using ordu_splu_false.
  - destruct (HP _ _ Hs) as [HP'|HP'].
    + left; eauto.
    + right; intros [C1 [C2 [Hs' HC]]]. destruct (splu_unique _ _ _ _ _ Hs Hs'); subst; auto.
Qed.

Definition cond_neq (PG:envp) (A B:typ) : Prop :=
  match PG, A, B with
  | (i, X) :: PG', t_prim n1, t_prim n2 =>
      okenvp PG /\ i <> n1 /\ algo_sub PG' (t_prim n1) (t_prim n2)
  | _, _, _ => False
  end.

Definition cond_eq (PG:envp) (A B:typ) : Prop :=
  match PG, A, B with
  | (i, t_prim j) :: PG', t_prim n1, t_prim n2 =>
      i = n1 /\ okenvp PG /\ algo_sub PG' (t_prim j) (t_prim n2)
  | _, _, _ => False
  end.

Definition cond_arrow (PG:envp) (A B:typ) : Prop :=
  match A, B with
  | t_arrow A1 A2, t_arrow B1 B2 => algo_sub PG B1 A1 /\ algo_sub PG A2 B2
  | _, _ => False
  end.

Definition conds PG A B : Prop :=
  (A = B /\ okenvp PG /\ wft PG A) \/
  cond_neq PG A B \/
  cond_eq PG A B \/
  (B = t_top /\ okenvp PG /\ wft PG A) \/
  (A = t_bot /\ okenvp PG /\ wft PG B) \/
  cond_arrow PG A B \/
  (exists B1 B2, spli B B1 B2 /\ (algo_sub PG A B1 /\ algo_sub PG A B2)) \/
  (exists A1 A2, spli A A1 A2 /\ (wft PG A2 /\ algo_sub PG A1 B)) \/
  (exists A1 A2, spli A A1 A2 /\ (wft PG A1 /\ algo_sub PG A2 B)) \/
  (exists A1 A2, splu A A1 A2 /\ (algo_sub PG A1 B /\ algo_sub PG A2 B)) \/
  (exists B1 B2, splu B B1 B2 /\ (wft PG B2 /\ algo_sub PG A B1)) \/
  (exists B1 B2, splu B B1 B2 /\ (wft PG B1 /\ algo_sub PG A B2)).

Lemma algo_conds : forall PG A B, algo_sub PG A B <-> conds PG A B.
Proof.
  intros PG A B; unfold conds; split.
  - intros H; inversion H; subst.
    + left; auto.
    + right; left; simpl; auto.
    + right; right; left; simpl; auto.
    + do 3 right; left; auto.
    + do 4 right; left; auto.
    + do 5 right; left; simpl; auto.
    + do 6 right; left; eauto.
    + do 7 right; left; eauto.
    + do 8 right; left; eauto.
    + do 9 right; left; eauto.
    + do 10 right; left; eauto.
    + do 11 right; eauto.
  - intros [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]].
    + destruct H as [? [? ?]]; subst; auto.
    + destruct PG as [|[i X] PG]; destruct A; destruct B; simpl in H; try contradiction.
      destruct H as [? [? ?]]; apply AS_prim_neq; auto.
    + destruct PG as [|[i X] PG]; [destruct H|]. destruct X; destruct A; destruct B; simpl in H;
        try contradiction.
      destruct H as [? [? ?]]; subst; apply AS_prim_eq; auto.
    + destruct H as [? [? ?]]; subst; apply AS_top; auto.
    + destruct H as [? [? ?]]; subst; apply AS_bot; auto.
    + destruct A; destruct B; simpl in H; try contradiction. destruct H; apply AS_arrow; auto.
    + destruct H as [? [? [? [? ?]]]]; eapply AS_and; eauto.
    + destruct H as [? [? [? [? ?]]]]; eapply AS_andl; eauto.
    + destruct H as [? [? [? [? ?]]]]; eapply AS_andr; eauto.
    + destruct H as [? [? [? [? ?]]]]; eapply AS_or; eauto.
    + destruct H as [? [? [? [? ?]]]]; eapply AS_orl; eauto.
    + destruct H as [? [? [? [? ?]]]]; eapply AS_orr; eauto.
Qed.

Lemma dec_aux : forall n PG A B, tsize A + tsize B + length PG < n ->
  algo_sub PG A B \/ ~ algo_sub PG A B.
Proof.
  induction n as [|n IH]; intros PG A B Hn; [lia|].
  cut (conds PG A B \/ ~ conds PG A B).
  { intros [H|H]; [left|right]; rewrite algo_conds; auto. }
  unfold conds.
  repeat apply dec_or.
  - apply dec_and; [apply typ_eq_dec'|apply dec_and; [apply okenvp_dec|apply wft_dec]].
  - destruct PG as [|[i X] PG]; destruct A as [| | |? ?|? ?|? ?| |n1]; destruct B as [| | |? ?|? ?|? ?| |n2]; simpl; try tauto.
    apply dec_and; [apply okenvp_dec|apply dec_and].
    + destruct (i == n1); [right; auto|left; auto].
    + apply IH; simpl in *; lia.
  - destruct PG as [|[i X] PG]; [simpl; tauto|]. destruct X as [| | |? ?|? ?|? ?| |j]; destruct A as [| | |? ?|? ?|? ?| |n1]; destruct B as [| | |? ?|? ?|? ?| |n2]; simpl; try tauto.
    apply dec_and; [destruct (i == n1); auto|apply dec_and; [apply okenvp_dec|]].
    apply IH; simpl in *; lia.
  - apply dec_and; [apply typ_eq_dec'|apply dec_and; [apply okenvp_dec|apply wft_dec]].
  - apply dec_and; [apply typ_eq_dec'|apply dec_and; [apply okenvp_dec|apply wft_dec]].
  - destruct A; destruct B; simpl; try tauto.
    apply dec_and; apply IH; simpl in *; lia.
  - apply ex_spli_dec; intros B1 B2 Hs; sizes.
    apply dec_and; apply IH; lia.
  - apply ex_spli_dec; intros A1 A2 Hs; sizes.
    apply dec_and; [apply wft_dec|apply IH; lia].
  - apply ex_spli_dec; intros A1 A2 Hs; sizes.
    apply dec_and; [apply wft_dec|apply IH; lia].
  - apply ex_splu_dec; intros A1 A2 Hs; sizes.
    apply dec_and; apply IH; lia.
  - apply ex_splu_dec; intros B1 B2 Hs; sizes.
    apply dec_and; [apply wft_dec|apply IH; lia].
  - apply ex_splu_dec; intros B1 B2 Hs; sizes.
    apply dec_and; [apply wft_dec|apply IH; lia].
Qed.

Theorem dsub2asub: forall G A B,
    declarative_subtyping G A B <-> algo_sub G A B.
Proof.
  intros G A B; split; [apply algo_complete | apply algo_sound].
Qed.

Theorem decidability : forall G A B,
    algo_sub G A B \/ not (algo_sub G A B).
Proof.
  intros G A B. apply (dec_aux (S (tsize A + tsize B + length G))). lia.
Qed.
