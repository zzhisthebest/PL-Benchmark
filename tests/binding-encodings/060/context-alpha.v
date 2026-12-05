From Stdlib Require Import List PeanoNat.
Require Import Main_ott Main_Infra Task.
Import ListNotations.

(* While adding an annotation, a representative may have to rename a binder
   which shadows an outer variable mentioned only in the annotation. *)
Example context_accepts_alpha_representative G e A stored_e stored_A :
  fresh 2 G ->
  dtyping chk G e (remove_anno A) ->
  dtyping chk G A trm_star ->
  alpha (remove_anno e) stored_e ->
  alpha (remove_anno A) stored_A ->
  dwf (extend G 2 (bind_sub stored_e stored_A)).
Proof. intros. eapply dwf_cons; eauto. Qed.

Definition empty_product p := trm_prod p trm_top trm_star trm_star.
Lemma checked_empty_product p : dtyping chk empty (empty_product p) trm_star.
Proof.
  apply dtyping_chk. eapply dtyping_pi with (L := []).
  - apply dtyping_top, dtyping_chk, dtyping_star, dwf_nil.
  - apply dtyping_chk, dtyping_star, dwf_nil.
  - intros z _. change (dtyping chk (extend empty z (bind_sub trm_top trm_star))
      trm_star trm_star).
    apply dtyping_chk, dtyping_star.
    eapply dwf_cons with (e := trm_top) (A := trm_star).
    + unfold fresh, empty. simpl. tauto.
    + apply dtyping_top, dtyping_chk, dtyping_star, dwf_nil.
    + apply dtyping_chk, dtyping_star, dwf_nil.
    + exact I.
    + exact I.
Qed.

Example a_well_formed_context_with_a_renamed_product :
  dwf (extend empty 2 (bind_sub (empty_product 0) trm_star)).
Proof.
  eapply dwf_cons with (e := empty_product 7) (A := trm_star).
  - unfold fresh, empty. simpl. tauto.
  - apply checked_empty_product.
  - apply dtyping_chk, dtyping_star, dwf_nil.
  - unfold alpha, empty_product. simpl. repeat split.
  - exact I.
Qed.

Print Assumptions a_well_formed_context_with_a_renamed_product.

(* The original bad context. A necessary annotation mentions the outer 0,
   so its annotated representative uses a different name for the binder. *)
Definition product := empty_product 3.
Definition cast_type :=
  trm_app (trm_abs 3 trm_top trm_star (trm_var_f 3)) (trm_var_f 0).
Definition prefix0 := extend empty 0 (bind_sub product trm_star).
Definition prefix1 := extend prefix0 1 (bind_sub trm_top cast_type).
Definition cast_body := trm_app (trm_castdn (trm_var_f 1)) trm_top.
Definition annotated_body :=
  trm_app (trm_anno (trm_anno (trm_castdn (trm_var_f 1)) (trm_var_f 0)) product) trm_top.

Local Lemma extend_by_type G x : dwf G -> fresh x G ->
  dwf (extend G x (bind_sub trm_top trm_star)).
Proof.
  intros W F. eapply dwf_cons with (e := trm_top) (A := trm_star).
  - exact F.
  - apply dtyping_top, dtyping_chk, dtyping_star, W.
  - apply dtyping_chk, dtyping_star, W.
  - exact I.
  - exact I.
Qed.

Local Lemma extend_ok G x b : ok G -> fresh x G -> ok (extend G x b).
Proof. intros. constructor; assumption. Qed.

Local Lemma product_at_star G p : dwf G -> dtyping chk G (empty_product p) trm_star.
Proof.
  intro W. apply dtyping_chk. eapply dtyping_pi with (L := map fst G);
    auto using dtyping_top, dtyping_star, dtyping_chk.
  intros x F. change (dtyping chk (extend G x (bind_sub trm_top trm_star)) trm_star trm_star).
  auto using extend_by_type, dtyping_star, dtyping_chk.
Qed.

Local Lemma prefix0_valid : dwf prefix0.
Proof.
  unfold prefix0. eapply dwf_cons with (e := product) (A := trm_star).
  - unfold fresh. simpl. tauto.
  - apply product_at_star, dwf_nil.
  - auto using dwf_nil, dtyping_star, dtyping_chk.
  - cbv. tauto.
  - exact I.
Qed.

Local Lemma cast_type_at_star : dtyping chk prefix0 cast_type trm_star.
Proof.
  apply dtyping_chk. unfold cast_type.
  eapply dtyping_app with (p := 3) (e3 := trm_top) (B := trm_star) (C := trm_star).
  - apply dtyping_chk. eapply dtyping_var; [apply prefix0_valid|reflexivity].
  - apply dsub_top; [repeat constructor; simpl; tauto|exact I].
  - eapply dtyping_lam with (L := [0]);
      try solve [auto using dtyping_top, dtyping_star, dtyping_chk, prefix0_valid].
    intros x F.
    assert (fresh x prefix0) as H by (unfold fresh, prefix0, extend, empty; exact F).
    change (dtyping inf (extend prefix0 x (bind_sub trm_top trm_star)) (trm_var_f x) trm_star).
    eapply dtyping_var; [apply extend_by_type; [apply prefix0_valid|exact H]|].
    unfold binds, extend. simpl. now rewrite Nat.eqb_refl.
Qed.

Local Lemma prefix1_valid : dwf prefix1.
Proof.
  unfold prefix1. eapply dwf_cons with (e := trm_top) (A := cast_type).
  - unfold fresh, prefix0, extend, empty. simpl. intuition discriminate.
  - change (dtyping chk prefix0 trm_top cast_type). apply dtyping_top, cast_type_at_star.
  - apply cast_type_at_star.
  - exact I.
  - cbv. tauto.
Qed.

Local Lemma annotated_body_at_star G :
  dwf G -> ok G ->
  binds 0 (bind_sub product trm_star) G ->
  binds 1 (bind_sub trm_top cast_type) G ->
  dtyping inf G annotated_body trm_star.
Proof.
  intros W O B0 B1. unfold annotated_body.
  eapply dtyping_app with (p := 3) (e3 := trm_top) (B := trm_star) (C := trm_star).
  - auto using dtyping_top, dtyping_star, dtyping_chk.
  - apply dsub_top; [exact O|exact I].
  - change (dtyping inf G
      (trm_anno (trm_anno (trm_castdn (trm_var_f 1)) (trm_var_f 0)) product) (remove_anno product)).
    apply dtyping_anno; [|apply product_at_star; exact W].
    eapply dtyping_sub with (A := trm_var_f 0).
    + apply dtyping_anno.
      * eapply dtyping_castdn with (A := cast_type).
        -- apply dtyping_chk. eapply dtyping_var; eauto.
        -- eapply dtyping_var; eauto.
        -- change (reduct cast_type (instantiate 3 (trm_var_f 3) (trm_var_f 0))).
           apply reduct_beta; simpl; tauto.
      * apply dtyping_chk. eapply dtyping_var; eauto.
    + eapply dsub_var_trans; [exact B0|].
      unfold product, empty_product. eapply dsub_pi with (L := map fst G).
      * now apply dsub_star.
      * intros x F. apply dsub_star, extend_ok; assumption.
    + apply product_at_star. exact W.
Qed.

Example original_context_is_well_formed :
  dwf (extend prefix1 2
    (bind_sub (trm_abs 0 trm_top trm_star cast_body) (empty_product 0))).
Proof.
  eapply dwf_cons with (e := trm_abs 7 trm_top trm_star annotated_body)
                        (A := empty_product 7).
  - unfold fresh, prefix1, prefix0, extend, empty. simpl. intuition discriminate.
  - apply dtyping_chk. eapply dtyping_lam with (L := [0; 1]);
      try solve [auto using dtyping_top, dtyping_star, dtyping_chk, prefix1_valid].
    intros x F.
    assert (fresh x prefix1) as Fr.
    { unfold fresh, prefix1, prefix0, extend, empty. simpl in *. tauto. }
    assert (x <> 0 /\ x <> 1) as [N0 N1] by (simpl in F; intuition).
    eapply dtyping_alpha with (a1 := annotated_body) (b1 := trm_star).
    + unfold alpha, annotated_body, product, empty_product.
      cbn. repeat split; try reflexivity;
        repeat match goal with
        | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) eqn:?
        end; reflexivity.
    + exact I.
    + apply annotated_body_at_star.
      * apply extend_by_type; [apply prefix1_valid|exact Fr].
      * apply extend_ok; [repeat constructor; simpl; intuition discriminate|exact Fr].
      * destruct x; [contradiction|reflexivity].
      * destruct x as [|[|x]]; try contradiction; reflexivity.
  - apply product_at_star, prefix1_valid.
  - cbv. tauto.
  - cbv. tauto.
Qed.

Print Assumptions original_context_is_well_formed.

Example original_variable_has_bidirectional_typing :
  let G := extend prefix1 2
    (bind_sub (trm_abs 0 trm_top trm_star cast_body) (empty_product 0)) in
  dtyping inf G (trm_var_f 2) (empty_product 0) /\
  dsub G (trm_var_f 2) (trm_var_f 2).
Proof.
  cbv zeta. split.
  - eapply dtyping_var; [apply original_context_is_well_formed|reflexivity].
  - eapply dsub_var_refl; [repeat constructor; simpl; intuition discriminate|reflexivity].
Qed.
Print Assumptions original_variable_has_bidirectional_typing.
