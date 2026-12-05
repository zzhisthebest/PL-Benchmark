From Stdlib Require Import List Lia.
Require Import Main_ott Main_Infra Task.
Fail Check Syntax.raw.
Fail Check Syntax.at_depth.

(* Instantiating a product with Top must never poison the domain. *)
Example top_substitution_preserves_product :
  from_atom 0 (trm_prod trm_star trm_star (from_atom 1 (trm_var_f 1))) trm_top =
    trm_prod trm_star trm_star (from_atom 1 (trm_var_f 1)).
Proof.
  rewrite from_prod.
  - rewrite !from_star, from_var. reflexivity.
  - discriminate.
  - rewrite scoped_view, view_trm_var_f. exact I.
  - rewrite names_view, view_trm_top. lia.
Qed.
Print Assumptions top_substitution_preserves_product.

Example identity_beta : forall e, lc_trm e ->
 reduct (trm_app (trm_abs trm_top trm_star (fun u => u)) e) e.
Proof.
 intros e H; apply (reduct_beta trm_top trm_star e (fun u => u)).
 - apply body_id.
 - constructor.
 - constructor.
 - apply lc_trm_abs with (L:=nil); try apply body_id; intros; constructor.
 - exact H.
Qed.

(* The outer variable is used in the bound and its type, and is still
   distinct from the inner argument in the dependent codomain. *)
Example dependent_product (outer inner:var) :
 let f := fun u => trm_anno (trm_app (trm_var_f outer) u) trm_star in
 exists g, view (trm_prod (trm_var_f outer) (trm_var_f outer) f) =
            v_trm_prod (trm_var_f outer) (trm_var_f outer) g /\
     g (trm_var_f inner) = trm_anno (trm_app (trm_var_f outer) (trm_var_f inner)) trm_star.
Proof.
 cbv zeta. destruct (view_trm_prod (trm_var_f outer) (trm_var_f outer)
   (fun u => trm_anno (trm_app (trm_var_f outer) u) trm_star)) as [g [_ [V Q]]].
 - apply body_anno; [apply body_app; [apply body_var|apply body_id]|apply body_star].
 - exists g; split; [exact V|apply Q].
Qed.

Example annotated_witness (G:env) i e :
 dwf G -> binds i (bind_sub e trm_star) G ->
 exists w, dtyping inf G w trm_star /\ remove_anno w = trm_var_f i.
Proof.
 intros W B.
 assert (Es: remove_anno trm_star = trm_star).
 { unfold remove_anno; destruct (height trm_star); cbn; [reflexivity|rewrite view_trm_star; reflexivity]. }
 exists (trm_anno (trm_var_f i) trm_star); split.
 - rewrite <- Es at 2; apply dtyping_anno; apply dtyping_chk.
   + eapply dtyping_var; eauto.
   + now apply dtyping_star.
 - unfold remove_anno. pose proof (height_pos (trm_anno (trm_var_f i) trm_star)).
   destruct (height (trm_anno (trm_var_f i) trm_star)); [lia|].
   cbn; rewrite view_trm_anno. destruct n; cbn; [reflexivity|rewrite view_trm_var_f; reflexivity].
Qed.

Definition exotic (u:trm) :=
 match view u with v_trm_star => trm_top | _ => trm_star end.
Example not_a_body : ~ Body exotic.
Proof.
 intro H; destruct (body_uniform _ H) as [I|K].
 - specialize (I trm_star); unfold exotic in I; rewrite view_trm_star in I.
   apply (f_equal view) in I; rewrite view_trm_top,view_trm_star in I; discriminate.
 - specialize (K trm_star trm_top); unfold exotic in K.
   repeat (rewrite view_trm_top in K || rewrite view_trm_star in K); discriminate.
Qed.
Print Assumptions annotated_witness.
Print Assumptions dependent_product.
Print Assumptions identity_beta.
