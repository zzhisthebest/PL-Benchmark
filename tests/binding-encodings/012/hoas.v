Require Import Infrastructure.

Example type_open_preserves_the_inserted_literal k U b z :
  open_type k U (run b (e_lit z)) = run (under_type k U b) (e_lit z).
Proof. apply open_type_run. intro j. apply open_type_e_lit. Qed.
Print Assumptions type_open_preserves_the_inserted_literal.

Definition id_body := bind (fun u=>u).
Lemma id_applies : forall u,run id_body u=u.
Proof. apply run_bind, body_id. Qed.

Example run_identity :
 step (e_app (e_anno (e_abs t_top id_body) (t_arrow t_top t_top)) (e_lit 7)) (e_anno e_top t_top).
Proof.
 assert (H : lc_exp (e_abs t_top id_body)).
 { apply lc_e_abs; [constructor|intro x; unfold open_exp_wrt_exp; rewrite id_applies; constructor]. }
 apply Step_papp.
 - apply V_abs; [constructor|exact H|constructor; constructor].
 - rewrite <- (id_applies e_top) at 1.
   eapply PApp_abs; [exact H|apply AD_refl; constructor; constructor|apply EW_top; constructor].
Qed.

Example recursive_self :
 step (e_fixpoint t_int id_body) (e_anno (e_fixpoint t_int id_body) t_int).
Proof.
 rewrite <- (id_applies (e_fixpoint t_int id_body)) at 2.
 apply Step_fix; [apply lc_e_fixpoint |]; try constructor.
 intro x. unfold open_exp_wrt_exp; rewrite id_applies; constructor.
Qed.

Example consistent_identity :
 consistent (e_anno (e_abs t_int (bind (fun x=>x))) t_top)
            (e_anno (e_abs t_int (bind (fun y=>y))) t_int).
Proof.
 apply C_anno.
 - constructor.
 - apply lc_e_abs; [constructor|]. intro x. unfold open_exp_wrt_exp; rewrite run_bind by apply body_id; constructor.
 - constructor.
Qed.

Definition inspecting (u:exp) : exp :=
 match view u with v_e_lit _=>e_top | _=>e_lit 1 end.
Example argument_inspection_not_syntax : ~ Body inspecting.
Proof.
 intro H; destruct (uniform _ H) as [I|K].
 - specialize (I (e_lit 7)); unfold inspecting in I; rewrite view_e_lit in I.
   apply (f_equal view) in I; rewrite view_e_lit,view_e_top in I; discriminate.
 - specialize (K e_top (e_lit 7)); unfold inspecting in K;
   repeat first [rewrite view_e_top in K|rewrite view_e_lit in K]; discriminate.
Qed.
Print Assumptions run_identity.
Print Assumptions recursive_self.
Print Assumptions argument_inspection_not_syntax.
