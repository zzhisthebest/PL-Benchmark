Require Import Language.

Definition id_body := bind_tm (fun _ x => x 0).
Definition codomain := bind_tm (fun _ _ => a_Star).

Ltac open_binding :=
  rewrite ?bind_as_scope_tm, ?bind_as_scope_co,
    ?apply_tm_run, ?apply_co_run, ?run_tm_map, ?run_co_map;
  repeat first [progress rewrite inspect_scope_tm | progress rewrite inspect_scope_co |
    progress rewrite map_tm_a_Var_b | progress rewrite map_tm_a_Star |
    progress rewrite map_tm_a_App | progress rewrite map_tm_a_UAbs |
    progress rewrite map_tm_a_UCAbs | progress rewrite map_tm_a_Conv |
    progress rewrite map_co_g_Var_b | progress rewrite map_co_g_PiCong |
    progress rewrite map_co_g_AbsCong | progress rewrite map_co_g_Refl];
  unfold slots; cbn.

Example annotated_identity :
  AnnTyping nil (mk_a_Abs Rel a_Star id_body) (mk_a_Pi Rel a_Star codomain).
Proof.
  apply An_Abs with (L := {}).
  - apply An_Star, An_Empty.
  - intros x H. unfold id_body,codomain. open_binding.
    apply An_Var; [apply An_ConsTm | simpl; auto].
    + apply An_Empty.
    + apply An_Star, An_Empty.
    + exact H.
  - constructor; exact I.
Qed.

Example erased_identity :
  Typing nil (erase_tm (mk_a_Abs Rel a_Star id_body)) (mk_a_Pi Rel a_Star codomain).
Proof.
  rewrite erase_tm_a_Abs. unfold id_body.
  rewrite bind_as_scope_tm, inspect_scope_tm, erase_tm_a_Var_b.
  apply E_Abs with (L := {}).
  - intros x H. unfold codomain. open_binding.
    apply E_Var; [apply E_ConsTm | simpl; auto].
    + apply E_Empty.
    + apply E_Star, E_Empty.
    + exact H.
  - apply E_Star, E_Empty.
  - constructor; exact I.
Qed.

(* Only the term binder counts for a term opening. An open index above
   that binder is decremented; the coercion variable is not touched. *)
Definition term_inside_coercion_binder :=
  bind_tm (fun outer x =>
    mk_a_UAbs Rel (bind_tm (fun _ _ =>
      a_UCAbs (a_Conv (a_App (x 1) Rel (outer 1 0)) (g_Var_b 0))))).

Example opening_skips_coercion_binder :
  apply_tm term_inside_coercion_binder a_Star =
  mk_a_UAbs Rel (scope_tm (a_UCAbs (a_Conv (a_App a_Star Rel (a_Var_b 1)) (g_Var_b 0)))).
Proof. unfold term_inside_coercion_binder; open_binding; reflexivity. Qed.

(* Conversely, the original opening for coercions still binds an evidence
   variable under a term binder, without touching the term variable. *)
Example coercion_opening_ignores_term_scope :
  open_tm_wrt_co (mk_a_UAbs Rel (scope_tm (a_Conv (a_Var_b 0) (g_Var_b 0))))
    (g_Refl a_Star) =
  mk_a_UAbs Rel (scope_tm (a_Conv (a_Var_b 0) (g_Refl a_Star))).
Proof.
 rewrite open_tm_as_rec, open_tm_wrt_co_rec_a_UAbs, inspect_scope_tm,
   open_tm_wrt_co_rec_a_Conv, open_tm_wrt_co_rec_a_Var_b, open_co_wrt_co_rec_g_Var_b.
 reflexivity.
Qed.

Example term_scope_of_second_congruence_proof :
  apply_co (bind_co (fun _ x =>
    mk_g_PiCong Rel (g_Refl (x 0)) (bind_co (fun _ y => g_Refl (y 0))))) a_Star =
  mk_g_PiCong Rel (g_Refl a_Star) (scope_co (g_Refl (a_Var_b 0))).
Proof. open_binding; reflexivity. Qed.

Print Assumptions annotated_identity.
Print Assumptions erased_identity.
Print Assumptions opening_skips_coercion_binder.
Print Assumptions coercion_opening_ignores_term_scope.
Print Assumptions term_scope_of_second_congruence_proof.

Example erasing_application_keeps_coercion_application :
  erase_tm (a_CApp (a_App (a_Conv a_Star (g_Refl a_Bullet)) Irrel a_Star)
                  (g_Refl a_Star)) =
  a_CApp (a_App a_Star Irrel a_Bullet) g_Triv.
Proof. rewrite erase_tm_a_CApp, erase_tm_a_App_Irrel, erase_tm_a_Conv, erase_tm_a_Star. reflexivity. Qed.
