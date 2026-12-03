Require Import Language.

Example annotated_identity :
  AnnTyping nil (a_Abs Rel a_Star (a_Var 0)) (a_Pi Rel a_Star a_Star).
Proof.
  apply An_Abs with (L := {}).
  - apply An_Star, An_Empty.
  - intros x H. apply An_Var; [apply An_ConsTm | reflexivity].
    + apply An_Empty.
    + apply An_Star, An_Empty.
    + exact H.
  - constructor; exact I.
Qed.

Example erased_identity :
  Typing nil (erase_tm (a_Abs Rel a_Star (a_Var 0))) (a_Pi Rel a_Star a_Star).
Proof.
  apply E_Abs with (L := {}).
  - intros x H. apply E_Var; [apply E_ConsTm | reflexivity].
    + apply E_Empty.
    + apply E_Star, E_Empty.
    + exact H.
  - apply E_Star, E_Empty.
  - constructor; exact I.
Qed.

Example evidence_in_telescope : forall z c x,
  co_at ((z,Tm a_Star)::(c,Co (Eq (a_Var 0) (a_Var 0) a_Star))::(x,Tm a_Star)::nil)
    c 0 = Some (Eq (a_Var 1) (a_Var 1) a_Star).
Proof. intros; simpl; destruct (eq_var c c); [reflexivity | contradiction]. Qed.

(* Reduction really enters the irrelevant abstraction. The argument is a
   variable from that abstraction, not a closed constant. *)
Example reduce_under_irrelevant :
  reduction_in_one 0 (a_UAbs Irrel (a_App (a_UAbs Rel (a_Var 0)) Rel (a_Var 0)))
                     (a_UAbs Irrel (a_Var 0)).
Proof.
  apply E_AbsTerm.
  apply E_AppAbs; [apply lc_a_Var; auto |].
  apply Value_UAbsRel, lc_a_UAbs, lc_a_Var; auto.
Qed.

Example erase_open_term :
  erase_tm (open_tm_wrt_tm
    (a_Abs Rel a_Star (a_App (a_Conv (a_Var 1) (g_Var_b 0)) Rel (a_Var 0)))
    (a_App (a_Var 0) Rel a_Star)) =
    a_UAbs Rel (a_App (a_App (a_Var 1) Rel a_Star) Rel (a_Var 0)).
Proof. reflexivity. Qed.

Example erasing_application_keeps_coercion_application :
  erase_tm (a_CApp (a_App (a_Conv a_Star (g_Refl a_Bullet)) Irrel a_Star)
                  (g_Refl a_Star)) =
  a_CApp (a_App a_Star Irrel a_Bullet) g_Triv.
Proof. reflexivity. Qed.

(* Evidence pasted under a term binder may refer to a term from outside. *)
Example open_evidence_under_term :
  open_tm_wrt_co (a_UAbs Rel (a_Conv (a_Var 0) (g_Var_b 0)))
    (g_Refl (a_Var 0)) =
    a_UAbs Rel (a_Conv (a_Var 0) (g_Refl (a_Var 1))).
Proof. reflexivity. Qed.

(* Pi-congruence binds a term only in the second piece of evidence. *)
Example term_in_evidence :
  open_co_wrt_tm (g_PiCong Rel (g_Refl (a_Var 0))
    (g_Refl (a_App (a_Var 1) Rel (a_Var 0)))) a_Star =
    g_PiCong Rel (g_Refl a_Star) (g_Refl (a_App a_Star Rel (a_Var 0))).
Proof. reflexivity. Qed.
