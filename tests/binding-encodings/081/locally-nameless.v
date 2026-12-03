Require Import Language.

Example annotated_identity :
  AnnTyping nil (a_Abs Rel a_Star (a_Var_b 0)) (a_Pi Rel a_Star a_Star).
Proof.
  apply An_Abs with (L := {}).
  - apply An_Star, An_Empty.
  - intros x H. simpl. apply An_Var; [apply An_ConsTm | unfold binds; simpl; auto].
    + apply An_Empty.
    + apply An_Star, An_Empty.
    + exact H.
  - intros; constructor; exact I.
Qed.

Example erased_identity :
  Typing nil (erase_tm (a_Abs Rel a_Star (a_Var_b 0))) (a_Pi Rel a_Star a_Star).
Proof.
  apply E_Abs with (L := {}).
  - intros x H. simpl. apply E_Var; [apply E_ConsTm | unfold binds; simpl; auto].
    + apply E_Empty.
    + apply E_Star, E_Empty.
    + exact H.
  - apply E_Star, E_Empty.
  - intros; constructor; exact I.
Qed.

(* Same numerical index in two different namespaces, inside one cast. *)
Example opening_term_only : forall x,
  open_tm_wrt_tm (a_Conv (a_Var_b 0) (g_Var_b 0)) (a_Var_f x) =
  a_Conv (a_Var_f x) (g_Var_b 0).
Proof. reflexivity. Qed.

Example erasing_application_keeps_coercion_application :
  erase_tm (a_CApp (a_App (a_Conv a_Star (g_Refl a_Bullet)) Irrel a_Star)
                  (g_Refl a_Star)) =
  a_CApp (a_App a_Star Irrel a_Bullet) g_Triv.
Proof. reflexivity. Qed.

Example opening_coercion_only : forall c,
  open_tm_wrt_co (a_Conv (a_Var_b 0) (g_Var_b 0)) (g_Var_f c) =
  a_Conv (a_Var_b 0) (g_Var_f c).
Proof. reflexivity. Qed.

Example erase_and_open : forall x,
  erase_tm (open_tm_wrt_tm
    (a_Abs Rel a_Star (a_App (a_Conv (a_Var_b 1) (g_Var_b 0)) Rel (a_Var_b 0)))
    (a_Var_f x)) =
    a_UAbs Rel (a_App (a_Var_f x) Rel (a_Var_b 0)).
Proof. reflexivity. Qed.
