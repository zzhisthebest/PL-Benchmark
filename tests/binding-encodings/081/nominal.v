Require Import Language.

Example annotated_identity bn :
 AnnTyping nil (a_Abs Rel a_Star bn (a_Var_f bn)) (a_Pi Rel a_Star bn a_Star).
Proof.
 apply An_Abs with (L:={}); [apply An_Star,An_Empty| |intros; constructor; exact I].
 intros x H. unfold instantiate_tm; simpl. destruct (Atom.eq_dec bn bn); [|contradiction].
 apply An_Var; [apply An_ConsTm|unfold binds; simpl; auto].
 - apply An_Empty.
 - apply An_Star, An_Empty.
 - exact H.
Qed.
Example erased_identity bn :
 Typing nil (erase_tm (a_Abs Rel a_Star bn (a_Var_f bn))) (a_Pi Rel a_Star bn a_Star).
Proof.
 apply E_Abs with (L:={}); [|apply E_Star,E_Empty|intros; constructor; exact I].
 intros x H. unfold instantiate_tm; simpl. destruct (Atom.eq_dec bn bn); [|contradiction].
 apply E_Var; [apply E_ConsTm|unfold binds; simpl; auto].
 - apply E_Empty.
 - apply E_Star,E_Empty.
 - exact H.
Qed.
Example opens_only_term x y :
 instantiate_tm x (a_Conv (a_Var_f x) (g_Var_b 0)) (a_Var_f y) =
 a_Conv (a_Var_f y) (g_Var_b 0).
Proof. unfold instantiate_tm; simpl. destruct (Atom.eq_dec x x); [reflexivity|contradiction]. Qed.
Example opens_only_coercion x y :
 open_tm_wrt_co (a_Conv (a_Var_f x) (g_Var_b 0)) (g_Var_f y) =
 a_Conv (a_Var_f x) (g_Var_f y).
Proof. reflexivity. Qed.
Example domain_outside_scope x y :
 x <> y -> ~ alpha_tm (a_Pi Rel (a_Var_f x) x (a_Var_f x))
                      (a_Pi Rel (a_Var_f y) y (a_Var_f y)).
Proof. intro D; unfold alpha_tm; simpl. intro H; inversion H; contradiction. Qed.
Example irrelevant_argument_really_erased x y :
 erase_tm (a_Abs Irrel a_Star x (a_App (a_Conv (a_Var_f x) (g_Var_b 0)) Irrel (a_Var_f y))) =
 a_UAbs Irrel x (a_App (a_Var_f x) Irrel a_Bullet).
Proof. reflexivity. Qed.
(* FV in a coercion congruence occurs both outside and inside its term binder. *)
Example evidence_scope x :
 fv_tm_tm_co (g_PiCong Rel (g_Refl (a_Var_f x)) x (g_Refl (a_Var_f x))) [=] singleton x.
Proof. simpl. fsetdec. Qed.
Example term_not_a_coercion_slot x :
 ~ alpha_co (g_Refl (a_Var_f x)) (g_Var_f x).
Proof. discriminate. Qed.

Example erasing_application_keeps_coercion_application :
  erase_tm (a_CApp (a_App (a_Conv a_Star (g_Refl a_Bullet)) Irrel a_Star)
                  (g_Refl a_Star)) =
  a_CApp (a_App a_Star Irrel a_Bullet) g_Triv.
Proof. reflexivity. Qed.
