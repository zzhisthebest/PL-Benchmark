Require Import Language.
From Stdlib Require Import Lia.

Module Scope.

Fixpoint map_brs (k:nat) (f:nat -> nat -> tm) (brs_6:brs) {struct brs_6}: brs :=
  match brs_6 with
  | br_None => br_None
  | (br_One K a brs5) => br_One K (map_tm k f a) (map_brs k f brs5)
end
with map_tm (k:nat) (f:nat -> nat -> tm) (a_6:tm) {struct a_6}: tm :=
  match a_6 with
  | a_Star => a_Star
  | a_Var_b i => f k i
  | (a_Var_f x) => a_Var_f x
  | (a_Abs rho A b) => a_Abs rho (map_tm k f A) (map_tm (S k) f b)
  | (a_UAbs rho b) => a_UAbs rho (map_tm (S k) f b)
  | (a_App a rho b) => a_App (map_tm k f a) rho (map_tm k f b)
  | (a_Fam F) => a_Fam F
  | (a_Const T) => a_Const T
  | (a_Pi rho A B) => a_Pi rho (map_tm k f A) (map_tm (S k) f B)
  | (a_Conv a g) => a_Conv (map_tm k f a) (map_co k f g)
  | (a_CPi phi B) => a_CPi (map_constraint k f phi) (map_tm k f B)
  | (a_CAbs phi b) => a_CAbs (map_constraint k f phi) (map_tm k f b)
  | (a_UCAbs b) => a_UCAbs (map_tm k f b)
  | (a_CApp a g) => a_CApp (map_tm k f a) (map_co k f g)
  | a_Bullet => a_Bullet
  | (a_DataCon K) => a_DataCon K
  | (a_Case a brs5) => a_Case (map_tm k f a) (map_brs k f brs5)
end
with map_constraint (k:nat) (f:nat -> nat -> tm) (phi5:constraint) : constraint :=
  match phi5 with
  | (Eq a b A) => Eq (map_tm k f a) (map_tm k f b) (map_tm k f A)
end
with map_co (k:nat) (f:nat -> nat -> tm) (g_5:co) {struct g_5}: co :=
  match g_5 with
  | g_Triv => g_Triv
  | (g_Var_b nat) => g_Var_b nat
  | (g_Var_f c) => g_Var_f c
  | (g_Beta a b) => g_Beta (map_tm k f a) (map_tm k f b)
  | (g_Refl a) => g_Refl (map_tm k f a)
  | (g_Refl2 a b g) => g_Refl2 (map_tm k f a) (map_tm k f b) (map_co k f g)
  | (g_Sym g) => g_Sym (map_co k f g)
  | (g_Trans g1 g2) => g_Trans (map_co k f g1) (map_co k f g2)
  | (g_PiCong rho g1 g2) => g_PiCong rho (map_co k f g1) (map_co (S k) f g2)
  | (g_AbsCong rho g1 g2) => g_AbsCong rho (map_co k f g1) (map_co (S k) f g2)
  | (g_AppCong g1 rho g2) => g_AppCong (map_co k f g1) rho (map_co k f g2)
  | (g_PiFst g) => g_PiFst (map_co k f g)
  | (g_CPiFst g) => g_CPiFst (map_co k f g)
  | (g_IsoSnd g) => g_IsoSnd (map_co k f g)
  | (g_PiSnd g1 g2) => g_PiSnd (map_co k f g1) (map_co k f g2)
  | (g_CPiCong g1 g3) => g_CPiCong (map_co k f g1) (map_co k f g3)
  | (g_CAbsCong g1 g3 g4) => g_CAbsCong (map_co k f g1) (map_co k f g3) (map_co k f g4)
  | (g_CAppCong g g1 g2) => g_CAppCong (map_co k f g) (map_co k f g1) (map_co k f g2)
  | (g_CPiSnd g g1 g2) => g_CPiSnd (map_co k f g) (map_co k f g1) (map_co k f g2)
  | (g_Cast g1 g2) => g_Cast (map_co k f g1) (map_co k f g2)
  | (g_EqCong g1 A g2) => g_EqCong (map_co k f g1) (map_tm k f A) (map_co k f g2)
  | (g_IsoConv phi1 phi2 g) => g_IsoConv (map_constraint k f phi1) (map_constraint k f phi2) (map_co k f g)
  | (g_Eta a) => g_Eta (map_tm k f a)
  | (g_Left g g') => g_Left (map_co k f g) (map_co k f g')
  | (g_Right g g') => g_Right (map_co k f g) (map_co k f g')
end.


(* Contextual HOAS: callbacks know the distance to the binder they refer
   to. This keeps the original opening behaviour on raw, open arguments.
   Coercion variables use the independent original index space. *)
Definition slots (outside:nat -> nat -> tm) (formal:nat -> tm) d i :=
 match lt_eq_lt_dec i d with
 | inleft (left _) => a_Var_b i
 | inleft (right _) => formal d
 | inright _ => outside d (i - S d)
 end.
Definition inspect_outer d i := a_Var_b (S d + i).
Definition inspect_formal := a_Var_b.
Definition run_tm body outer formal := map_tm 0 (slots outer formal) body.
Definition run_co body outer formal := map_co 0 (slots outer formal) body.
Definition bind_tm (f:(nat -> nat -> tm) -> (nat -> tm) -> tm) := f inspect_outer inspect_formal.
Definition bind_co (f:(nat -> nat -> tm) -> (nat -> tm) -> co) := f inspect_outer inspect_formal.

Definition apply_term body u :=
  run_tm body (fun d i => a_Var_b (d+i)) (fun _ => u).
Definition apply_coercion body u :=
  run_co body (fun d i => a_Var_b (d+i)) (fun _ => u).
Definition old_slot u d i :=
  match lt_eq_lt_dec i d with
  | inleft (left _) => a_Var_b i
  | inleft (right _) => u
  | inright _ => a_Var_b (i-1)
  end.

Scheme map_tm_ind := Induction for tm Sort Prop
 with map_brs_ind := Induction for brs Sort Prop
 with map_co_ind := Induction for co Sort Prop
 with map_constraint_ind := Induction for constraint Sort Prop.
Combined Scheme all_map_ind from map_tm_ind, map_brs_ind, map_co_ind, map_constraint_ind.

Lemma map_id f (F : forall d i, f d i = a_Var_b i) :
 (forall t d, map_tm d f t = t) /\
 (forall b d, map_brs d f b = b) /\
 (forall c d, map_co d f c = c) /\
 (forall p d, map_constraint d f p = p).
Proof. apply all_map_ind; intros; cbn; try rewrite F; f_equal; auto. Qed.

Lemma inspect_slots d i : slots inspect_outer inspect_formal d i = a_Var_b i.
Proof.
 unfold slots,inspect_outer,inspect_formal.
 destruct (lt_eq_lt_dec i d) as [[LT|EQ]|GT]; [reflexivity|now subst|f_equal;lia].
Qed.
Lemma bind_run_tm body : bind_tm (run_tm body) = body.
Proof. exact (proj1 (map_id _ inspect_slots) body 0). Qed.
Lemma bind_run_co body : bind_co (run_co body) = body.
Proof. exact (proj1 (proj2 (proj2 (map_id _ inspect_slots))) body 0). Qed.

Lemma map_preserves_opening f u (F : forall d i, f d i = old_slot u d i) :
 (forall t d, map_tm d f t = open_tm_wrt_tm_rec d u t) /\
 (forall b d, map_brs d f b = open_brs_wrt_tm_rec d u b) /\
 (forall c d, map_co d f c = open_co_wrt_tm_rec d u c) /\
 (forall p d, map_constraint d f p = open_constraint_wrt_tm_rec d u p).
Proof. apply all_map_ind; intros; cbn; try rewrite F; f_equal; auto. Qed.
Lemma argument_slots u d i :
 slots (fun d' i' => a_Var_b (d'+i')) (fun _ => u) d i = old_slot u d i.
Proof.
 unfold slots,old_slot.
 destruct (lt_eq_lt_dec i d) as [[LT|EQ]|GT]; [reflexivity|reflexivity|f_equal;lia].
Qed.
Lemma apply_term_agrees b u : apply_term b u = open_tm_wrt_tm b u.
Proof. exact (proj1 (map_preserves_opening _ _ (argument_slots u)) b 0). Qed.
Lemma apply_coercion_agrees b u : apply_coercion b u = open_co_wrt_tm b u.
Proof. exact (proj1 (proj2 (proj2 (map_preserves_opening _ _ (argument_slots u)))) b 0). Qed.

Example open_through_nested_term_and_coercion_binders :
 apply_term (a_UAbs Rel (a_UCAbs (a_Conv (a_App (a_Var_b 1) Rel (a_Var_b 2)) (g_Var_b 0)))) a_Star =
 a_UAbs Rel (a_UCAbs (a_Conv (a_App a_Star Rel (a_Var_b 1)) (g_Var_b 0))).
Proof. rewrite apply_term_agrees; reflexivity. Qed.
Example congruence_binds_only_second_coercion :
 apply_coercion (g_PiCong Rel (g_Refl (a_Var_b 0)) (g_Refl (a_Var_b 0))) a_Star =
 g_PiCong Rel (g_Refl a_Star) (g_Refl (a_Var_b 0)).
Proof. rewrite apply_coercion_agrees; reflexivity. Qed.
Print Assumptions apply_term_agrees.
Print Assumptions apply_coercion_agrees.

End Scope.
