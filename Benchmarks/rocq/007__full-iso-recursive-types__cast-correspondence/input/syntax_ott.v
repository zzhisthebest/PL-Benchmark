Require Import Metalib.Metatheory.

Definition typevar : Set := var.

Definition castvar : Set := var.

Inductive typ : Set :=
 | t_var_b : nat -> typ
 | t_var_f : typevar -> typ
 | t_int : typ
 | t_arrow : typ -> typ -> typ
 | t_mu : typ -> typ  .

Inductive castop : Set :=
 | c_var_b : nat -> castop
 | c_var_f : castvar -> castop
 | c_id : castop
 | c_unfold : typ -> castop
 | c_fold : typ -> castop
 | c_arrow : castop -> castop -> castop
 | c_seq : castop -> castop -> castop
 | c_fixc : castop -> castop  .

Definition tctx : Set := list ( atom * unit ).

Definition actx : Set := list ((typ * typ)).

Definition cctx : Set := list ( atom * (typ * typ)).

Fixpoint open_typ_wrt_typ_rec (k:nat) (A5:typ) (A_6:typ) {struct A_6}: typ :=
  match A_6 with
  | (t_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => t_var_b nat
        | inleft (right _) => A5
        | inright _ => t_var_b (nat - 1)
      end
  | (t_var_f X) => t_var_f X
  | t_int => t_int
  | (t_arrow A B) => t_arrow (open_typ_wrt_typ_rec k A5 A) (open_typ_wrt_typ_rec k A5 B)
  | (t_mu A) => t_mu (open_typ_wrt_typ_rec (S k) A5 A)
end.

Fixpoint open_castop_wrt_castop_rec (k:nat) (c_5:castop) (c__6:castop) {struct c__6}: castop :=
  match c__6 with
  | (c_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => c_var_b nat
        | inleft (right _) => c_5
        | inright _ => c_var_b (nat - 1)
      end
  | (c_var_f cx) => c_var_f cx
  | c_id => c_id
  | (c_unfold A) => c_unfold A
  | (c_fold A) => c_fold A
  | (c_arrow c1 c2) => c_arrow (open_castop_wrt_castop_rec k c_5 c1) (open_castop_wrt_castop_rec k c_5 c2)
  | (c_seq c1 c2) => c_seq (open_castop_wrt_castop_rec k c_5 c1) (open_castop_wrt_castop_rec k c_5 c2)
  | (c_fixc c) => c_fixc (open_castop_wrt_castop_rec (S k) c_5 c)
end.

Definition open_castop_wrt_castop c_5 c__6 := open_castop_wrt_castop_rec 0 c__6 c_5.

Definition open_typ_wrt_typ A5 A_6 := open_typ_wrt_typ_rec 0 A_6 A5.

Inductive WFT : tctx -> typ -> Prop :=
 | WFT_int : forall (D:tctx),
     WFT D t_int
 | WFT_var : forall (D:tctx) (X:typevar),
      X  `in` (dom  D )  ->
     WFT D (t_var_f X)
 | WFT_arrow : forall (D:tctx) (A B:typ),
     WFT D A ->
     WFT D B ->
     WFT D (t_arrow A B)
 | WFT_rec : forall (L:vars) (D:tctx) (A:typ),
      ( forall X , X \notin  L  -> WFT  (cons ( X ,tt )  D )   ( open_typ_wrt_typ A (t_var_f X) )  )  ->
     WFT D (t_mu A).

Inductive TypCast : tctx -> cctx -> typ -> typ -> castop -> Prop :=
 | TCast_id : forall (D:tctx) (E:cctx) (A:typ),
     WFT D A ->
      uniq  E  ->
     TypCast D E A A c_id
 | TCast_arrow : forall (D:tctx) (E:cctx) (A1 B1 A2 B2:typ) (c1 c2:castop),
     TypCast D E A1 A2 c1 ->
     TypCast D E B1 B2 c2 ->
     TypCast D E (t_arrow A1 B1) (t_arrow A2 B2) (c_arrow c1 c2)
 | TCast_unfold : forall (D:tctx) (E:cctx) (A:typ),
     WFT D (t_mu A) ->
      uniq  E  ->
     TypCast D E (t_mu A)  (open_typ_wrt_typ  A (t_mu A) )  (c_unfold (t_mu A))
 | TCast_fold : forall (D:tctx) (E:cctx) (A:typ),
     WFT D (t_mu A) ->
      uniq  E  ->
     TypCast D E  (open_typ_wrt_typ  A (t_mu A) )  (t_mu A) (c_fold (t_mu A))
 | TCast_seq : forall (D:tctx) (E:cctx) (A C:typ) (c1 c2:castop) (B:typ),
     TypCast D E A B c1 ->
     TypCast D E B C c2 ->
     TypCast D E A C (c_seq c1 c2)
 | TCast_var : forall (D:tctx) (E:cctx) (A B:typ) (cx:castvar),
     WFT D A ->
     WFT D B ->
      uniq  E  ->
      In ( cx , ( A ,  B ))  E  ->
     TypCast D E A B (c_var_f cx)
 | TCast_fix : forall (L:vars) (D:tctx) (E:cctx) (A1 B1 A2 B2:typ) (c1 c2:castop),
      ( forall cx , cx \notin  L  -> TypCast D  (cons ( cx , ( (t_arrow A1 B1) ,  (t_arrow A2 B2) ))  E )  A1 A2  ( open_castop_wrt_castop c1 (c_var_f cx) )  )  ->
      ( forall cx , cx \notin  L  -> TypCast D  (cons ( cx , ( (t_arrow A1 B1) ,  (t_arrow A2 B2) ))  E )  B1 B2  ( open_castop_wrt_castop c2 (c_var_f cx) )  )  ->
     TypCast D E (t_arrow A1 B1) (t_arrow A2 B2) (c_fixc  (c_arrow c1 c2) ).

Inductive eqe2 : tctx -> actx -> typ -> typ -> Prop :=
 | e2_assump : forall (D:tctx) (H:actx) (A B:typ),
      In ( A ,  B )  H  ->
     WFT D A ->
     WFT D B ->
     eqe2 D H A B
 | e2_refl : forall (D:tctx) (H:actx) (A:typ),
     WFT D A ->
     eqe2 D H A A
 | e2_trans : forall (D:tctx) (H:actx) (A C B:typ),
     eqe2 D H A B ->
     eqe2 D H B C ->
     eqe2 D H A C
 | e2_symm : forall (D:tctx) (H:actx) (B A:typ),
     eqe2 D H A B ->
     eqe2 D H B A
 | e2_fld : forall (D:tctx) (H:actx) (A:typ),
     WFT D (t_mu A) ->
     eqe2 D H (t_mu A)  (open_typ_wrt_typ  A (t_mu A) )
 | e2_arrfix : forall (D:tctx) (H:actx) (A1 A2 B1 B2:typ),
     eqe2 D  (cons ( (t_arrow A1 A2) ,  (t_arrow B1 B2) )  H )  A1 B1 ->
     eqe2 D  (cons ( (t_arrow A1 A2) ,  (t_arrow B1 B2) )  H )  A2 B2 ->
     eqe2 D H (t_arrow A1 A2) (t_arrow B1 B2).
