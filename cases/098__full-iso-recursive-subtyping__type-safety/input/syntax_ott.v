Require Import Metalib.Metatheory.

Definition typevar : Set := var.

Definition termvar : Set := var.

Definition castvar : Set := var.

Definition int : Set := nat.

Inductive typ : Set :=
 | t_var_b : nat -> typ
 | t_var_f : typevar -> typ
 | t_int : typ
 | t_top : typ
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

Definition ctx : Set := list ( atom * typ ).

Inductive exp : Set :=
 | e_var_b : nat -> exp
 | e_var_f : termvar -> exp
 | e_lit : int -> exp
 | e_abs : typ -> exp -> exp
 | e_app : exp -> exp -> exp
 | e_cast : castop -> exp -> exp.

Definition acctx : Set := list (atom * atom).

Definition tctx : Set := list ( atom * unit ).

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
  | t_top => t_top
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

Fixpoint open_exp_wrt_exp_rec (k:nat) (e_5:exp) (e__6:exp) {struct e__6}: exp :=
  match e__6 with
  | (e_var_b nat) =>
      match lt_eq_lt_dec nat k with
        | inleft (left _) => e_var_b nat
        | inleft (right _) => e_5
        | inright _ => e_var_b (nat - 1)
      end
  | (e_var_f x) => e_var_f x
  | (e_lit i) => e_lit i
  | (e_abs A e) => e_abs A (open_exp_wrt_exp_rec (S k) e_5 e)
  | (e_app e1 e2) => e_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | (e_cast c e) => e_cast c (open_exp_wrt_exp_rec k e_5 e)
end.

Definition open_exp_wrt_exp e_5 e__6 := open_exp_wrt_exp_rec 0 e__6 e_5.

Definition open_castop_wrt_castop c_5 c__6 := open_castop_wrt_castop_rec 0 c__6 c_5.

Definition open_typ_wrt_typ A5 A_6 := open_typ_wrt_typ_rec 0 A_6 A5.

Inductive lc_typ : typ -> Prop :=
 | lc_t_var_f : forall (X:typevar),
     (lc_typ (t_var_f X))
 | lc_t_int :
     (lc_typ t_int)
 | lc_t_top :
     (lc_typ t_top)
 | lc_t_arrow : forall (A B:typ),
     (lc_typ A) ->
     (lc_typ B) ->
     (lc_typ (t_arrow A B))
 | lc_t_mu : forall (A:typ),
      ( forall X , lc_typ  ( open_typ_wrt_typ A (t_var_f X) )  )  ->
     (lc_typ (t_mu A)).

Inductive lc_castop : castop -> Prop :=
 | lc_c_var_f : forall (cx:castvar),
     (lc_castop (c_var_f cx))
 | lc_c_id :
     (lc_castop c_id)
 | lc_c_unfold : forall (A:typ),
     (lc_typ A) ->
     (lc_castop (c_unfold A))
 | lc_c_fold : forall (A:typ),
     (lc_typ A) ->
     (lc_castop (c_fold A))
 | lc_c_arrow : forall (c1 c2:castop),
     (lc_castop c1) ->
     (lc_castop c2) ->
     (lc_castop (c_arrow c1 c2))
 | lc_c_seq : forall (c1 c2:castop),
     (lc_castop c1) ->
     (lc_castop c2) ->
     (lc_castop (c_seq c1 c2))
 | lc_c_fixc : forall (c:castop),
      ( forall cx , lc_castop  ( open_castop_wrt_castop c (c_var_f cx) )  )  ->
     (lc_castop (c_fixc c)).

Inductive lc_exp : exp -> Prop :=
 | lc_e_var_f : forall (x:termvar),
     (lc_exp (e_var_f x))
 | lc_e_lit : forall (i:int),
     (lc_exp (e_lit i))
 | lc_e_abs : forall (A:typ) (e:exp),
     (lc_typ A) ->
      ( forall x , lc_exp  ( open_exp_wrt_exp e (e_var_f x) )  )  ->
     (lc_exp (e_abs A e))
 | lc_e_app : forall (e1 e2:exp),
     (lc_exp e1) ->
     (lc_exp e2) ->
     (lc_exp (e_app e1 e2))
 | lc_e_cast : forall (c:castop) (e:exp),
     (lc_castop c) ->
     (lc_exp e) ->
     (lc_exp (e_cast c e)).

Fixpoint rev_cast (c:castop) :=
  match c with
  | c_id => c_id
  | c_arrow c1 c2 => c_arrow (rev_cast c1) (rev_cast c2)
  | c_fixc c => c_fixc (rev_cast c)
  | c_unfold t => c_fold t
  | c_fold t => c_unfold t
  | c_seq c1 c2 => c_seq (rev_cast c2) (rev_cast c1)
  | c_var_f x => c_var_f x
  | c_var_b x => c_var_b x
  end.

Fixpoint domA (E : list (atom * atom)) : atoms :=
  match E with
  | nil => {}
  | (X,Y)::E' => singleton X \u singleton Y \u domA E'
  end.

Inductive WFT : tctx -> typ -> Prop :=
 | WFT_top : forall (D:tctx),
     WFT D t_top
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

Inductive WFTmE : ctx -> Prop :=
 | WFTmE_empty :
     WFTmE  nil
 | WFTmE_cons : forall (G:ctx) (x:termvar) (A:typ),
     WFTmE G ->
     WFT  nil  A ->
      ~ AtomSetImpl.In  x  (dom  G )  ->
     WFTmE  (cons ( x , A )  G ) .

Inductive AmberWF : acctx -> Prop :=
 | AWF_nil :
     AmberWF  nil
 | AWF_cons : forall (AE:acctx) (X Y:typevar),
     AmberWF AE ->
      ~ AtomSetImpl.In  X  (domA  AE )  ->
      ~ AtomSetImpl.In  Y  (domA  AE )  ->
      X  <>  Y  ->
     AmberWF  (cons ( X , Y  )  AE ) .

Inductive AmberWFT : acctx -> typ -> Prop :=
 | AWFT_nat : forall (AE:acctx),
     AmberWF AE ->
     AmberWFT AE t_int
 | AWFT_top : forall (AE:acctx),
     AmberWF AE ->
     AmberWFT AE t_top
 | AWFT_varl : forall (AE:acctx) (X Y:typevar),
     AmberWF AE ->
      In ( X ,  Y )  AE  ->
     AmberWFT AE (t_var_f X)
 | AWFT_varr : forall (AE:acctx) (Y X:typevar),
     AmberWF AE ->
      In ( X ,  Y )  AE  ->
     AmberWFT AE (t_var_f Y)
 | AWFT_arrow : forall (AE:acctx) (A1 A2:typ),
     AmberWFT AE A1 ->
     AmberWFT AE A2 ->
     AmberWFT AE (t_arrow A1 A2)
 | AWFT_rec : forall (L:vars) (AE:acctx) (A:typ) (Y:typevar),
      ( forall X , X \notin  L  ->

          (forall Y, Y `notin` L \u singleton X ->
            AmberWFT (cons ( X ,  Y )  AE  )   ( open_typ_wrt_typ A (t_var_f X) )  )  )  ->
     AmberWFT AE (t_mu A).

Inductive AmberSubtyping : acctx -> typ -> typ -> Prop :=
 | ASub_nat : forall (AE:acctx),
     AmberWF AE ->
     AmberSubtyping AE t_int t_int
 | ASub_top : forall (AE:acctx) (A:typ),
     AmberWF AE ->
     AmberWFT AE A ->
     AmberSubtyping AE A t_top
 | ASub_arrow : forall (AE:acctx) (A1 A2 B1 B2:typ),
     AmberSubtyping AE B1 A1 ->
     AmberSubtyping AE A2 B2 ->
     AmberSubtyping AE (t_arrow A1 A2) (t_arrow B1 B2)
 | ASub_var : forall (AE:acctx) (X Y:typevar),
     AmberWF AE ->
      In ( X ,  Y )  AE  ->
     AmberSubtyping AE (t_var_f X) (t_var_f Y)
 | ASub_rec : forall (L:vars) (AE:acctx) (A B:typ),
      ( forall Y , Y \notin  L  ->  ( forall X , X \notin   L  \u {{ Y }}  -> AmberSubtyping  (cons ( X , Y  )  AE )   ( open_typ_wrt_typ A (t_var_f X) )   ( open_typ_wrt_typ B (t_var_f Y) )  )  )  ->
     AmberSubtyping AE (t_mu A) (t_mu B)
 | ASub_self : forall (AE:acctx) (A:typ),
     AmberWF AE ->
     AmberWFT AE (t_mu A) ->
     AmberSubtyping AE (t_mu A) (t_mu A).

Inductive Typing : ctx -> exp -> typ -> Prop :=
 | Typing_int : forall (G:ctx) (i:int),
     WFTmE G ->
     Typing G (e_lit i) t_int
 | Typing_var : forall (G:ctx) (x:termvar) (A:typ),
     WFTmE G ->
      binds  x A G  ->
     Typing G (e_var_f x) A
 | Typing_abs : forall (L:vars) (G:ctx) (A1:typ) (e:exp) (A2:typ),
      ( forall x , x \notin  L  -> Typing  (cons ( x , A1 )  G )   ( open_exp_wrt_exp e (e_var_f x) )  A2 )  ->
     Typing G (e_abs A1 e) (t_arrow A1 A2)
 | Typing_app : forall (G:ctx) (e1 e2:exp) (A2 A1:typ),
     Typing G e1 (t_arrow A1 A2) ->
     Typing G e2 A1 ->
     Typing G (e_app e1 e2) A2
 | Typing_cast : forall (G:ctx) (c:castop) (e:exp) (B A:typ),
     Typing G e A ->
     TypCast  nil   nil  A B c ->
     Typing G (e_cast c e) B
 | Typing_sub : forall (G:ctx) (e:exp) (B A:typ),
     Typing G e A ->
     AmberSubtyping  nil  A B ->
     Typing G e B.

Inductive value : exp -> Prop :=
 | V_lit : forall (i:int),
     value (e_lit i)
 | V_abs : forall (A:typ) (e:exp),
     lc_typ A ->
     lc_exp (e_abs A e) ->
     value  ( (e_abs A e) )
 | V_fold : forall (A:typ) (e:exp),
     lc_typ A ->
     value e ->
     value  ( (e_cast (c_fold A) e) )
 | V_arrow : forall (c1 c2:castop) (e:exp),
     lc_castop c1 ->
     lc_castop c2 ->
     value e ->
     value  ( (e_cast (c_arrow c1 c2) e) ) .

Inductive Reduction : exp -> exp -> Prop :=
 | Red_beta : forall (A:typ) (e e':exp),
     lc_typ A ->
     lc_exp (e_abs A e) ->
     value e' ->
     Reduction (e_app  ( (e_abs A e) )  e')  (open_exp_wrt_exp  e e' )
 | Red_appl : forall (e1 e2 e1':exp),
     lc_exp e2 ->
     Reduction e1 e1' ->
     Reduction (e_app e1 e2) (e_app e1' e2)
 | Red_appr : forall (v1 e2 e2':exp),
     value v1 ->
     Reduction e2 e2' ->
     Reduction (e_app v1 e2) (e_app v1 e2')
 | Red_cast_arr : forall (c1 c2:castop) (e1 e2:exp),
     lc_castop c2 ->
     lc_castop c1 ->
     value e1 ->
     value e2 ->
     Reduction (e_app  ( (e_cast (c_arrow c1 c2) e1) )  e2) (e_cast c2  ( (e_app e1  ( (e_cast  (rev_cast  c1 )  e2) ) ) ) )
 | Red_cast_seq : forall (c1 c2:castop) (e:exp),
     lc_castop c2 ->
     lc_castop c1 ->
     value e ->
     Reduction (e_cast (c_seq c1 c2) e) (e_cast c2  ( (e_cast c1 e) ) )
 | Red_cast : forall (c:castop) (e e':exp),
     lc_castop c ->
     Reduction e e' ->
     Reduction (e_cast c e) (e_cast c e')
 | Red_castelim : forall (A B:typ) (v:exp),
     lc_typ A ->
     lc_typ B ->
     value v ->
     Reduction (e_cast (c_unfold A)  ( (e_cast (c_fold B) v) ) ) v
 | Red_castid : forall (v:exp),
     value v ->
     Reduction (e_cast c_id v) v
 | Red_castfix : forall (c:castop) (e:exp),
     lc_castop (c_fixc c) ->
     value e ->
     Reduction (e_cast (c_fixc c) e) (e_cast  (open_castop_wrt_castop  c   (c_fixc c) )  e).
