namespace IsoRec

abbrev Atom := Nat
abbrev vars := List Atom
abbrev typevar := Atom
abbrev castvar := Atom

inductive typ where
  | t_var_b (i : Nat) | t_var_f (x : Atom) | t_int | t_top
  | t_arrow (a b : typ) | t_mu (a : typ)
open typ

inductive castop where
  | c_var_b (i : Nat) | c_var_f (x : Atom) | c_id
  | c_unfold (a : typ) | c_fold (a : typ)
  | c_arrow (a b : castop) | c_seq (a b : castop) | c_fixc (c : castop)
open castop

abbrev tctx := List (Atom × Unit)
abbrev acctx := List (Atom × Atom)
abbrev ctx := List (Atom × typ)
abbrev termvar := Atom
abbrev cctx := List (Atom × (typ × typ))
def dom (e : List (Atom × α)) := e.map Prod.fst
def uniq (e : List (Atom × α)) := (dom e).Nodup

def openTyRec (k : Nat) (u : typ) : typ → typ
  | .t_var_b i => if i < k then .t_var_b i else if i = k then u else .t_var_b (i-1)
  | .t_var_f x => .t_var_f x
  | .t_top => .t_top
  | .t_int => .t_int
  | .t_arrow a b => .t_arrow (openTyRec k u a) (openTyRec k u b)
  | .t_mu a => .t_mu (openTyRec (k+1) u a)
def open_typ_wrt_typ (a b : typ) := openTyRec 0 b a

def openCastRec (k : Nat) (u : castop) : castop → castop
  | .c_var_b i => if i < k then .c_var_b i else if i = k then u else .c_var_b (i-1)
  | .c_var_f x => .c_var_f x
  | .c_id => .c_id
  | .c_unfold a => .c_unfold a
  | .c_fold a => .c_fold a
  | .c_arrow a b => .c_arrow (openCastRec k u a) (openCastRec k u b)
  | .c_seq a b => .c_seq (openCastRec k u a) (openCastRec k u b)
  | .c_fixc a => .c_fixc (openCastRec (k+1) u a)
def open_castop_wrt_castop (a b : castop) := openCastRec 0 b a

inductive WFT : tctx → typ → Prop where
 | WFT_top (D : tctx) : WFT D t_top
 | WFT_int : ∀ (D : tctx),
     WFT D t_int
 | WFT_var : ∀ (D : tctx) (X : typevar),
      X ∈ (dom D) →
     WFT D (t_var_f X)
 | WFT_arrow : ∀ (D : tctx) (A B : typ),
     WFT D A →
     WFT D B →
     WFT D (t_arrow A B)
 | WFT_rec : ∀ (L : vars) (D : tctx) (A : typ),
      (∀ X, X ∉ L → WFT (List.cons (X,()) D) (open_typ_wrt_typ A (t_var_f X))) →
     WFT D (t_mu A)

inductive TypCast : tctx → cctx → typ → typ → castop → Prop where
 | TCast_id : ∀ (D : tctx) (E : cctx) (A : typ),
     WFT D A →
      uniq E →
     TypCast D E A A c_id
 | TCast_arrow : ∀ (D : tctx) (E : cctx) (A1 B1 A2 B2 : typ) (c1 c2 : castop),
     TypCast D E A1 A2 c1 →
     TypCast D E B1 B2 c2 →
     TypCast D E (t_arrow A1 B1) (t_arrow A2 B2) (c_arrow c1 c2)
 | TCast_unfold : ∀ (D : tctx) (E : cctx) (A : typ),
     WFT D (t_mu A) →
      uniq E →
     TypCast D E (t_mu A) (open_typ_wrt_typ A (t_mu A)) (c_unfold (t_mu A))
 | TCast_fold : ∀ (D : tctx) (E : cctx) (A : typ),
     WFT D (t_mu A) →
      uniq E →
     TypCast D E (open_typ_wrt_typ A (t_mu A)) (t_mu A) (c_fold (t_mu A))
 | TCast_seq : ∀ (D : tctx) (E : cctx) (A C : typ) (c1 c2 : castop) (B : typ),
     TypCast D E A B c1 →
     TypCast D E B C c2 →
     TypCast D E A C (c_seq c1 c2)
 | TCast_var : ∀ (D : tctx) (E : cctx) (A B : typ) (cx : castvar),
     WFT D A →
     WFT D B →
      uniq E →
      (cx, A, B) ∈ E →
     TypCast D E A B (c_var_f cx)
 | TCast_fix : ∀ (L : vars) (D : tctx) (E : cctx) (A1 B1 A2 B2 : typ) (c1 c2 : castop),
      (∀ cx, cx ∉ L → TypCast D (List.cons (cx, ((t_arrow A1 B1), (t_arrow A2 B2))) E) A1 A2 (open_castop_wrt_castop c1 (c_var_f cx))) →
      (∀ cx, cx ∉ L → TypCast D (List.cons (cx, ((t_arrow A1 B1), (t_arrow A2 B2))) E) B1 B2 (open_castop_wrt_castop c2 (c_var_f cx))) →
     TypCast D E (t_arrow A1 B1) (t_arrow A2 B2) (c_fixc (c_arrow c1 c2))

inductive exp where
  | e_var_b : Nat → exp
  | e_var_f : Atom → exp
  | e_lit : Nat → exp
  | e_abs : typ → exp → exp
  | e_app : exp → exp → exp
  | e_cast : castop → exp → exp
open exp

def openExpRec (k : Nat) (u : exp) : exp → exp
  | e_var_b i => if i < k then e_var_b i else if i = k then u else e_var_b (i-1)
  | e_var_f x => e_var_f x
  | e_lit n => e_lit n
  | e_abs A e => e_abs A (openExpRec (k+1) u e)
  | e_app e f => e_app (openExpRec k u e) (openExpRec k u f)
  | e_cast c e => e_cast c (openExpRec k u e)
def open_exp_wrt_exp (body arg : exp) := openExpRec 0 arg body

inductive lc_typ : typ → Prop where
  | lc_t_var_f : ∀ (X:typevar),
     (lc_typ (t_var_f X))
  | lc_t_int :
     (lc_typ t_int)
  | lc_t_top :
     (lc_typ t_top)
  | lc_t_arrow : ∀ (A B:typ),
     (lc_typ A) →
     (lc_typ B) →
     (lc_typ (t_arrow A B))
  | lc_t_mu : ∀ (A:typ),
     ( ∀ X , lc_typ ( open_typ_wrt_typ A (t_var_f X) ) ) →
     (lc_typ (t_mu A))

inductive lc_castop : castop → Prop where
  | lc_c_var_f : ∀ (cx:castvar),
     (lc_castop (c_var_f cx))
  | lc_c_id :
     (lc_castop c_id)
  | lc_c_unfold : ∀ (A:typ),
     (lc_typ A) →
     (lc_castop (c_unfold A))
  | lc_c_fold : ∀ (A:typ),
     (lc_typ A) →
     (lc_castop (c_fold A))
  | lc_c_arrow : ∀ (c1 c2:castop),
     (lc_castop c1) →
     (lc_castop c2) →
     (lc_castop (c_arrow c1 c2))
  | lc_c_seq : ∀ (c1 c2:castop),
     (lc_castop c1) →
     (lc_castop c2) →
     (lc_castop (c_seq c1 c2))
  | lc_c_fixc : ∀ (c:castop),
     ( ∀ cx , lc_castop ( open_castop_wrt_castop c (c_var_f cx) ) ) →
     (lc_castop (c_fixc c))

inductive lc_exp : exp → Prop where
  | lc_e_var_f : ∀ (x:termvar),
     (lc_exp (e_var_f x))
  | lc_e_lit : ∀ (i:Nat),
     (lc_exp (e_lit i))
  | lc_e_abs : ∀ (A:typ) (e:exp),
     (lc_typ A) →
     ( ∀ x , lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) →
     (lc_exp (e_abs A e))
  | lc_e_app : ∀ (e1 e2:exp),
     (lc_exp e1) →
     (lc_exp e2) →
     (lc_exp (e_app e1 e2))
  | lc_e_cast : ∀ (c:castop) (e:exp),
     (lc_castop c) →
     (lc_exp e) →
     (lc_exp (e_cast c e))


def rev_cast : castop → castop
  | c_id => c_id
  | c_arrow c d => c_arrow (rev_cast c) (rev_cast d)
  | c_fixc c => c_fixc (rev_cast c)
  | c_unfold a => c_fold a
  | c_fold a => c_unfold a
  | c_seq c d => c_seq (rev_cast d) (rev_cast c)
  | c_var_f x => c_var_f x
  | c_var_b x => c_var_b x

def domA : acctx → List Atom
  | [] => []
  | (x,y)::l => x :: y :: domA l

def notIn (x : Atom) (l : List Atom) := x ∉ l
def binds (x : Atom) (A : typ) (G : ctx) := (x,A) ∈ G

inductive WFTmE : ctx → Prop where
  | WFTmE_empty :
     WFTmE []
  | WFTmE_cons : ∀ (G:ctx) (x:termvar) (A:typ),
     WFTmE G →
     WFT [] A →
     notIn x (dom G ) →
     WFTmE (List.cons ( x , A ) G )

inductive AmberWF : acctx → Prop where
  | AWF_nil :
     AmberWF []
  | AWF_cons : ∀ (AE:acctx) (X Y:typevar),
     AmberWF AE →
     notIn X (domA AE ) →
     notIn Y (domA AE ) →
     X ≠ Y →
     AmberWF (List.cons ( X , Y ) AE )

inductive AmberWFT : acctx → typ → Prop where
  | AWFT_nat : ∀ (AE:acctx),
     AmberWF AE →
     AmberWFT AE t_int
  | AWFT_top : ∀ (AE:acctx),
     AmberWF AE →
     AmberWFT AE t_top
  | AWFT_varl : ∀ (AE:acctx) (X Y:typevar),
     AmberWF AE →
     (X,Y) ∈ AE →
     AmberWFT AE (t_var_f X)
  | AWFT_varr : ∀ (AE:acctx) (Y X:typevar),
     AmberWF AE →
     (X,Y) ∈ AE →
     AmberWFT AE (t_var_f Y)
  | AWFT_arrow : ∀ (AE:acctx) (A1 A2:typ),
     AmberWFT AE A1 →
     AmberWFT AE A2 →
     AmberWFT AE (t_arrow A1 A2)
  | AWFT_rec : ∀ (L:vars) (AE:acctx) (A:typ) (Y:typevar),
     ( ∀ X , X ∉ L →

     (∀ Y, Y ∉ (X :: L) →
     AmberWFT (List.cons ( X , Y ) AE ) ( open_typ_wrt_typ A (t_var_f X) ) ) ) →
     AmberWFT AE (t_mu A)

inductive AmberSubtyping : acctx → typ → typ → Prop where
  | ASub_nat : ∀ (AE:acctx),
     AmberWF AE →
     AmberSubtyping AE t_int t_int
  | ASub_top : ∀ (AE:acctx) (A:typ),
     AmberWF AE →
     AmberWFT AE A →
     AmberSubtyping AE A t_top
  | ASub_arrow : ∀ (AE:acctx) (A1 A2 B1 B2:typ),
     AmberSubtyping AE B1 A1 →
     AmberSubtyping AE A2 B2 →
     AmberSubtyping AE (t_arrow A1 A2) (t_arrow B1 B2)
  | ASub_var : ∀ (AE:acctx) (X Y:typevar),
     AmberWF AE →
     (X,Y) ∈ AE →
     AmberSubtyping AE (t_var_f X) (t_var_f Y)
  | ASub_rec : ∀ (L:vars) (AE:acctx) (A B:typ),
     ( ∀ Y , Y ∉ L → ( ∀ X , X ∉ (Y :: L) → AmberSubtyping (List.cons ( X , Y ) AE ) ( open_typ_wrt_typ A (t_var_f X) ) ( open_typ_wrt_typ B (t_var_f Y) ) ) ) →
     AmberSubtyping AE (t_mu A) (t_mu B)
  | ASub_self : ∀ (AE:acctx) (A:typ),
     AmberWF AE →
     AmberWFT AE (t_mu A) →
     AmberSubtyping AE (t_mu A) (t_mu A)

inductive Typing : ctx → exp → typ → Prop where
  | Typing_int : ∀ (G:ctx) (i:Nat),
     WFTmE G →
     Typing G (e_lit i) t_int
  | Typing_var : ∀ (G:ctx) (x:termvar) (A:typ),
     WFTmE G →
     binds x A G →
     Typing G (e_var_f x) A
  | Typing_abs : ∀ (L:vars) (G:ctx) (A1:typ) (e:exp) (A2:typ),
     ( ∀ x , x ∉ L → Typing (List.cons ( x , A1 ) G ) ( open_exp_wrt_exp e (e_var_f x) ) A2 ) →
     Typing G (e_abs A1 e) (t_arrow A1 A2)
  | Typing_app : ∀ (G:ctx) (e1 e2:exp) (A2 A1:typ),
     Typing G e1 (t_arrow A1 A2) →
     Typing G e2 A1 →
     Typing G (e_app e1 e2) A2
  | Typing_cast : ∀ (G:ctx) (c:castop) (e:exp) (B A:typ),
     Typing G e A →
     TypCast [] [] A B c →
     Typing G (e_cast c e) B
  | Typing_sub : ∀ (G:ctx) (e:exp) (B A:typ),
     Typing G e A →
     AmberSubtyping [] A B →
     Typing G e B

inductive value : exp → Prop where
  | V_lit : ∀ (i:Nat),
     value (e_lit i)
  | V_abs : ∀ (A:typ) (e:exp),
     lc_typ A →
     lc_exp (e_abs A e) →
     value ( (e_abs A e) )
  | V_fold : ∀ (A:typ) (e:exp),
     lc_typ A →
     value e →
     value ( (e_cast (c_fold A) e) )
  | V_arrow : ∀ (c1 c2:castop) (e:exp),
     lc_castop c1 →
     lc_castop c2 →
     value e →
     value ( (e_cast (c_arrow c1 c2) e) )

inductive Reduction : exp → exp → Prop where
  | Red_beta : ∀ (A:typ) (e e':exp),
     lc_typ A →
     lc_exp (e_abs A e) →
     value e' →
     Reduction (e_app ( (e_abs A e) ) e') (open_exp_wrt_exp e e' )
  | Red_appl : ∀ (e1 e2 e1':exp),
     lc_exp e2 →
     Reduction e1 e1' →
     Reduction (e_app e1 e2) (e_app e1' e2)
  | Red_appr : ∀ (v1 e2 e2':exp),
     value v1 →
     Reduction e2 e2' →
     Reduction (e_app v1 e2) (e_app v1 e2')
  | Red_cast_arr : ∀ (c1 c2:castop) (e1 e2:exp),
     lc_castop c2 →
     lc_castop c1 →
     value e1 →
     value e2 →
     Reduction (e_app ( (e_cast (c_arrow c1 c2) e1) ) e2) (e_cast c2 ( (e_app e1 ( (e_cast (rev_cast c1 ) e2) ) ) ) )
  | Red_cast_seq : ∀ (c1 c2:castop) (e:exp),
     lc_castop c2 →
     lc_castop c1 →
     value e →
     Reduction (e_cast (c_seq c1 c2) e) (e_cast c2 ( (e_cast c1 e) ) )
  | Red_cast : ∀ (c:castop) (e e':exp),
     lc_castop c →
     Reduction e e' →
     Reduction (e_cast c e) (e_cast c e')
  | Red_castelim : ∀ (A B:typ) (v:exp),
     lc_typ A →
     lc_typ B →
     value v →
     Reduction (e_cast (c_unfold A) ( (e_cast (c_fold B) v) ) ) v
  | Red_castid : ∀ (v:exp),
     value v →
     Reduction (e_cast c_id v) v
  | Red_castfix : ∀ (c:castop) (e:exp),
     lc_castop (c_fixc c) →
     value e →
     Reduction (e_cast (c_fixc c) e) (e_cast (open_castop_wrt_castop c (c_fixc c) ) e)


theorem preservation (e : exp) (T : typ) : Typing [] e T → ∀ e', Reduction e e' → Typing [] e' T := by
  sorry

theorem progress (e : exp) (T : typ) : Typing [] e T → value e ∨ ∃ e', Reduction e e' := by
  sorry
end IsoRec
