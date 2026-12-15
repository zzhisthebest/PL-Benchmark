namespace IsoRec

abbrev Atom := Nat
abbrev vars := List Atom
abbrev typevar := Atom
abbrev castvar := Atom

inductive typ where
  | t_var_b (i : Nat) | t_var_f (x : Atom) | t_int
  | t_arrow (a b : typ) | t_mu (a : typ)
open typ

inductive castop where
  | c_var_b (i : Nat) | c_var_f (x : Atom) | c_id
  | c_unfold (a : typ) | c_fold (a : typ)
  | c_arrow (a b : castop) | c_seq (a b : castop) | c_fixc (c : castop)
open castop

abbrev tctx := List (Atom × Unit)
abbrev cctx := List (Atom × (typ × typ))
def dom (e : List (Atom × α)) := e.map Prod.fst
def uniq (e : List (Atom × α)) := (dom e).Nodup

def openTyRec (k : Nat) (u : typ) : typ → typ
  | .t_var_b i => if i < k then .t_var_b i else if i = k then u else .t_var_b (i-1)
  | .t_var_f x => .t_var_f x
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


abbrev termvar := Atom
abbrev int := Nat
abbrev ctx := List (Atom × typ)
inductive exp where
  | e_var_b (i : Nat) | e_var_f (x : termvar) | e_lit (i : int)
  | e_abs (a : typ) (body : exp) | e_app (f a : exp) | e_cast (c : castop) (e : exp)
open exp

def openExpRec (k : Nat) (u : exp) : exp → exp
  | .e_var_b i => if i < k then .e_var_b i else if i = k then u else .e_var_b (i-1)
  | .e_var_f x => .e_var_f x
  | .e_lit i => .e_lit i
  | .e_abs a e => .e_abs a (openExpRec (k+1) u e)
  | .e_app f a => .e_app (openExpRec k u f) (openExpRec k u a)
  | .e_cast c e => .e_cast c (openExpRec k u e)
def open_exp_wrt_exp (e u : exp) := openExpRec 0 u e

inductive lc_typ : typ → Prop where
 | lc_t_var_f : ∀ (X : typevar),
     (lc_typ (t_var_f X))
 | lc_t_int :
     (lc_typ t_int)
 | lc_t_arrow : ∀ (A B : typ),
     (lc_typ A) →
     (lc_typ B) →
     (lc_typ (t_arrow A B))
 | lc_t_mu : ∀ (A : typ),
      ( ∀ X , lc_typ ( open_typ_wrt_typ A (t_var_f X) ) ) →
     (lc_typ (t_mu A))

inductive lc_castop : castop → Prop where
 | lc_c_var_f : ∀ (cx : castvar),
     (lc_castop (c_var_f cx))
 | lc_c_id :
     (lc_castop c_id)
 | lc_c_unfold : ∀ (A : typ),
     (lc_typ A) →
     (lc_castop (c_unfold A))
 | lc_c_fold : ∀ (A : typ),
     (lc_typ A) →
     (lc_castop (c_fold A))
 | lc_c_arrow : ∀ (c1 c2 : castop),
     (lc_castop c1) →
     (lc_castop c2) →
     (lc_castop (c_arrow c1 c2))
 | lc_c_seq : ∀ (c1 c2 : castop),
     (lc_castop c1) →
     (lc_castop c2) →
     (lc_castop (c_seq c1 c2))
 | lc_c_fixc : ∀ (c : castop),
      ( ∀ cx , lc_castop ( open_castop_wrt_castop c (c_var_f cx) ) ) →
     (lc_castop (c_fixc c))

inductive lc_exp : exp → Prop where
 | lc_e_var_f : ∀ (x : termvar),
     (lc_exp (e_var_f x))
 | lc_e_lit : ∀ (i : int),
     (lc_exp (e_lit i))
 | lc_e_abs : ∀ (A : typ) (e : exp),
     (lc_typ A) →
      ( ∀ x , lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) →
     (lc_exp (e_abs A e))
 | lc_e_app : ∀ (e1 e2 : exp),
     (lc_exp e1) →
     (lc_exp e2) →
     (lc_exp (e_app e1 e2))
 | lc_e_cast : ∀ (c : castop) (e : exp),
     (lc_castop c) →
     (lc_exp e) →
     (lc_exp (e_cast c e))


def rev_cast : castop → castop
  | .c_id => .c_id
  | .c_arrow a b => .c_arrow (rev_cast a) (rev_cast b)
  | .c_fixc c => .c_fixc (rev_cast c)
  | .c_unfold t => .c_fold t
  | .c_fold t => .c_unfold t
  | .c_seq a b => .c_seq (rev_cast b) (rev_cast a)
  | .c_var_f x => .c_var_f x
  | .c_var_b i => .c_var_b i

inductive WFT : tctx → typ → Prop where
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

inductive WFTmE : ctx → Prop where
 | WFTmE_empty :
     WFTmE []
 | WFTmE_List.cons : ∀ (G : ctx) (x : termvar) (A : typ),
     WFTmE G →
     WFT [] A →
      x ∉ dom G →
     WFTmE (List.cons ( x , A ) G ) 

inductive value : exp → Prop where
 | V_lit : ∀ (i : int),
     value (e_lit i)
 | V_abs : ∀ (A : typ) (e : exp),
     lc_typ A →
     lc_exp (e_abs A e) →
     value ( (e_abs A e) )
 | V_fold : ∀ (A : typ) (e : exp),
     lc_typ A →
     value e →
     value ( (e_cast (c_fold A) e) )
 | V_arrow : ∀ (c1 c2 : castop) (e : exp),
     lc_castop c1 →
     lc_castop c2 →
     value e →
     value ( (e_cast (c_arrow c1 c2) e) ) 

inductive Reduction : exp → exp → Prop where
 | Red_beta : ∀ (A : typ) (e e' : exp),
     lc_typ A →
     lc_exp (e_abs A e) →
     value e' →
     Reduction (e_app ( (e_abs A e) ) e') (open_exp_wrt_exp e e' )
 | Red_appl : ∀ (e1 e2 e1' : exp),
     lc_exp e2 →
     Reduction e1 e1' →
     Reduction (e_app e1 e2) (e_app e1' e2)
 | Red_appr : ∀ (v1 e2 e2' : exp),
     value v1 →
     Reduction e2 e2' →
     Reduction (e_app v1 e2) (e_app v1 e2')
 | Red_cast_arr : ∀ (c1 c2 : castop) (e1 e2 : exp),
     lc_castop c2 →
     lc_castop c1 →
     value e1 →
     value e2 →
     Reduction (e_app ( (e_cast (c_arrow c1 c2) e1) ) e2) (e_cast c2 ( (e_app e1 ( (e_cast (rev_cast c1 ) e2) ) ) ) )
 | Red_cast_seq : ∀ (c1 c2 : castop) (e : exp),
     lc_castop c2 →
     lc_castop c1 →
     value e →
     Reduction (e_cast (c_seq c1 c2) e) (e_cast c2 ( (e_cast c1 e) ) )
 | Red_cast : ∀ (c : castop) (e e' : exp),
     lc_castop c →
     Reduction e e' →
     Reduction (e_cast c e) (e_cast c e')
 | Red_castelim : ∀ (A : typ) (v : exp),
     lc_typ A →
     value v →
     Reduction (e_cast (c_unfold A) ( (e_cast (c_fold A) v) ) ) v
 | Red_castid : ∀ (v : exp),
     value v →
     Reduction (e_cast c_id v) v
 | Red_castfix : ∀ (c : castop) (e : exp),
     lc_castop (c_fixc c) →
     value e →
     Reduction (e_cast (c_fixc c) e) (e_cast (open_castop_wrt_castop c (c_fixc c) ) e)

inductive EquiTypingC : ctx → exp → typ → exp → Prop where
 | ECTyping_int : ∀ (G : ctx) (i : int),
     WFTmE G →
     EquiTypingC G (e_lit i) t_int (e_lit i)
 | ECTyping_var : ∀ (G : ctx) (x : termvar) (A : typ),
     WFTmE G →
      (x,A) ∈ G →
     EquiTypingC G (e_var_f x) A (e_var_f x)
 | ECTyping_abs : ∀ (L : vars) (G : ctx) (A1 : typ) (e : exp) (A2 : typ) (e' : exp),
      ( ∀ x , x ∉ L → EquiTypingC (List.cons ( x , A1 ) G ) ( open_exp_wrt_exp e (e_var_f x) ) A2 ( open_exp_wrt_exp e' (e_var_f x) ) ) →
     EquiTypingC G (e_abs A1 e) (t_arrow A1 A2) (e_abs A1 e')
 | ECTyping_app : ∀ (G : ctx) (e1 e2 : exp) (A2 : typ) (e1' e2' : exp) (A1 : typ),
     EquiTypingC G e1 (t_arrow A1 A2) e1' →
     EquiTypingC G e2 A1 e2' →
     EquiTypingC G (e_app e1 e2) A2 (e_app e1' e2')
 | ECTyping_eq : ∀ (G : ctx) (e : exp) (B : typ) (c : castop) (e' : exp) (A : typ),
     EquiTypingC G e A e' →
     TypCast [] [] A B c →
     EquiTypingC G e B (e_cast c e')

inductive Steps : exp → exp → Prop where
  | step : Reduction a b → Steps a b
  | refl : Steps a a
  | trans : Steps a b → Steps b c → Steps a c

def terminate (e : exp) : Prop := ∃ v, value v ∧ Steps e v
def diverge (e : exp) : Prop := ¬ ∃ v, value v ∧ Steps e v

theorem behavior_equiv (e : exp) (t : typ) (e' : exp) :
    EquiTypingC [] e t e' →
    (terminate e ↔ terminate e') ∧ (diverge e ↔ diverge e') := by sorry

end IsoRec
