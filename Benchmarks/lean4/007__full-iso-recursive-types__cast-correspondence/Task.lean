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
abbrev actx := List (typ × typ)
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

inductive eqe2 : tctx → actx → typ → typ → Prop where
 | e2_assump : ∀ (D : tctx) (H : actx) (A B : typ),
      (A,B) ∈ H →
     WFT D A →
     WFT D B →
     eqe2 D H A B
 | e2_refl : ∀ (D : tctx) (H : actx) (A : typ),
     WFT D A →
     eqe2 D H A A
 | e2_trans : ∀ (D : tctx) (H : actx) (A C B : typ),
     eqe2 D H A B →
     eqe2 D H B C →
     eqe2 D H A C
 | e2_symm : ∀ (D : tctx) (H : actx) (B A : typ),
     eqe2 D H A B →
     eqe2 D H B A
 | e2_fld : ∀ (D : tctx) (H : actx) (A : typ),
     WFT D (t_mu A) →
     eqe2 D H (t_mu A) (open_typ_wrt_typ A (t_mu A))
 | e2_arrfix : ∀ (D : tctx) (H : actx) (A1 A2 B1 B2 : typ),
     eqe2 D (List.cons ((t_arrow A1 A2), (t_arrow B1 B2)) H) A1 B1 →
     eqe2 D (List.cons ((t_arrow A1 A2), (t_arrow B1 B2)) H) A2 B2 →
     eqe2 D H (t_arrow A1 A2) (t_arrow B1 B2)

theorem TypCast_soundness : ∀ D A B c, TypCast D [] A B c → eqe2 D [] A B := by
  sorry

theorem TypCast_completeness : ∀ D A B, eqe2 D [] A B → ∃ c, TypCast D [] A B c := by
  sorry

end IsoRec
