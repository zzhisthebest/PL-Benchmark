namespace NeColus

abbrev i := Nat
inductive co where
  | co_id | co_trans (c d : co) | co_top | co_arr (c d : co)
  | co_pair (c d : co) | co_proj1 | co_proj2 | co_distArr
  | co_distRcd (l : i) | co_rcd (l : i) (c : co) | co_topArr | co_topRcd (l : i)
open co

inductive styp where
  | styp_top | styp_nat | styp_and (a b : styp) | styp_arrow (a b : styp)
  | styp_rcd (l : i) (a : styp)
open styp
inductive st where
  | st_ty (a : styp) | st_la (l : i)
open st
abbrev ls := List st

def calAnd : ls → co
  | [] => co_id
  | st_ty _ :: fs => co_trans (co_arr co_id (calAnd fs)) co_distArr
  | st_la l :: fs => co_trans (co_rcd l (calAnd fs)) (co_distRcd l)

def calTop : ls → co
  | [] => co_top
  | st_ty _ :: fs => co_trans (co_arr co_id (calTop fs)) (co_trans (co_arr co_top co_top) (co_trans co_topArr co_top))
  | st_la l :: fs => co_trans (co_rcd l (calTop fs)) (co_topRcd l)

inductive sub : styp → styp → co → Prop where
 | S_refl :
     sub A A co_id
 | S_trans :
     sub A2 A3 c1 →
     sub A1 A2 c2 →
     sub A1 A3 (co_trans c1 c2)
 | S_top :
     sub A styp_top co_top
 | S_topArr :
     sub styp_top (styp_arrow styp_top styp_top) co_topArr
 | S_topRcd :
     sub styp_top (styp_rcd l styp_top) (co_topRcd l)
 | S_arr :
     sub B1 A1 c1 →
     sub A2 B2 c2 →
     sub (styp_arrow A1 A2) (styp_arrow B1 B2) (co_arr c1 c2)
 | S_and :
     sub A1 A2 c1 →
     sub A1 A3 c2 →
     sub A1 (styp_and A2 A3) (co_pair c1 c2)
 | S_andl :
     sub (styp_and A1 A2) A1 co_proj1
 | S_andr :
     sub (styp_and A1 A2) A2 co_proj2
 | S_distArr :
     sub (styp_and  (styp_arrow A1 A2)   (styp_arrow A1 A3) ) (styp_arrow A1 (styp_and A2 A3)) co_distArr
 | S_rcd :
     sub A B c →
     sub (styp_rcd l A) (styp_rcd l B) (co_rcd l c)
 | S_distRcd :
     sub (styp_and (styp_rcd l A) (styp_rcd l B)) (styp_rcd l (styp_and A B)) (co_distRcd l)

inductive ASub : ls → styp → styp → co → Prop where
 | A_nat :
     ASub  []  styp_nat styp_nat co_id
 | A_rcdNat :
     ASub fs A styp_nat c →
     ASub  (List.cons (st_la  l )  fs )  (styp_rcd l A) styp_nat (co_rcd l c)
 | A_rcd :
     ASub  ( fs  ++ (List.cons (st_la  l ) []))  A B c →
     ASub fs A (styp_rcd l B) c
 | A_top :
     ASub fs A styp_top (co_trans  (calTop  fs )  co_top)
 | A_and :
     ASub fs A B1 c1 →
     ASub fs A B2 c2 →
     ASub fs A (styp_and B1 B2) (co_trans  (calAnd  fs )  (co_pair c1 c2))
 | A_arr :
     ASub  ( fs  ++ (List.cons (st_ty  B1 ) []))  A B2 c →
     ASub fs A (styp_arrow B1 B2) c
 | A_andN1 :
     ASub fs A1 styp_nat c →
     ASub fs (styp_and A1 A2) styp_nat (co_trans c co_proj1)
 | A_andN2 :
     ASub fs A2 styp_nat c →
     ASub fs (styp_and A1 A2) styp_nat (co_trans c co_proj2)
 | A_arrNat :
     ASub  []  A A1 c1 →
     ASub fs A2 styp_nat c2 →
     ASub  (List.cons (st_ty  A )  fs )  (styp_arrow A1 A2) styp_nat (co_arr c1 c2)

def applyfs (fs : ls) (a : styp) := fs.foldr (fun el acc =>
  match el with
  | st_ty t => styp_arrow t acc
  | st_la l => styp_rcd l acc) a

theorem ASub2sub : ∀ fs a b c, ASub fs a b c → sub a (applyfs fs b) c := by
  sorry

theorem sub2ASub : ∀ a b c, sub a b c → ∃ c', ASub [] a b c' := by
  sorry

end NeColus
