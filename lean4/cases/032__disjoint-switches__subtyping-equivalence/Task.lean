namespace DisjointSwitch
abbrev Atom := Nat
abbrev Atoms := List Atom
inductive typ where
  | t_int | t_top | t_bot | t_arrow (a b : typ) | t_union (a b : typ) | t_and (a b : typ)
  | t_unit | t_prim (n : Atom)
open typ
abbrev envp := List (Atom × typ)
def dom (g : envp) := g.map Prod.fst

inductive wft (PG : envp) : typ  →  Prop where
  | wft_top :
      wft PG t_top
  | wft_bot :
      wft PG t_bot
  | wft_int :
      wft PG t_int
  | wft_arrow : ∀ A B,
      wft PG A  → 
      wft PG B  → 
      wft PG (t_arrow A B)
  | wft_or : ∀ A B,
      wft PG A  → 
      wft PG B  → 
      wft PG (t_union A B)
  | wft_and : ∀ A B,
      wft PG A  → 
      wft PG B  → 
      wft PG (t_and A B)
  | wft_unit :
      wft PG t_unit
  | wft_prim : ∀ i A,
      (i,A) ∈ PG  → 
      wft PG (t_prim i)

inductive okenvp : envp  →  Prop where
  | okenvp_empty :
      okenvp []
  | okenvp_cons : ∀ (PG : envp) (i : Atom),
      okenvp PG  → 
      i ∉ (dom PG)  → 
      okenvp ((i, t_top) :: PG)
  | okenvp_sub : ∀ (PG : envp) (i j : Atom),
      okenvp PG  → 
      wft PG (t_prim j)  → 
      i ∉ (dom PG)  → 
      okenvp ((i, (t_prim j)) :: PG)

inductive declarative_subtyping (PG: envp) : typ  →  typ  →  Prop where
 | DS_refl : ∀ (A : typ),
     okenvp PG  → 
     wft PG A  → 
     declarative_subtyping PG A A
 | DS_trans : ∀ (A C B : typ),
     declarative_subtyping PG A B  → 
     declarative_subtyping PG B C  → 
     declarative_subtyping PG A C
 | DS_top : ∀ (A : typ),
     okenvp PG  → 
     wft PG A  → 
     declarative_subtyping PG A t_top
 | DS_bot : ∀ (A : typ),
     okenvp PG  → 
     wft PG A  → 
     declarative_subtyping PG t_bot A
 | DS_arrow : ∀ (A C B D : typ),
     declarative_subtyping PG B A  → 
     declarative_subtyping PG C D  → 
     declarative_subtyping PG (t_arrow A C) (t_arrow B D)
 | DS_and : ∀ (A B C : typ),
     declarative_subtyping PG A B  → 
     declarative_subtyping PG A C  → 
     declarative_subtyping PG A (t_and B C)
 | DS_andl : ∀ (A B : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG (t_and A B) A
 | DS_andr : ∀ (A B : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG (t_and A B) B
 | DS_or : ∀ (A B C : typ),
     declarative_subtyping PG A C  → 
     declarative_subtyping PG B C  → 
     declarative_subtyping PG (t_union A B) C
 | DS_orl : ∀ (A B : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG A (t_union A B)
 | DS_orr : ∀ (B A : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B  → 
     declarative_subtyping PG B (t_union A B)
 | DS_distArr : ∀ (A B1 B2 : typ),
     okenvp PG  → 
     wft PG A  →  wft PG B1  →  wft PG B2  → 
     declarative_subtyping PG (t_and  (t_arrow A B1)   (t_arrow A B2) ) (t_arrow A (t_and B1 B2))
| DS_distArrU : ∀ (A1 B A2 : typ),
     okenvp PG  → 
     wft PG A1  →  wft PG A2  →  wft PG B  → 
     declarative_subtyping PG (t_and  (t_arrow A1 B)   (t_arrow A2 B) ) (t_arrow (t_union A1 A2) B)
 | DS_distOr : ∀ (A1 B A2 : typ),
     okenvp PG  → 
     wft PG A1  →  wft PG A2  →  wft PG B  → 
     declarative_subtyping PG (t_and  (t_union A1 B)   (t_union A2 B) ) (t_union  (t_and A1 A2)  B)
 | DS_prim : ∀ i A,
     okenvp PG  → 
     (i,A) ∈ PG  → 
     declarative_subtyping PG (t_prim i) A

inductive ordu : typ → Prop where
 | OU_top :
     ordu t_top
 | OU_bot :
     ordu t_bot
 | OU_int :
     ordu t_int
 | OU_arrow : ∀ (A B : typ),
     ordu (t_arrow A B)
 | OU_and : ∀ (A B : typ),
     ordu A →
     ordu B →
     ordu (t_and A B)
 | OU_null :
     ordu t_unit
 | OU_prim : ∀ (i : Atom),
     ordu (t_prim i)

inductive ordi : typ → Prop where
 | OI_top :
     ordi t_top
 | OI_bot :
     ordi t_bot
 | OI_int :
     ordi t_int
 | OI_arrow : ∀ (A B : typ),
     ordu A →
     ordi B →
     ordi (t_arrow A B)
 | OI_or : ∀ (A B : typ),
     ordi A →
     ordi B →
     ordi (t_union A B)
 | OI_null :
     ordi t_unit
 | OI_prim : ∀ (i : Atom),
     ordi (t_prim i)

inductive splu : typ → typ → typ → Prop where
 | SpU_or : ∀ (A B : typ),
     splu (t_union A B) A B
 | SpU_andl : ∀ (A B A1 A2 : typ),
     splu A A1 A2 →
     splu (t_and A B) (t_and A1 B) (t_and A2 B)
 | SpU_andr : ∀ (A B B1 B2 : typ),
     ordu A →
     splu B B1 B2 →
     splu (t_and A B) (t_and A B1) (t_and A B2)

inductive spli : typ → typ → typ → Prop where
 | SpI_and : ∀ (A B : typ),
     spli (t_and A B) A B
 | SpI_arrow : ∀ (A B C D : typ),
     spli B C D →
     spli (t_arrow A B) (t_arrow A C) (t_arrow A D)
 | SpI_arrowUnion : ∀ (A D B C : typ),
     ordi D →
     splu A B C →
     spli (t_arrow A D) (t_arrow B D) (t_arrow C D)
 | SpI_orl : ∀ (A B A1 A2 : typ),
     spli A A1 A2 →
     spli (t_union A B) (t_union A1 B) (t_union A2 B)
 | SpI_orr : ∀ (A B B1 B2 : typ),
     ordi A →
     spli B B1 B2 →
     spli (t_union A B) (t_union A B1) (t_union A B2)

inductive algo_sub : envp → typ → typ → Prop where
 | AS_refl : ∀ PG A,
     okenvp PG →
     wft PG A →
     algo_sub PG A A
 | AS_prim_neq : ∀ PG i A n1 n2,
     okenvp ((i, A) :: PG) →

     i ≠ n1 →
     algo_sub PG (t_prim n1) (t_prim n2) →
     algo_sub (((i, A))::PG) (t_prim n1) (t_prim n2)
 | AS_prim_eq : ∀ PG j n1 n2,
     okenvp (((n1,t_prim j))::PG) →

     algo_sub PG (t_prim j) (t_prim n2) →
     algo_sub (((n1,t_prim j))::PG) (t_prim n1) (t_prim n2)
 | AS_top : ∀ PG (A : typ),
     okenvp PG →
     wft PG A →
     algo_sub PG A t_top
 | AS_bot : ∀ PG (A : typ),
     okenvp PG →
     wft PG A →
     algo_sub PG t_bot A
 | AS_arrow : ∀ PG (A1 A2 B1 B2 : typ),
     algo_sub PG B1 A1 →
     algo_sub PG A2 B2 →
     algo_sub PG (t_arrow A1 A2) (t_arrow B1 B2)
 | AS_and : ∀ PG (A B B1 B2 : typ),
     spli B B1 B2 →
     algo_sub PG A B1 →
     algo_sub PG A B2 →
     algo_sub PG A B
 | AS_andl : ∀ PG (A B A1 A2 : typ),
     wft PG A2 →
     spli A A1 A2 →
     algo_sub PG A1 B →
     algo_sub PG A B
 | AS_andr : ∀ PG (A B A1 A2 : typ),
     wft PG A1 →
     spli A A1 A2 →
     algo_sub PG A2 B →
     algo_sub PG A B
 | AS_or : ∀ PG (A B A1 A2 : typ),
     splu A A1 A2 →
     algo_sub PG A1 B →
     algo_sub PG A2 B →
     algo_sub PG A B
 | AS_orl : ∀ PG (A B B1 B2 : typ),
     wft PG B2 →
     splu B B1 B2 →
     algo_sub PG A B1 →
     algo_sub PG A B
 | AS_orr : ∀ PG (A B B1 B2 : typ),
     wft PG B1 →
     splu B B1 B2 →
     algo_sub PG A B2 →
     algo_sub PG A B


theorem dsub2asub : ∀ G A B, declarative_subtyping G A B ↔ algo_sub G A B := by sorry

theorem decidability : ∀ G A B, algo_sub G A B ∨ ¬ algo_sub G A B := by sorry
end DisjointSwitch
