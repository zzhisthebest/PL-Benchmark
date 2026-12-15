namespace Merges
abbrev Atom := Nat
inductive typ where
  | t_int : typ
  | t_top : typ
  | t_arrow : typ → typ → typ
  | t_and : typ → typ → typ
open typ

inductive exp where
  | e_var_b : Nat → exp
  | e_var_f : Atom → exp
  | e_top : exp
  | e_lit : Nat → exp
  | e_abs : typ → exp → typ → exp
  | e_fixpoint : exp → typ → exp
  | e_app : exp → exp → exp
  | e_merge : exp → exp → exp
  | e_anno : exp → typ → exp
open exp

def open_exp_wrt_exp_rec (k : Nat) (e_5 : exp) : exp → exp
  | e_var_b j => if j < k then e_var_b j else if j = k then e_5 else e_var_b (Nat.pred j)
  | e_var_f x => e_var_f x
  | e_top => e_top
  | e_lit i5 => e_lit i5
  | e_abs A e B => e_abs A (open_exp_wrt_exp_rec (k+1) e_5 e) B
  | e_fixpoint e A => e_fixpoint (open_exp_wrt_exp_rec (k+1) e_5 e) A
  | e_app e1 e2 => e_app (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | e_merge e1 e2 => e_merge (open_exp_wrt_exp_rec k e_5 e1) (open_exp_wrt_exp_rec k e_5 e2)
  | e_anno e A => e_anno (open_exp_wrt_exp_rec k e_5 e) A
def open_exp_wrt_exp (body arg : exp) := open_exp_wrt_exp_rec 0 arg body

abbrev ctx := List (Atom × typ)
def uniq (g : ctx) := (g.map Prod.fst).Nodup
def binds (x : Atom) (A : typ) (g : ctx) := (x,A) ∈ g

inductive lc_exp : exp → Prop where
  | lc_e_var_f : ∀ (x:Atom),
      (lc_exp (e_var_f x))
  | lc_e_top : (lc_exp e_top)
  | lc_e_lit : ∀ (i5:Nat),
      (lc_exp (e_lit i5))
  | lc_e_abs : ∀ (A:typ) (e:exp) (B:typ),
      ( ∀ x , lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) →
      (lc_exp (e_abs A e B))
  | lc_e_fixpoint : ∀ (e:exp) (A:typ),
      ( ∀ x , lc_exp ( open_exp_wrt_exp e (e_var_f x) ) ) →
      (lc_exp (e_fixpoint e A))
  | lc_e_app : ∀ (e1 e2:exp),
      (lc_exp e1) →
      (lc_exp e2) →
      (lc_exp (e_app e1 e2))
  | lc_e_merge : ∀ (e1 e2:exp),
      (lc_exp e1) →
      (lc_exp e2) →
      (lc_exp (e_merge e1 e2))
  | lc_e_anno : ∀ (e:exp) (A:typ),
      (lc_exp e) →
      (lc_exp (e_anno e A))

inductive value : exp → Prop where
  | value_unit : value e_top
  | value_lit : ∀ (i5:Nat),
      value (e_lit i5)
  | value_anno : ∀ (A:typ) (e:exp) (B:typ),
      lc_exp (e_abs A e B) →
      value (e_abs A e B)
  | value_merge : ∀ (v1 v2:exp),
      value v1 →
      value v2 →
      value (e_merge v1 v2)

inductive topLike : typ → Prop where
  | TL_top : topLike t_top
  | TL_and : ∀ (A B:typ),
      topLike A →
      topLike B →
      topLike (t_and A B)
  | TL_arr : ∀ (A B:typ),
      topLike B →
      topLike (t_arrow A B)

inductive ord : typ → Prop where
  | O_top : ord t_top
  | O_int : ord t_int
  | O_arrow : ∀ (A B:typ),
      ord (t_arrow A B)

inductive sub : typ → typ → Prop where
  | S_z : sub t_int t_int
  | S_top : ∀ (A:typ),
      sub A t_top
  | S_toparr : ∀ (A B1 B2:typ),
      sub t_top B2 →
      sub A (t_arrow B1 B2)
  | S_arr : ∀ (A1 A2 B1 B2:typ),
      sub B1 A1 →
      sub A2 B2 →
      sub (t_arrow A1 A2) (t_arrow B1 B2)
  | S_andl1 : ∀ (A1 A2 A3:typ),
      sub A1 A3 →
      sub (t_and A1 A2) A3
  | S_andl2 : ∀ (A1 A2 A3:typ),
      sub A2 A3 →
      sub (t_and A1 A2) A3
  | S_andr : ∀ (A1 A2 A3:typ),
      sub A1 A2 →
      sub A1 A3 →
      sub A1 (t_and A2 A3)

inductive TypedReduce : exp → typ → exp → Prop where
 | TReduce_lit : ∀ (i5:Nat),
     TypedReduce (e_lit i5) t_int (e_lit i5)
 | TReduce_top : ∀ (v:exp),
     lc_exp v →
     TypedReduce v t_top e_top
 | TReduce_toparr : ∀ (v:exp) (A B:typ),
     lc_exp v →
     topLike B →
     TypedReduce v (t_arrow A B) (e_abs t_top e_top B)
 | TReduce_arrow : ∀ (A:typ) (e:exp) (B C D:typ),
     lc_exp (e_abs A e B) →
      Not ( topLike D )  →
     sub C A →
     sub B D →
     TypedReduce (e_abs A e B)  (t_arrow C D)  (e_abs A e D)
 | TReduce_mergevl : ∀ (v1 v2:exp) (A:typ) (v1':exp),
     lc_exp v2 →
     TypedReduce v1 A v1' →
     ord A →
     TypedReduce (e_merge v1 v2) A v1'
 | TReduce_mergevr : ∀ (v1 v2:exp) (A:typ) (v2':exp),
     lc_exp v1 →
     TypedReduce v2 A v2' →
     ord A →
     TypedReduce (e_merge v1 v2) A v2'
 | TReduce_and : ∀ (v:exp) (A B:typ) (v1 v2:exp),
     TypedReduce v A v1 →
     TypedReduce v B v2 →
     TypedReduce v (t_and A B) (e_merge v1 v2)

inductive step : exp → exp → Prop where
  | Step_beta : ∀ (A:typ) (e:exp) (D:typ) (v v':exp),
      lc_exp (e_abs A e D) →
      value v →
      TypedReduce v A v' →
      step (e_app ( (e_abs A e D) ) v) (e_anno ( (open_exp_wrt_exp e v' ) ) D)
  | Step_annov : ∀ (v:exp) (A:typ) (v':exp),
      value v →
      TypedReduce v A v' →
      step (e_anno v A) v'
  | Step_appl : ∀ (e1 e2 e1':exp),
      lc_exp e2 →
      step e1 e1' →
      step (e_app e1 e2) (e_app e1' e2)
  | Step_appr : ∀ (v1 e2 e2':exp),
      value v1 →
      step e2 e2' →
      step (e_app v1 e2) (e_app v1 e2')
  | Step_mergel : ∀ (e1 e2 e1':exp),
      lc_exp e2 →
      step e1 e1' →
      step (e_merge e1 e2) (e_merge e1' e2)
  | Step_merger : ∀ (v1 e2 e2':exp),
      value v1 →
      step e2 e2' →
      step (e_merge v1 e2) (e_merge v1 e2')
  | Step_anno : ∀ (e:exp) (A:typ) (e':exp),
      step e e' →
      step (e_anno e A) (e_anno e' A)
  | Step_fix : ∀ (e:exp) (A:typ),
      lc_exp (e_fixpoint e A) →
      step (e_fixpoint e A) (open_exp_wrt_exp e (e_fixpoint e A) )

def disjointSpec (A B : typ) := ∀ C, sub A C → sub B C → topLike C
def consistencySpec (v w : exp) := ∀ A x y, TypedReduce v A x → TypedReduce w A y → x = y

inductive Etyping : ctx → exp → typ → Prop where
  | Etyp_top : ∀ (G:ctx),
      uniq G →
      Etyping G e_top t_top
  | Etyp_lit : ∀ (G:ctx) (i5:Nat),
      uniq G →
      Etyping G (e_lit i5) t_int
  | Etyp_var : ∀ (G:ctx) (x:Atom) (A:typ),
      uniq G →
      binds x A G →
      Etyping G (e_var_f x) A
  | Etyp_abs : ∀ (L:(List Atom)) (G:ctx) (A:typ) (e:exp) (D C B:typ),
      ( ∀ x , x ∉ L → Etyping (List.cons ( x , A ) G ) ( open_exp_wrt_exp e (e_var_f x) ) B ) →
      sub C A →
      sub B D →
      Etyping G ( (e_abs A e D) ) (t_arrow C D)
  | Etyp_app : ∀ (G:ctx) (e1 e2:exp) (B A:typ),
      Etyping G e2 A →
      Etyping G e1 (t_arrow A B) →
      Etyping G (e_app e1 e2) B
  | Etyp_merge : ∀ (G:ctx) (e1 e2:exp) (A B:typ),
      Etyping G e1 A →
      Etyping G e2 B →
      disjointSpec A B →
      Etyping G (e_merge e1 e2) (t_and A B)
  | Etyp_anno : ∀ (G:ctx) (e:exp) (A B:typ),
      Etyping G e B →
      sub B A →
      Etyping G ( (e_anno e A) ) A
  | Etyp_fix : ∀ (L:(List Atom)) (G:ctx) (e:exp) (A:typ),
      ( ∀ x , x ∉ L → Etyping (List.cons ( x , A ) G ) ( open_exp_wrt_exp e (e_var_f x) ) A ) →
      Etyping G ( (e_fixpoint e A) ) A
  | Etyp_mergev : ∀ (G:ctx) (v1 v2:exp) (A B:typ),
      uniq G →
      value (e_merge v1 v2) →
      Etyping [] v1 A →
      Etyping [] v2 B →
      consistencySpec v1 v2 →
      Etyping G (e_merge v1 v2) (t_and A B)

theorem preservation (e e' : exp) (A : typ) : Etyping [] e A → step e e' → Etyping [] e' A := by
  sorry

theorem progress (e : exp) (A : typ) : Etyping [] e A → value e ∨ ∃ e', step e e' := by
  sorry
end Merges
