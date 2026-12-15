namespace Omni
abbrev Atom := Nat
inductive typ where
  | typ_var (x : Atom) | typ_arrow (a b : typ) | typ_ref (a : typ) | typ_int | typ_unit
open typ
inductive trm where
  | trm_bvar (i : Nat) | trm_fvar (x : Atom) | trm_abs (t : trm) | trm_app (f a : trm)
  | trm_unit | trm_int (n : Nat) | trm_loc (l : Atom) | trm_ref (t : trm)
  | trm_get (t : trm) | trm_set (a b : trm) | trm_rand (t : trm)
open trm
def openRec (k : Nat) (u : trm) : trm → trm
  | trm_bvar i    => if k = i then u else (trm_bvar i)
  | trm_fvar x    => trm_fvar x
  | trm_abs t1    => trm_abs (openRec (k+1) u t1)
  | trm_app t1 t2 => trm_app (openRec k u t1) (openRec k u t2)
  | trm_unit      => trm_unit
  | trm_int n     => trm_int n
  | trm_loc l     => trm_loc l
  | trm_ref t1    => trm_ref (openRec k u t1)
  | trm_get t1    => trm_get (openRec k u t1)
  | trm_set t1 t2 => trm_set (openRec k u t1) (openRec k u t2)
  | trm_rand t1   => trm_rand (openRec k u t1)

def openTerm (t u : trm) := openRec 0 u t
inductive term : trm → Prop where
  | term_var : ∀ x,
      term (trm_fvar x)
  | term_abs : ∀ (L : List Atom) t1,
      (∀ x, x ∉ L → term (openTerm t1 (trm_fvar x))) →
      term (trm_abs t1)
  | term_app : ∀ t1 t2,
      term t1 → term t2 → term (trm_app t1 t2)
  | term_trm_unit :
      term trm_unit
  | term_int : ∀ n,
      term (trm_int n)
  | term_loc : ∀ l,
      term (trm_loc l)
  | term_ref : ∀ t1,
      term t1 →
      term (trm_ref t1)
  | term_get : ∀ t1,
      term t1 →
      term (trm_get t1)
  | term_set : ∀ t1 t2,
      term t1 →
      term t2 →
      term (trm_set t1 t2)
  | term_rand : ∀ t1,
      term t1 →
      term (trm_rand t1)


abbrev env := List (Atom × typ)
abbrev phi := env
abbrev sto := List (Atom × trm)
def fresh (x : Atom) (e : List (Atom × α)) := x ∉ e.map Prod.fst
def binds (x : Atom) (v : α) (e : List (Atom × α)) := e.lookup x = some v
def extendsEnv (e f : phi) := ∀ x v, binds x v e → binds x v f
inductive ok : env → Prop where
  | empty : ok []
  | push : ok e → fresh x e → ok ((x,v)::e)
inductive sto_ok : sto → Prop where
  | empty : sto_ok []
  | push : sto_ok s → term t → sto_ok ((l,t)::s)
inductive typing : env → phi → trm → typ → Prop where
  | var : ok e → binds x t e → typing e y (trm_fvar x) t
  | abs (L : List Atom) : (∀ x, x ∉ L → typing ((x,u)::e) y (openTerm body (trm_fvar x)) t) →
      typing e y (trm_abs body) (typ_arrow u t)
  | app : typing e y f (typ_arrow a b) → typing e y arg a → typing e y (trm_app f arg) b
  | unit : ok e → typing e y trm_unit typ_unit
  | int : ok e → typing e y (trm_int n) typ_int
  | loc : ok e → binds l t y → typing e y (trm_loc l) (typ_ref t)
  | ref : typing e y a t → typing e y (trm_ref a) (typ_ref t)
  | get : typing e y a (typ_ref t) → typing e y (trm_get a) t
  | set : typing e y a (typ_ref t) → typing e y b t → typing e y (trm_set a b) typ_unit
  | rand : typing e y a typ_int → typing e y (trm_rand a) typ_int

inductive value : trm → Prop where
  | value_abs : ∀ t1,
      term (trm_abs t1) →
      value (trm_abs t1)
  | value_unit :
      value trm_unit
  | value_int : ∀ n,
      value (trm_int n)
  | value_loc : ∀ l,
      value (trm_loc l)


def sto_typing (y : phi) (mu : sto) := sto_ok mu ∧ (∀ l, fresh l mu → fresh l y) ∧
  ∀ l t, binds l t y → ∃ v, value v ∧ binds l v mu ∧ typing [] y v t
abbrev conf := trm × sto

coinductive coomnibig : conf → (conf→Prop) → Prop where
  | coomnibig_val : ∀ c (P : conf → Prop),
      value (Prod.fst c) →
      P c →
      coomnibig c P
  | coomnibig_beta : ∀ mu t1 t2 (P : conf → Prop),
      sto_ok mu →
      term (trm_abs t1) →
      value t2 →
      coomnibig (openTerm t1 t2, mu) P →
      coomnibig (trm_app (trm_abs t1) t2, mu) P
  | coomnibig_rand : ∀ mu n (P : conf → Prop),
      (∀ m, 0 ≤ m ∧ m < max n 1 → P ((trm_int m), mu)) →
      coomnibig (trm_rand (trm_int n), mu) P
  | coomnibig_ref : ∀ mu t1 (P : conf → Prop),
      sto_ok mu →
      value t1 →
      (∀ l, fresh l mu →
        P (trm_loc l, ((l,t1)::mu))) →
      coomnibig (trm_ref t1, mu) P
  | coomnibig_get : ∀ mu l t (P : conf → Prop),
      sto_ok mu →
      binds l t mu →
      P (t, mu) →
      coomnibig (trm_get (trm_loc l), mu) P
  | coomnibig_set : ∀ mu l t2 (P : conf → Prop),
      sto_ok mu →
      value t2 →
      P (trm_unit, (l,t2)::mu) →
      coomnibig (trm_set (trm_loc l) t2, mu) P

  | coomnibig_app_1 : ∀ mu t1 t2 (P1 : conf → Prop) (P : conf → Prop),
      ¬ value t1 →
      coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1',mu') → coomnibig (trm_app t1' t2, mu') P) →
      coomnibig (trm_app t1 t2, mu) P
  | coomnibig_app_2 : ∀ mu t1 t2 (P1 : conf → Prop) (P : conf → Prop),
      value t1 →
      ¬ value t2 →
      coomnibig (t2, mu) P1 →
      (∀ t2' mu', P1 (t2',mu') → coomnibig (trm_app t1 t2', mu') P) →
      coomnibig (trm_app t1 t2, mu) P
  | coomnibig_ref_1 : ∀ mu t1 (P1 : conf → Prop) (P : conf → Prop),
      ¬ value t1 →
      coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1',mu') → coomnibig (trm_ref t1', mu') P) →
      coomnibig (trm_ref t1, mu) P
  | coomnibig_get_1 : ∀ mu t1 (P1 : conf → Prop) (P : conf → Prop),
      coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1',mu') → coomnibig (trm_get t1', mu') P) →
      coomnibig (trm_get t1, mu) P
  | coomnibig_set_1 : ∀ mu t1 t2 (P1 : conf → Prop) (P : conf → Prop),
      ¬ value t1 →
      coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1',mu') → coomnibig (trm_set t1' t2, mu') P) →
      coomnibig (trm_set t1 t2, mu) P
  | coomnibig_set_2 : ∀ mu t1 t2 (P1 : conf → Prop) (P : conf → Prop),
      value t1 →
      ¬ value t2 →
      coomnibig (t2, mu) P1 →
      (∀ t2' mu', P1 (t2',mu') → coomnibig (trm_set t1 t2', mu') P) →
      coomnibig (trm_set t1 t2, mu) P
  | coomnibig_rand_1 : ∀ mu t1 (P1 : conf → Prop) (P : conf → Prop),
      ¬ value t1 →
      coomnibig (t1, mu) P1 →
      (∀ t1' mu', P1 (t1',mu') → coomnibig (trm_rand t1', mu') P) →
      coomnibig (trm_rand t1, mu) P


def post (y : phi) (T : typ) : conf → Prop := fun (t,mu) =>
  ∃ y', extendsEnv y y' ∧ sto_typing y' mu ∧ value t ∧ typing [] y' t T
def coomnibig_soundness := ∀ mu t y T,
  sto_typing y mu → typing [] y t T → coomnibig (t,mu) (post y T)
theorem coomnibig_soundness_result : coomnibig_soundness := by sorry
end Omni
