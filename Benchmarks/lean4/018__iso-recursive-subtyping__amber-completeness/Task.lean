namespace Amber
abbrev Atom := Nat
inductive typ where
  | typ_top | typ_nat | typ_bvar (j : Nat) | typ_fvar (x : Atom)
  | typ_mu (a : typ) | typ_arrow (a b : typ)
open typ

def openRec (k : Nat) (u : typ) : typ → typ
  | .typ_bvar j => if k = j then u else typ_bvar j
  | .typ_fvar x => typ_fvar x
  | .typ_nat => typ_nat
  | .typ_top => typ_top
  | .typ_arrow a b => typ_arrow (openRec k u a) (openRec k u b)
  | .typ_mu a => typ_mu (openRec (k+1) u a)
def open_tt (a u : typ) := openRec 0 u a
def subst_tt (z : Atom) (u : typ) : typ → typ
  | .typ_fvar x => if x = z then u else typ_fvar x
  | .typ_bvar i => typ_bvar i
  | .typ_nat => typ_nat
  | .typ_top => typ_top
  | .typ_arrow a b => typ_arrow (subst_tt z u a) (subst_tt z u b)
  | .typ_mu a => typ_mu (subst_tt z u a)

inductive binding where
  | bind_sub | bind_typ (a : typ)
open binding
abbrev env := List (Atom × binding)
def dom (e : env) := e.map Prod.fst
def unfoldT (a : typ) (x : Atom) : Nat → typ
  | 0 => open_tt a (typ_fvar x)
  | n+1 => open_tt a (unfoldT a x n)

inductive WFS : env → typ → Prop where
| WFS_top : ∀ E, WFS E typ_top
| WFS_nat : ∀ E, WFS E typ_nat
| WFS_fvar : ∀ X E,
    (X,bind_sub) ∈ E →
    WFS E (typ_fvar X)
| WFS_arrow : ∀ E A B,
    WFS E A →
    WFS E B →
    WFS E (typ_arrow A B)
| WFS_rec : ∀ (L : List Atom) E A,
      (∀ n X, X ∉ L →
        WFS ((X,bind_sub) :: E) (unfoldT A X n)) →
      WFS E (typ_mu A)

inductive wf_env : env → Prop where
  | wf_env_empty :
      wf_env []
  | wf_env_sub : ∀ (E : env) (X : Atom),
      wf_env E →
      X ∉ dom E →
      wf_env ((X,bind_sub) :: E)
  | wf_env_typ : ∀ (E : env) (x : Atom) (T : typ),
      wf_env E →
      WFS E T →
      x ∉ dom E →
      wf_env ((x,bind_typ T) :: E)

inductive WF : env → typ → Prop where
| WF_top : ∀ E, WF E typ_top
| WF_nat : ∀ E, WF E typ_nat
| WF_fvar : ∀ X E,
    (X,bind_sub) ∈ E →
    WF E (typ_fvar X)
| WF_arrow : ∀ E A B,
    WF E A →
    WF E B →
    WF E (typ_arrow A B)
| WF_rec : ∀ (L : List Atom) E A,
      (∀ X, X ∉ L →
                 WF ((X,bind_sub) :: E) (open_tt A (typ_fvar X))) →
      (∀ X, X ∉ L →
                 WF ((X,bind_sub) :: E) (open_tt A (open_tt A (typ_fvar X)))) →
      WF E (typ_mu A)

inductive sub : env → typ → typ → Prop where
| sa_nat: ∀ E,
    wf_env E →
    sub E typ_nat typ_nat
| sa_fvar: ∀ E X,
    wf_env E →
    (X,bind_sub) ∈ E →
    sub E (typ_fvar X) (typ_fvar X)
| sa_top : ∀ E A,
    wf_env E →
    WF E A →
    sub E A typ_top
| sa_arrow: ∀ E A1 A2 B1 B2,
    sub E B1 A1 →
    sub E A2 B2 →
    sub E (typ_arrow A1 A2) (typ_arrow B1 B2)
| sa_rec: ∀ (L : List Atom) A1 A2 E,
    (∀ X,
        X ∉ L →
        sub ((X,bind_sub) :: E) (open_tt A1 (typ_fvar X)) (open_tt A2 (typ_fvar X))) →
    (∀ X,
        X ∉ L →
        sub ((X,bind_sub) :: E) (open_tt A1 (open_tt A1 (typ_fvar X))) (open_tt A2 (open_tt A2 (typ_fvar X)))) →
    sub E (typ_mu A1) (typ_mu A2)


inductive Mode where
  | Neg | Pos
open Mode
abbrev env_amber := List (Atom × Atom)
def domA : env_amber → List Atom
  | [] => []
  | (x,y) :: e => x :: y :: domA e
inductive wfe_amber : env_amber → Prop where
| wfea_base:
    wfe_amber []
| wfea_cons: ∀ X Y E,
    X ∉ domA E →
    Y ∉ (X :: domA E) →
    wfe_amber E →
    wfe_amber ((X,Y)::E)

inductive wf_amber : env_amber → typ → Prop where
| wfa_nat: ∀ E,
    wfe_amber E →
    wf_amber E typ_nat
| wfa_top: ∀ E,
    wfe_amber E →
    wf_amber E typ_top
| wfa_fvarl: ∀ E X Y,
    (X,Y) ∈ E →
    wfe_amber E →
    wf_amber E (typ_fvar X)
| wfa_fvarr: ∀ E X Y,
    (X,Y) ∈ E →
    wfe_amber E →
    wf_amber E (typ_fvar Y)
| wfa_arrow: ∀ E A1 A2,
    wf_amber E A1 →
    wf_amber E A2 →
    wf_amber E (typ_arrow A1 A2)
| wfa_rec: ∀ E A (L : List Atom),
    (∀ X Y,
        X ∉ L → Y ∉ (X :: L) →
        wf_amber ((X,Y) :: E) (open_tt A (typ_fvar X))) →
    wf_amber E (typ_mu A)

inductive sub_amber : env_amber → typ → typ → Prop where
| sam_nat: ∀ E,
    wfe_amber E →
    sub_amber E typ_nat typ_nat
| sam_top: ∀ E A,
    wf_amber E A →
    wfe_amber E →
    sub_amber E A typ_top
| sam_fvar: ∀ E X Y,
    (X,Y) ∈ E →
    wfe_amber E →
    sub_amber E (typ_fvar X) (typ_fvar Y)
| sam_arrow: ∀ E A1 A2 B1 B2,
    sub_amber E B1 A1 →
    sub_amber E A2 B2 →
    sub_amber E (typ_arrow A1 A2) (typ_arrow B1 B2)
| sam_rec: ∀ E A B (L : List Atom),
    (∀ X Y,
        X ∉ L → Y ∉ (X :: L) →
        sub_amber ((X,Y)::E) (open_tt A (typ_fvar X)) (open_tt B (typ_fvar Y))) →
    sub_amber E (typ_mu A) (typ_mu B)
| sam_refl: ∀ E A,
    wfe_amber E →
    wf_amber E (typ_mu A) →
    sub_amber E (typ_mu A) (typ_mu A)


def eqMode : Mode → Mode → Bool
  | .Pos, .Pos | .Neg, .Neg => true
  | .Neg, .Pos | .Pos, .Neg => false
def amber_cov : env_amber → List Mode → typ → Mode → typ
  | (x,y)::e, p::ps, t, m =>
    if eqMode p m then amber_cov e ps (subst_tt x (typ_fvar y) t) m
    else amber_cov e ps t m
  | [], _, t, _ => t
  | _::_, [], t, _ => t

theorem amber_complete : ∀ a b, sub [] a b →
    sub_amber [] (amber_cov [] [] a Neg) (amber_cov [] [] b Pos) := by sorry
end Amber
