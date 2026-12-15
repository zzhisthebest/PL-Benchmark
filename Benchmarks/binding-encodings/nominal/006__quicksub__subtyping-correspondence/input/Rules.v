Require Import Metalib.Metatheory.

Require Import Program.Equality.

Inductive typ : Set :=
| typ_top | typ_nat | typ_loose (i:nat) | typ_fvar (x:atom)
| typ_mu (x:atom) (body:typ) | typ_arrow (a b:typ).
Coercion typ_fvar : atom >-> typ.

Fixpoint fv_tt t : atoms := match t with
| typ_fvar x=> singleton x | typ_mu x b=>remove x (fv_tt b)
| typ_arrow a b=>union (fv_tt a) (fv_tt b) | _=>{} end.
Fixpoint names t : atoms := match t with
| typ_fvar x=>singleton x | typ_mu x b=>add x (names b)
| typ_arrow a b=>union (names a) (names b) | _=>{} end.
Definition exchange x y a := if Atom.eq_dec x a then y else if Atom.eq_dec y a then x else a.
Fixpoint swap x y t := match t with typ_fvar a=>typ_fvar(exchange x y a)
 | typ_mu a b=>typ_mu (exchange x y a) (swap x y b)
 | typ_arrow a b=>typ_arrow (swap x y a) (swap x y b) | other=>other end.
Inductive alpha : typ->typ->Prop :=
 | ae_top: alpha typ_top typ_top | ae_nat: alpha typ_nat typ_nat
 | ae_loose: forall i,alpha (typ_loose i) (typ_loose i)
 | ae_var: forall x,alpha (typ_fvar x) (typ_fvar x)
 | ae_arrow: forall a b c d,alpha a c->alpha b d->alpha(typ_arrow a b)(typ_arrow c d)
 | ae_mu: forall x a y b z,z<>x -> z<>y -> z \notin fv_tt a -> z \notin fv_tt b ->
   alpha (swap x z a) (swap y z b) -> alpha (typ_mu x a) (typ_mu y b).
Definition open_body x b (y:atom) := swap x y b.
Inductive type : typ -> Prop :=
  | type_top :
      type typ_top
  | type_nat :
      type typ_nat
  | type_var : forall X,
      type (typ_fvar X)
  | type_arrow : forall T1 T2,
      type T1 ->
      type T2 ->
      type (typ_arrow T1 T2)
  | type_mu : forall binder1 L T,
      (forall X, X \notin (L `union` ((names (typ_mu binder1 T)))) -> type (open_body binder1 T X)) ->
      type (typ_mu binder1 T)
.

Inductive IsoMode := Neg | Pos.

Inductive CmpMode := Lt | Eq.

Inductive binding : Set :=
  | bind_sub : IsoMode -> binding
  | bind_typ : typ -> binding.

Definition env := list (atom * binding).

Definition emp := Metatheory.empty.

Notation empty := (@nil (atom * binding)).

Inductive WFS : env -> typ -> Prop :=
| WFS_top : forall E, WFS E typ_top
| WFS_nat : forall E, WFS E typ_nat
| WFS_fvar : forall X E im,
    binds X (bind_sub im) E ->
    WFS E (typ_fvar X)
| WFS_arrow : forall E A B,
    WFS E A ->
    WFS E B ->
    WFS E (typ_arrow A B)
| WFS_rec : forall binder1 L E A im,


      (forall  X , X \notin (L `union` ((names (typ_mu binder1 A)))) ->
        WFS (X ~ bind_sub im ++ E) (open_body binder1 A X)) ->
      WFS E (typ_mu binder1 A).

Inductive wf_env : env -> Prop :=
  | wf_env_empty :
      wf_env empty
  | wf_env_sub : forall (E : env) (X : atom) im,
      wf_env E ->
      X \notin dom E ->
      wf_env (X ~ bind_sub im ++ E)
  | wf_env_typ : forall (E : env) (x : atom) (T : typ),
      wf_env E ->
      WFS E T ->
      x `notin` dom E ->
      wf_env (x ~ bind_typ T ++ E).

Definition flip_im (im : IsoMode) : IsoMode :=
  match im with
    | Neg => Pos
    | Pos => Neg
  end.

Definition compose_cm (cm1 cm2 : CmpMode) (evs1 evs2 : atoms ) : option (CmpMode) :=
  match cm1, cm2 with
    | Lt, Lt => Some Lt
    | Eq, Lt => if AtomSetImpl.is_empty evs1 then Some Lt else None
    | Lt, Eq => if AtomSetImpl.is_empty evs2 then Some Lt else None
    | Eq, Eq => Some Eq
  end.

Inductive Sub : IsoMode -> CmpMode -> atoms -> env -> typ -> typ -> Prop :=





| Sa_nat: forall E im,
    wf_env E ->
    Sub im Eq emp E typ_nat typ_nat





| Sa_top_eq: forall E im,
    wf_env E ->
    Sub im Eq emp E typ_top typ_top






| Sa_top_lt: forall E im A,
    wf_env E -> WFS E A -> A <> typ_top ->
    Sub im Lt emp E A typ_top
| Sa_fvar_pos: forall E X im,
    wf_env E -> binds X (bind_sub im) E ->
    Sub im Eq emp E (typ_fvar X) (typ_fvar X)
| Sa_fvar_neg: forall E X im,
    wf_env E -> binds X (bind_sub (flip_im im)) E ->
    Sub im Eq (singleton X) E (typ_fvar X) (typ_fvar X)
| Sa_arrow: forall E A1 A2 B1 B2 cm1 cm2 evs1 evs2 cm im,
    Sub (flip_im im) cm1 evs1 E B1 A1 ->
    Sub im cm2 evs2 E A2 B2 ->
    compose_cm cm1 cm2 evs1 evs2 = Some cm ->
    Sub im cm (evs1 `union` evs2) E (typ_arrow A1 A2) (typ_arrow B1 B2)
| Sa_rec_lt: forall binder1 binder2 L A1 A2 evs E im,
    (forall X,  X \notin (L `union` ((names (typ_mu binder1 A1)) `union` (names (typ_mu binder2 A2)))) ->
        Sub im Lt evs (X ~ bind_sub im ++ E) (open_body binder1 A1 X) (open_body binder2 A2 X)) ->

    Sub im Lt evs E (typ_mu binder1 A1) (typ_mu binder2 A2)
| Sa_rec_eq_notin: forall binder1 binder2 L A1 A2 evs E im,
    (forall X,  X \notin (L `union` ((names (typ_mu binder1 A1)) `union` (names (typ_mu binder2 A2)))) ->
        Sub im Eq evs (X ~ bind_sub im ++ E) (open_body binder1 A1 X) (open_body binder2 A2 X)) ->
    Sub im Eq evs E (typ_mu binder1 A1) (typ_mu binder2 A2)





| Sa_rec_eq_in: forall binder1 binder2 L A1 A2 evs E im,
    (forall X,  X \notin (L `union` ((names (typ_mu binder1 A1)) `union` (names (typ_mu binder2 A2)))) ->
        Sub im Eq (add X evs) (X ~ bind_sub im ++ E) (open_body binder1 A1 X) (open_body binder2 A2 X)) ->
    Sub im Eq (evs `union` fv_tt (typ_mu binder1 A1)) E (typ_mu binder1 A1) (typ_mu binder2 A2)
| Sa_evs_proper: forall im cm evs evs' E A1 A2,
    Sub im cm evs E A1 A2 ->
    evs [=] evs' ->
    Sub im cm evs' E A1 A2
.
