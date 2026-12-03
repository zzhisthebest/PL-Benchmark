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
Fixpoint lookup_name x (env:list(atom*atom)) : option atom :=
 match env with nil=>None | (a,b)::r=>if Atom.eq_dec x a then Some b else lookup_name x r end.
Fixpoint replace_at env x (u:typ) (avoid:atoms) t := match t with
| typ_fvar y=>match lookup_name y env with Some z=>typ_fvar z|None=>if Atom.eq_dec x y then u else typ_fvar y end
| typ_mu y b=>let z:=proj1_sig (atom_fresh avoid) in
   typ_mu z (replace_at ((y,z)::env) x u (add z avoid) b)
| typ_arrow a b=>typ_arrow (replace_at env x u avoid a) (replace_at env x u avoid b)
| other=>other end.
Definition replace x u t := replace_at nil x u (union (names t) (names u)) t.
Fixpoint same (env:list(atom*atom)) x y : bool := match env with
| nil=>if Atom.eq_dec x y then true else false
| (a,b)::r=>if Atom.eq_dec x a then if Atom.eq_dec y b then true else false
             else if Atom.eq_dec y b then false else same r x y end.
Fixpoint alpha_at env s t := match s,t with
| typ_nat,typ_nat | typ_top,typ_top =>true
| typ_loose i,typ_loose j=>Nat.eqb i j | typ_fvar x,typ_fvar y=>same env x y
| typ_mu x a,typ_mu y b=>alpha_at ((x,y)::env) a b
| typ_arrow a b,typ_arrow c d=>andb (alpha_at env a c) (alpha_at env b d)
| _,_=>false end.
Definition alpha s t := alpha_at nil s t=true.
Definition open_body x b (y:atom) := replace x (typ_fvar y) b.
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
      (forall X, X \notin L -> type (open_body binder1 T X)) ->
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


      (forall  X , X \notin L ->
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
    (forall X,  X \notin L ->
        Sub im Lt evs (X ~ bind_sub im ++ E) (open_body binder1 A1 X) (open_body binder2 A2 X)) ->

    Sub im Lt evs E (typ_mu binder1 A1) (typ_mu binder2 A2)
| Sa_rec_eq_notin: forall binder1 binder2 L A1 A2 evs E im,
    (forall X,  X \notin L ->
        Sub im Eq evs (X ~ bind_sub im ++ E) (open_body binder1 A1 X) (open_body binder2 A2 X)) ->
    Sub im Eq evs E (typ_mu binder1 A1) (typ_mu binder2 A2)





| Sa_rec_eq_in: forall binder1 binder2 L A1 A2 evs E im,
    (forall X,  X \notin L ->
        Sub im Eq (add X evs) (X ~ bind_sub im ++ E) (open_body binder1 A1 X) (open_body binder2 A2 X)) ->
    Sub im Eq (evs `union` fv_tt (typ_mu binder1 A1)) E (typ_mu binder1 A1) (typ_mu binder2 A2)
| Sa_evs_proper: forall im cm evs evs' E A1 A2,
    Sub im cm evs E A1 A2 ->
    evs [=] evs' ->
    Sub im cm evs' E A1 A2
.
