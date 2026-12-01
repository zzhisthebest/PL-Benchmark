namespace Pico

abbrev var := Nat

abbrev method_name := Nat

abbrev class_name := Nat

inductive q where
  | Mut
  | Imm
  | RDM
  | RO
  | Lost
  | Bot
open q

inductive q_f where
  | Mut_f
  | Imm_f
  | RDM_f
  | RO_f
open q_f

inductive q_c where
  | Mut_c
  | Imm_c
  | RDM_c
open q_c

inductive a where
  | Assignable
  | Final
  | RDA
open a

structure qualified_type where
  sqtype : q
  sctype : class_name
open qualified_type

abbrev s_env := List qualified_type

inductive expr where
  | ENull : expr
  | EVar : var → expr
  | EField : var → var → expr
open expr

inductive stmt where
  | SSkip : stmt
  | SLocal : qualified_type → var → stmt
  | SVarAss : var → expr → stmt
  | SFldWrite : var → var → var → stmt
  | SNew : var → q_c → class_name → List var → stmt
  | SCall : var → var → method_name → List var → stmt
  | SSeq : stmt → stmt → stmt
open stmt

structure field_type where
  assignability : a
  mutability : q_f
  f_base_type : class_name
open field_type

structure field_def where
  ftype : field_type
  fname : var
open field_def

structure constructor_sig where
  cqualifier : q_c
  cparams : List qualified_type
open constructor_sig

structure constructor_def where
  csignature : constructor_sig
open constructor_def

structure method_body where
  mbody_stmt : stmt
  mreturn : var
open method_body

inductive method_scope where
  | AbstractState
  | ConcreteState
  | ReadonlyState
  | TransitiveState
open method_scope

def readonly_state_method_scope (mt : method_scope) := mt = ReadonlyState ∨ mt = TransitiveState

structure method_sig where
  mscope : method_scope
  mret : qualified_type
  mname : method_name
  mreceiver : qualified_type
  mparams : List qualified_type
open method_sig

structure method_def where
  msignature : method_sig
  mbody : method_body
open method_def

structure class_body where
  fields : List field_def
  constructor : constructor_def
  methods : List method_def
open class_body

structure class_sig where
  class_qualifier : q_c
  cname : class_name
  super : Option class_name
open class_sig

structure class_def where
  signature : class_sig
  body : class_body
open class_def

abbrev class_table := List class_def

inductive q_r where
  | Mut_r
  | Imm_r
open q_r

structure runtime_type where
  mkruntime_type ::
  rqtype : q_r
  rctype : class_name
open runtime_type

abbrev Loc := Nat

inductive value where
  | Null_a : value
  | Iot : Loc → value
open value

abbrev var_mapping := List value

structure r_env where
  mkr_env ::
  vars : var_mapping
open r_env

def set_vars (_ : r_env) (vs : var_mapping) : r_env := ⟨vs⟩

abbrev fields_mapping := List value

structure Obj where
  mkObj ::
  rt_type : runtime_type
  fields_map : fields_mapping
open Obj

def set_fields_map (o : Obj) (fs : fields_mapping) : Obj := ⟨o.rt_type,fs⟩

abbrev heap := List Obj

def gget : List α → Loc → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => gget xs n
termination_by structural xs _ => xs
def runtime_getObj (h : heap) := gget h
def getVal (vs : List value) := gget vs
def runtime_getVal (g : r_env) := gget g.vars
def static_getType (g : s_env) := gget g
def mapM (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do return (← f x) :: (← mapM f xs)
def static_getType_list (g : s_env) := mapM (static_getType g)
def runtime_lookup_list (g : r_env) := mapM (runtime_getVal g)
def update (pos : Nat) (v : α) (l : List α) := l.set pos v
def find_class (ct : class_table) := gget ct
def bound (ct : class_table) (c : class_name) := (find_class ct c).map fun d => d.signature.class_qualifier

def vpa_mutability_qq_abstract_state (q1: q) (q2 : q) : q :=
  match q2 with
  | Mut => Mut
  | Imm => Imm
  | RDM => match q1 with
    | Mut => Mut
    | Imm => Imm
    | RDM => RDM
    | RO | Lost => Lost
    | Bot => Bot
  | RO => RO
  | Lost => Lost
  | Bot => Bot

def vpa_mutability_tt_abstract_state (t1: qualified_type) (t2 : qualified_type) : qualified_type :=
  qualified_type.mk
    (vpa_mutability_qq_abstract_state (sqtype t1) (sqtype t2))
    (sctype t2)

def vpa_mutability_stype_fld_abstract_state (q1: q) (q2 : q_f) : q :=
  match q2 with
  | Mut_f => Mut
  | Imm_f => Imm
  | RDM_f => match q1 with
    | Mut => Mut
    | Imm => Imm
    | RDM => RDM
    | RO | Lost => Lost
    | Bot => Bot
  | RO_f => RO

def vpa_mutability_qq_readonly_state (q1: q) (q2 : q) : q :=
  match q2 with
  | Mut => match q1 with
    | Mut => Mut
    | Imm | RDM | RO | Lost | Bot => Lost
  | Imm => Imm
  | RDM => match q1 with
    | Mut => Mut
    | Imm => Imm
    | RDM => RDM
    | RO | Lost => Lost
    | Bot => Bot
  | RO => RO
  | Lost => Lost
  | Bot => Bot

def vpa_mutability_tt_readonly_state (t1: qualified_type) (t2 : qualified_type) : qualified_type :=
  qualified_type.mk
    (vpa_mutability_qq_readonly_state (sqtype t1) (sqtype t2))
    (sctype t2)

def vpa_mutability_stype_fld_readonly_state (q1: q) (q2 : q_f) : q :=
  match q2 with
  | Mut_f => match q1 with
    | Mut => Mut
    | Imm | RDM | RO | Lost | Bot => Lost
  | Imm_f => Imm
  | RDM_f => match q1 with
    | Mut => Mut
    | Imm => Imm
    | RDM => RDM
    | RO | Lost => Lost
    | Bot => Bot
  | RO_f => RO

def vpa_assignability (q1: q) (a1: a) : a :=
  match a1 with
  | Assignable => Assignable
  | Final => Final
  | RDA => match q1 with
    | Mut => Assignable
    | Imm | RDM | RO | Lost | Bot => Final

def vpa_assignability_cs_ts (q1: q) (a1: a) : a :=
  match a1 with
  | Assignable | RDA => match q1 with
    | Mut => Assignable
    | Imm | RDM | RO | Lost | Bot => Final
  | Final => Final

def vpa_mutability_bound (q1: q) (q2 : q_c) : q :=
  match q2 with
  | Mut_c => Mut
  | Imm_c => Imm
  | RDM_c => match q1 with
    | Mut => Mut
    | Imm => Imm
    | RDM => RDM
    | RO | Lost => Lost
    | Bot => Bot

def vpa_mutability_constructor_fld (q1: q_c) (q2 : q_f) : q :=
  match q2 with
  | Mut_f => Mut
  | Imm_f => Imm
  | RDM_f => match q1 with
    | Mut_c => Mut
    | Imm_c => Imm
    | RDM_c => RDM
  | RO_f => RO

def vpa_mutability_rec_fld (q1: q_r) (q2 : q_f) : q :=
  match q2 with
  | Mut_f => Mut
  | Imm_f => Imm
  | RDM_f => match q1 with
    | Mut_r => Mut
    | Imm_r => Imm
  | RO_f => RO

def vpa_mutability_runtime (q1: q_r) (q2 : q) : q :=
  match q2 with
  | Mut => Mut
  | Imm => Imm
  | RDM => match q1 with
    | Mut_r => Mut
    | Imm_r => Imm
  | RO => RO
  | Lost => Lost
  | Bot => Bot

def vpa_mutability_object_creation (q1: q_r) (q2 : q_c) : q_r :=
  match q2 with
  | Mut_c => Mut_r
  | Imm_c => Imm_r
  | RDM_c => match q1 with
    | Mut_r => Mut_r
    | Imm_r => Imm_r

inductive method_scope_subtype : method_scope → method_scope → Prop where
  | refl (scope : method_scope) : method_scope_subtype scope scope
  | cs_as : method_scope_subtype ConcreteState AbstractState
  | rs_as : method_scope_subtype ReadonlyState AbstractState
  | ts_as : method_scope_subtype TransitiveState AbstractState
  | ts_cs : method_scope_subtype TransitiveState ConcreteState
  | ts_rs : method_scope_subtype TransitiveState ReadonlyState

inductive q_subtype : q → q → Prop where
  | refl : p ≠ Lost → q_subtype p p
  | rd : q_subtype p RO
  | bot : q_subtype Bot p

def parent_lookup (ct : class_table) (c : class_name) :=
  (find_class ct c).bind fun d => d.signature.super

inductive base_subtype (ct : class_table) : class_name → class_name → Prop where
  | refl : c < ct.length → base_subtype ct c c
  | trans : base_subtype ct c d → base_subtype ct d e → base_subtype ct c e
  | extends_ : c < ct.length → d < ct.length → parent_lookup ct c = some d → base_subtype ct c d

inductive qualified_type_subtype (ct : class_table) : qualified_type → qualified_type → Prop where
  | sub : (t : qualified_type).sctype < ct.length → (u : qualified_type).sctype < ct.length → q_subtype t.sqtype u.sqtype →
      base_subtype ct (t : qualified_type).sctype (u : qualified_type).sctype → qualified_type_subtype ct t u
  | trans : qualified_type_subtype ct t u → qualified_type_subtype ct u v → qualified_type_subtype ct t v
  | refl : (t : qualified_type).sctype < ct.length → t.sqtype ≠ Lost → qualified_type_subtype ct t t

end Pico
