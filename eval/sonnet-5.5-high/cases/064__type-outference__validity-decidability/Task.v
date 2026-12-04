(* Copyright 2025 Ross Tate
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

(* Benchmark adaptation: proof bodies and proof-only declarations were removed;
   the syntax needed by the supplied interfaces was updated for Rocq 9.1. *)

Set Uniform Inductive Parameters.

Set Primitive Projections.

Set Printing Projections.

Record exSS {P: SProp} {P': P -> SProp}: SProp := ex_introSS
{ proj1_exSS: P;
  proj2_exSS: P' proj1_exSS;
}.

Arguments exSS [_] _.

Notation "'existsSS' x .. y , p" := (exSS (fun x => .. (exSS (fun y => p)) ..))
  (at level 200, x binder, right associativity,
   format "'[' 'existsSS' '/ ' x .. y , '/ ' p ']'")
  : type_scope.

Inductive exTSS {T: Type} {P1: T -> SProp} {P2: T -> SProp}: SProp
:= ex_introSSS (t: T) (p1: P1 t) (p2: P2 t).

Arguments exTSS [_] _ _.

Notation "'existsTSS' x , p & q" := (exTSS (fun x => p) (fun x => q))
  (at level 200, x name, p at level 200, right associativity) : type_scope.

Notation "'existsTSS' x : A , p & q" := (@exTSS A (fun x => p) (fun x => q))
  (at level 200, x name, A at level 200, p at level 200, right associativity,
    format "'[' 'existsTSS' '/ ' x : A , '/ ' '[' p & '/' q ']' ']'")
  : type_scope.

Inductive FalseS: SProp
:=.

Definition falseSe {T: Type} (f: FalseS): T
:= match f with end.

Definition false_falseS (f: False): FalseS
:= match f with end.

Inductive TrueS: SProp
:= trueS.

Inductive eqS {T: Type} (t: T): T -> SProp
:= eqS_refl: eqS t.

Arguments eqS [_] _ _.

Inductive empty: Prop
:=.

Definition Empty: Type
:= empty.

Definition emptye {T: Type} (empty: Empty): T
:= match empty with end.

Definition optione {A: Type} {K: Type} (kn: K) (ks: A -> K) (o: option A): K
:= match o with
   | None => kn
   | Some a => ks a
   end.

Require Import List.

Inductive SumBoolS {P P': SProp}: Type
:= sbleftS (p: P)
 | sbrightS (p': P').

Arguments SumBoolS : clear implicits.

Definition DeciderS (P: SProp): Type
:= SumBoolS P (P -> FalseS).

Inductive Sign: Type
:= negative | positive.

Definition negate (sign: Sign): Sign
:= match sign with
   | negative => positive
   | positive => negative
   end.

Definition multiply (sign: Sign): Sign -> Sign
:= match sign with
   | negative => negate
   | positive => fun sign => sign
   end.

Definition Signed {A: Type} (R: A -> A -> SProp) (sign: Sign): A -> A -> SProp
:= match sign with
   | negative => fun a a' => R a' a
   | positive => R
   end.

Class SSet (T: Type): Prop
:= eqS_eq [t t': T] (e: eqS t t'): eq t t'.

Definition convert {A: Type} `{SSet A} {a: A} {a': A} (e: eqS a a') (B: A -> Type) (b: B a): B a'
:= match eqS_eq e with eq_refl => b end.

Class DecEq (T: Type): Type
:= dec_eq (t t': T): {t = t'} + {t = t' -> False}.

#[local] Instance DecEq_SSet (T: Type) `{DecEq T}: SSet T :=
  fun t t' e =>
    match dec_eq t t' with
    | left q => q
    | right ne => falseSe
        ((match e in eqS _ u return (t = u -> False) -> FalseS with
          | eqS_refl _ => fun k => false_falseS (k eq_refl)
          end) ne)
    end.

Definition inj_DecEq {A: Type} {B: Type} `{deB: DecEq B} (f: A -> B) (finj: forall [a a': A], f a = f a' -> a = a'): DecEq A
:= fun a a' => match dec_eq (f a) (f a') with
               | left e => left (finj e)
               | right ne => right (fun e => ne (match e in _ = a' return f a = f a' with eq_refl => eq_refl (f a) end))
               end.

Inductive BPath: Type
:= bend
 | bfirst (path: BPath)
 | bsecond (path: BPath).

Scheme Equality for BPath.

#[local] Instance BPath_DecEq: DecEq BPath := BPath_eq_dec.

Class SubCountable (T: Type) :=
{ scpath: T -> BPath;
  scpath_inj: forall [t t': T], scpath t = scpath t' -> eq t t'
}.

#[local] Instance SubCountable_DecEq (T: Type) `{SubCountable T}: DecEq T
:= inj_DecEq scpath scpath_inj.

Inductive Optional: Type
:= oabsent
 | opresent.

Definition PresentS (o: Optional): SProp
:= match o with oabsent => FalseS | opresent => TrueS end.

Inductive BTrunk: Type
:= bleaf
 | bbranch (head: Optional) (first second: BTrunk).

Fixpoint BTContains (trunk: BTrunk): BPath -> SProp
:= match trunk with
   | bleaf => fun _ => FalseS
   | bbranch head first second => fun path => match path with
                                              | bend => PresentS head
                                              | bfirst path => BTContains first path
                                              | bsecond path => BTContains second path
                                              end
   end.

Class SubFinite (T: Type): Type :=
{ SubFinite_SubCountable :: SubCountable T;
  sftrunk: BTrunk;
  sfcontains: forall t: T, BTContains sftrunk (scpath t)
}.

Arguments sftrunk _ {_}.

Class Finite (T: Type): Type :=
{ Finite_SubFinite :: SubFinite T;
  fpath (path: BPath) (contains: BTContains (sftrunk T) path): T;
  fpath_eqS (path: BPath) (contains: BTContains (sftrunk T) path): eqS path (scpath (fpath path contains))
}.

Arguments fpath _ {_} _ _.

Record BEntry {K: Type} {V: K -> Type} {P: K -> SProp}: Type := bentry
{ bekey: K;
  bekeyP: P bekey;
  bevalue: V bekey;
}.

Arguments BEntry : clear implicits.

Inductive BTree {K: Type} {V: K -> Type} | {P: BPath -> K -> SProp}: Type
:= bempty
 | bnode (head: option (BEntry K V (P bend))) (first: BTree (P := fun path => P (bfirst path))) (second: BTree (P := fun path => P (bsecond path))).

Arguments BTree : clear implicits.

Definition BContainsPath {K: Type} {V: K -> Type}: forall {P: BPath -> K -> SProp}, BTree K V P -> BPath -> SProp
:= fix BContainsPath {P: BPath -> K -> SProp} (tree: BTree K V P): BPath -> SProp
:= match tree with
   | bempty => fun _ => FalseS
   | bnode head first second => fun path => match path with
                                            | bend => optione FalseS (fun _ => TrueS) head
                                            | bfirst path => BContainsPath first path
                                            | bsecond path => BContainsPath second path
                                            end
   end.

Definition SCMap (K: Type) `{SubCountable K} (V: K -> Type): Type
:= BTree K V (fun path k => eqS (scpath k) path).

Definition SCMapContains {K: Type} `{SubCountable K} {V: K -> Type} (map: SCMap K V) (k: K): SProp
:= BContainsPath map (scpath k).

Definition SCSet (A: Type) `{SubCountable A}: Type
:= SCMap A (fun _ => unit).

Definition SCSetContains {A: Type} `{SubCountable A}: SCSet A -> A -> SProp
:= SCMapContains.

Definition Sort: Type
:= list Type.

Definition SumSort: Sort -> Type
:= fix SumSort (s: Sort): Type
:= match s with
   | nil => Empty
   | cons T s => sum T (SumSort s)
   end.

Definition SortElimination (T: Type): Sort -> Type
:= fix SortElimination (s: Sort): Type
:= match s with
   | nil => unit
   | cons T' s => prod (T' -> T) (SortElimination s)
   end.

Definition nil_elimination {T': Type}: SortElimination T' nil
:= tt.

Definition pair_elimination {T' T: Type} {s: Sort}: (T -> T') -> SortElimination T' s -> SortElimination T' (cons T s)
:= pair.

Definition apply_elimination {T: Type}: forall {s: Sort}, SortElimination T s -> SumSort s -> T
:= fix apply_elimination {s: Sort}: SortElimination T s -> SumSort s -> T
:= match s with
   | nil => fun _ => emptye
   | cons T' s => fun p v => match v with
                             | inl t' => fst p t'
                             | inr v => apply_elimination (snd p) v
                             end
   end.

Arguments apply_elimination {T !s} elimination !v.

Record Scheme: Type :=
{ Interface: Type;
  IParameter (interface: Interface): Type;
  Method: Type;
  Method_SubCountable :: SubCountable Method;
  MInput (method: Method): Type;
}.

Parameter scheme: Scheme.

Inductive Expression | {Input: Sort}: Type
:= einput (input: SumSort Input)
 | einvoke (receiver: Expression) (method: scheme.(Method)) (arguments: scheme.(MInput) method -> Expression)
 | eobject (interface: scheme.(Interface)) (methods: SCSet scheme.(Method)) (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (Input := cons (scheme.(MInput) method) Input)).

Arguments Expression : clear implicits.

Inductive UserType {Var: Type}: Type
:= utvariable (variable: Var)
 | utany
 | utinterface (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> UserType).

Arguments UserType : clear implicits.

Record UserMethodSignature {Var: Type} {Input: Type}: Type :=
{ umsinput (input: Input): UserType Var;
  umsresult: UserType Var;
}.

Arguments UserMethodSignature : clear implicits.

Record UserBodySignature {Var: Type}: Type :=
{ ubsmethods: SCSet scheme.(Method);
  ubsmethod (method: scheme.(Method)) (contains: SCSetContains ubsmethods method): UserMethodSignature Var (scheme.(MInput) method);
}.

Arguments UserBodySignature : clear implicits.

Record UserInterfaceSignature {Var: Type}: Type :=
{ uisvariance (parameter: Var): Sign;
  uisbody: UserBodySignature Var;
}.

Arguments UserInterfaceSignature : clear implicits.

Record Hierarchy: Type :=
{ hinterface (interface: scheme.(Interface)): UserInterfaceSignature (scheme.(IParameter) interface);
}.

Parameter hierarchy: Hierarchy.

Record Program: Type :=
{ pexpression: Expression nil;
  ptype: UserType Empty;
}.

Inductive UserVariance {Var: Type} {variance: Var -> Sign}: UserType Var -> Sign -> SProp
:= uvvariable (variable: Var): UserVariance (utvariable variable) (variance variable)
 | uvany (sign: Sign): UserVariance utany sign
 | uvinterface (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> UserType Var) (sign: Sign): (forall parameter: scheme.(IParameter) interface, UserVariance (arguments parameter) (multiply sign ((hierarchy.(hinterface) interface).(uisvariance) parameter))) -> UserVariance (utinterface interface arguments) sign.

Arguments UserVariance {_} _ _ _.

Record UserMethodSignatureV {Var Input: Type} {signature: UserMethodSignature Var Input} {variance: Var -> Sign}: SProp :=
{ umsinputv (input: Input): UserVariance variance (signature.(umsinput) input) negative;
  umsresultv: UserVariance variance signature.(umsresult) positive;
}.

Arguments UserMethodSignatureV {_ _} _ _.

Record UserBodySignatureV {Var: Type} {signature: UserBodySignature Var} {variance: Var -> Sign}: SProp :=
{ ubsmethodv (method: scheme.(Method)) (contains: SCSetContains signature.(ubsmethods) method): UserMethodSignatureV (signature.(ubsmethod) method contains) variance;
}.

Arguments UserBodySignatureV {_} _ _.

Record UserInterfaceSignatureV {Var: Type} {signature: UserInterfaceSignature Var}: SProp :=
{ uisbodyv: UserBodySignatureV signature.(uisbody) signature.(uisvariance); }.

Arguments UserInterfaceSignatureV {_} _.

Record HierarchyV: SProp :=
{ hinterfacev (interface: scheme.(Interface)): UserInterfaceSignatureV (hierarchy.(hinterface) interface); }.

Definition utfold {Var: Type} {T: Type} (fany: T) (finterface: forall interface: scheme.(Interface), (scheme.(IParameter) interface -> T) -> T) (fvar: Var -> T): UserType Var -> T
:= fix utfold (type: UserType Var): T
:= match type with
   | utvariable variable => fvar variable
   | utany => fany
   | utinterface interface arguments => finterface interface (fun parameter => utfold (arguments parameter))
   end.

Record TypeSpace: Type :=
{ SpaceType: Type;
  stany: SpaceType;
  stinterface (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> SpaceType): SpaceType;
  SubSpaceType: SpaceType -> SpaceType -> SProp;
  sstrefl (t: SpaceType): SubSpaceType t t;
  ssttrans (t t' t'': SpaceType): SubSpaceType t t' -> SubSpaceType t' t'' -> SubSpaceType t t'';
  sstvariance (interface: scheme.(Interface)) (arguments arguments': scheme.(IParameter) interface -> SpaceType): (forall parameter: scheme.(IParameter) interface, Signed SubSpaceType ((hierarchy.(hinterface) interface).(uisvariance) parameter) (arguments parameter) (arguments' parameter)) -> SubSpaceType (stinterface interface arguments) (stinterface interface arguments');
  sstinheritance (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> SpaceType): SubSpaceType (stinterface interface arguments) stany;
  UnReachable: SpaceType -> SProp;
  sstur (t t': SpaceType): SubSpaceType t t' -> UnReachable t' -> UnReachable t;
}.

Definition tsubst {Var: Type} {space: TypeSpace}: (Var -> space.(SpaceType)) -> UserType Var -> space.(SpaceType)
:= utfold space.(stany) space.(stinterface).

Record SpaceMethodSignature {space: TypeSpace} {Input: Type}: Type :=
{ smsinput (input: Input): space.(SpaceType);
  smsresult: space.(SpaceType);
}.

Arguments SpaceMethodSignature : clear implicits.

Definition mssubst {Var Input: Type} {space: TypeSpace} (substitution: Var -> space.(SpaceType)) (signature: UserMethodSignature Var Input): SpaceMethodSignature space Input :=
{| smsinput input := tsubst substitution (signature.(umsinput) input);
   smsresult := tsubst substitution signature.(umsresult);
|}.

Record SpaceBodySignature {space: TypeSpace}: Type :=
{ sbsmethods: SCSet scheme.(Method);
  sbsmethod (method: scheme.(Method)) (contains: SCSetContains sbsmethods method): SpaceMethodSignature space (scheme.(MInput) method);
}.

Arguments SpaceBodySignature : clear implicits.

Definition bssubst {Var: Type} {space: TypeSpace} (substitution: Var -> space.(SpaceType)) (signature: UserBodySignature Var): SpaceBodySignature space :=
{| sbsmethods := signature.(ubsmethods);
   sbsmethod method contains := mssubst substitution (signature.(ubsmethod) method contains);
|}.

Record SubSpaceMethodSignature {space: TypeSpace} {Input: Type} {signature signature': SpaceMethodSignature space Input}: SProp :=
{ ssmsinput (input: Input): space.(SubSpaceType) (signature'.(smsinput) input) (signature.(smsinput) input);
  ssmsresult: space.(SubSpaceType) signature.(smsresult) signature'.(smsresult);
}.

Arguments SubSpaceMethodSignature {_ _} _ _.

Record SubSpaceBodySignature {space: TypeSpace} {signature signature': SpaceBodySignature space}: SProp :=
{ ssbsmethods (method: scheme.(Method)): SCSetContains signature'.(sbsmethods) method -> SCSetContains signature.(sbsmethods) method;
  ssbsmethod (method: scheme.(Method)) (contains: SCSetContains signature'.(sbsmethods) method): SubSpaceMethodSignature (signature.(sbsmethod) method (ssbsmethods method contains)) (signature'.(sbsmethod) method contains);
}.

Arguments SubSpaceBodySignature {_} _ _.

Inductive CheckMethod {space: TypeSpace} {method: scheme.(Method)}: space.(SpaceType) -> SpaceMethodSignature space (scheme.(MInput) method) -> SProp
:= cmunreachable (treceiver: space.(SpaceType)) (signature: SpaceMethodSignature space (scheme.(MInput) method)): space.(UnReachable) treceiver -> CheckMethod treceiver signature
 | cminterface (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> space.(SpaceType)) (contains: SCSetContains (hierarchy.(hinterface) interface).(uisbody).(ubsmethods) method): CheckMethod (space.(stinterface) interface arguments) (mssubst arguments ((hierarchy.(hinterface) interface).(uisbody).(ubsmethod) method contains)).

Arguments CheckMethod {_} _ _.

Inductive CheckExpression {space: TypeSpace} | {Input: Sort} {context: SortElimination space.(SpaceType) Input}: Expression Input -> space.(SpaceType) -> SProp
:= cesub (expression: Expression Input) (t t': space.(SpaceType)): CheckExpression expression t -> space.(SubSpaceType) t t' -> CheckExpression expression t'
 | ceinput (input: SumSort Input): CheckExpression (einput input) (apply_elimination context input)
 | ceinvoke (ereceiver: Expression Input) (method: scheme.(Method)) (einputs: scheme.(MInput) method -> Expression Input) (treceiver: space.(SpaceType)) (signature: SpaceMethodSignature space (scheme.(MInput) method)): CheckMethod method treceiver signature -> CheckExpression ereceiver treceiver -> (forall input: scheme.(MInput) method, CheckExpression (einputs input) (signature.(smsinput) input)) -> CheckExpression (einvoke ereceiver method einputs) signature.(smsresult)
 | ceobject (interface: scheme.(Interface)) (methods: SCSet scheme.(Method)) (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (cons (scheme.(MInput) method) Input)) (arguments: scheme.(IParameter) interface -> space.(SpaceType)) (signatures: forall method: scheme.(Method), SCSetContains methods method -> SpaceMethodSignature space (scheme.(MInput) method)): SubSpaceBodySignature {| sbsmethods := methods; sbsmethod := signatures |} (bssubst arguments (hierarchy.(hinterface) interface).(uisbody)) -> (forall method: scheme.(Method), forall contains: SCSetContains methods method, CheckExpression (context := pair_elimination (signatures method contains).(smsinput) context) (bodies method contains) (signatures method contains).(smsresult)) -> CheckExpression (eobject interface methods bodies) (space.(stinterface) interface arguments).

Arguments CheckExpression _ {_} _ _ _.

Record ConsistentTypeSpace `{SSet scheme.(Interface)} {space: TypeSpace}: SProp :=
{ ctsinterface (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> space.(SpaceType)) (interface': scheme.(Interface)) (arguments': scheme.(IParameter) interface' -> space.(SpaceType)): space.(SubSpaceType) (space.(stinterface) interface arguments) (space.(stinterface) interface' arguments') -> existsSS e: eqS interface interface', forall parameter: scheme.(IParameter) interface, Signed space.(SubSpaceType) ((hierarchy.(hinterface) interface).(uisvariance) parameter) (arguments parameter) (arguments' (convert e scheme.(IParameter) parameter));
  ctsanyunreachable: space.(UnReachable) space.(stany) -> FalseS;
  ctsanyinterface (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> space.(SpaceType)): space.(SubSpaceType) space.(stany) (space.(stinterface) interface arguments) -> FalseS;
  ctsinterfaceunreachable (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> space.(SpaceType)): space.(UnReachable) (space.(stinterface) interface arguments) -> FalseS;
}.

Arguments ConsistentTypeSpace {_} _.

Record ProgramV `{SSet scheme.(Interface)} {program: Program}: SProp :=
{ phierarchyv: HierarchyV;
  pexpressionv: existsTSS space: TypeSpace, ConsistentTypeSpace space & CheckExpression space nil_elimination program.(pexpression) (tsubst emptye program.(ptype));
}.

Arguments ProgramV {_} _.


(* ---- part A ---- *)
Require Import List. Import ListNotations.

Section Enum.
Context {T: Type} {FT: Finite T}.

Definition enum_here (k0: BPath) (head: Optional): (PresentS head -> BTContains (sftrunk T) k0) -> list T
:= match head as h return (PresentS h -> BTContains (sftrunk T) k0) -> list T with
   | oabsent => fun _ => nil
   | opresent => fun c => cons (fpath T k0 (c trueS)) nil
   end.

Fixpoint enum_aux (tr: BTrunk): forall (k: BPath -> BPath) (pf: forall path, BTContains tr path -> BTContains (sftrunk T) (k path)), list T
:= match tr as tr return forall (k: BPath -> BPath) (pf: forall path, BTContains tr path -> BTContains (sftrunk T) (k path)), list T with
   | bleaf => fun _ _ => nil
   | bbranch head f s => fun k pf =>
       enum_here (k bend) head (fun c => pf bend c)
       ++ enum_aux f (fun x => k (bfirst x)) (fun path c => pf (bfirst path) c)
       ++ enum_aux s (fun x => k (bsecond x)) (fun path c => pf (bsecond path) c)
   end.

Definition enum_of: list T := enum_aux (sftrunk T) (fun x => x) (fun _ c => c).

Lemma enum_aux_complete (tr: BTrunk): forall k pf (path: BPath) (c: BTContains tr path) (t: T), k path = scpath t -> In t (enum_aux tr k pf).
Proof.
  induction tr as [|head f IHf s IHs]; intros k pf path c t e; simpl in *.
  - exact (falseSe c).
  - destruct path as [|path|path].
    + apply in_or_app; left. unfold enum_here.
      destruct head.
      * exact (falseSe c).
      * simpl. left. apply scpath_inj.
        rewrite <- e. symmetry. apply eqS_eq. exact (fpath_eqS _ _).
    + apply in_or_app; right. apply in_or_app; left. eapply IHf; eauto.
    + apply in_or_app; right. apply in_or_app; right. eapply IHs; eauto.
Qed.

Lemma enum_of_complete (t: T): In t enum_of.
Proof.
  unfold enum_of. eapply enum_aux_complete; [|reflexivity]. exact (sfcontains t).
Qed.
End Enum.

(* ---- part B1 ---- *)
Require Import List Lia. Import ListNotations.

Inductive Tok: Type := PRecv | PArg (k: BPath) | PBody (m: BPath).
Definition Pos: Type := list Tok.
Inductive Atom: Type :=
 | AObj (pi: Pos) (c: BPath)
 | ARes (pi: Pos)
 | ARecv (pi: Pos) (i c: BPath)
 | AExt (pi: Pos) (m k: BPath).

Lemma Tok_eq_dec (a b: Tok): {a = b} + {a <> b}.
Proof. decide equality; apply BPath_eq_dec. Defined.
Lemma Pos_eq_dec (a b: Pos): {a = b} + {a <> b}.
Proof. apply list_eq_dec. apply Tok_eq_dec. Defined.
Lemma Atom_eq_dec (a b: Atom): {a = b} + {a <> b}.
Proof. decide equality; try apply Pos_eq_dec; apply BPath_eq_dec. Defined.

Inductive Ty: Type :=
 | tany
 | tvar (a: Atom)
 | tinst (I: scheme.(Interface)) (cs: list (BPath * Ty)).

Fixpoint look (c: BPath) (cs: list (BPath * Ty)): Ty
:= match cs with
   | nil => tany
   | (c', t) :: r => if BPath_eq_dec c c' then t else look c r
   end.



Fixpoint ty_size (t: Ty): nat
:= match t with
   | tinst _ cs => S (S ((fix go (cs: list (BPath * Ty)): nat := match cs with nil => 0 | (_, t) :: r => ty_size t + go r end) cs))
   | _ => 1
   end.

Fixpoint cs_size (cs: list (BPath * Ty)): nat
:= match cs with nil => 0 | (_, t) :: r => ty_size t + cs_size r end.

Lemma ty_size_inst I cs: ty_size (tinst I cs) = S (S (cs_size cs)).
Proof. simpl. f_equal. Qed.

Lemma look_size c cs: ty_size (look c cs) <= cs_size cs \/ look c cs = tany.
Proof.
  induction cs as [|[c' t] r IH]; simpl; auto.
  destruct (BPath_eq_dec c c'); simpl; [left; lia|].
  destruct IH as [IH|IH]; [left; lia|right; auto].
Qed.

Lemma look_size' c cs: ty_size (look c cs) <= S (cs_size cs).
Proof. destruct (look_size c cs) as [H|H]; [lia|rewrite H; simpl; lia]. Qed.

Lemma look_lt I c cs: ty_size (look c cs) < ty_size (tinst I cs).
Proof.
  destruct (look_size c cs) as [H|H]; rewrite ty_size_inst; [lia|rewrite H; simpl; lia].
Qed.

Lemma in_cs_size c t cs: In (c, t) cs -> ty_size t <= cs_size cs.
Proof.
  induction cs as [|[c' t'] r IH]; simpl; [intros []|]. intros [h|h].
  - injection h as e1 e2. subst. lia.
  - specialize (IH h). lia.
Qed.



(* ---- part B2 ---- *)
Require Import List Lia. Import ListNotations.

Definition var (I: scheme.(Interface)) (p: scheme.(IParameter) I): Sign
:= (hierarchy.(hinterface) I).(uisvariance) p.

Definition SignedP (R: Ty -> Ty -> Prop) (s: Sign) (a b: Ty): Prop
:= match s with negative => R b a | positive => R a b end.

Definition IsDef (T: Ty): Prop := T = tany \/ exists I cs, T = tinst I cs.

Section Pres.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Variables (E: Atom -> Atom -> Prop) (LB UB: Atom -> Ty -> Prop).

Inductive Closed: Ty -> Ty -> Prop :=
 | ClAny t: Closed t tany
 | ClAnyVar mu: LB mu tany -> Closed tany (tvar mu)
 | ClVV nu mu: E nu mu -> Closed (tvar nu) (tvar mu)
 | ClVI nu I cs: UB nu (tinst I cs) -> Closed (tvar nu) (tinst I cs)
 | ClIV mu I cs: LB mu (tinst I cs) -> Closed (tinst I cs) (tvar mu)
 | ClII I cs cs': (forall p: scheme.(IParameter) I, (var I p = positive -> Closed (look (scpath p) cs) (look (scpath p) cs')) /\ (var I p = negative -> Closed (look (scpath p) cs') (look (scpath p) cs))) -> Closed (tinst I cs) (tinst I cs').

Inductive Step (R: Ty -> Ty -> Prop): Ty -> Ty -> Prop :=
 | StId t: Step t t
 | StAny t: Step t tany
 | StVar nu mu: E nu mu -> Step (tvar nu) (tvar mu)
 | StInst I cs cs': (forall p: scheme.(IParameter) I, SignedP R (var I p) (look (scpath p) cs) (look (scpath p) cs')) -> Step (tinst I cs) (tinst I cs')
 | StUB nu T t': UB nu T -> R T t' -> Step (tvar nu) t'
 | StLB mu T t: LB mu T -> R t T -> Step t (tvar mu).

Definition Sim (R: Ty -> Ty -> Prop): Prop := forall x z, R x z -> Step R x z.

Definition Le (x z: Ty): Prop := exists R, R x z /\ Sim R.

Lemma Step_mono (R R': Ty -> Ty -> Prop) (H: forall a b, R a b -> R' a b) x z: Step R x z -> Step R' x z.
Proof.
  intros s. destruct s; try (constructor; assumption).
  - apply StInst. intros p. specialize (H0 p). destruct (var I p); simpl in *; apply H; exact H0.
  - eapply StUB; eauto.
  - eapply StLB; eauto.
Qed.

Hypotheses (Erefl: forall nu, E nu nu) (Etrans: forall a b c, E a b -> E b c -> E a c)
  (LBprop: forall nu mu T, E nu mu -> LB nu T -> LB mu T)
  (UBprop: forall nu mu T, E nu mu -> UB mu T -> UB nu T)
  (LBdef: forall nu T, LB nu T -> IsDef T)
  (UBdef: forall nu T, UB nu T -> exists I cs, T = tinst I cs)
  (bridge: forall nu T T', LB nu T -> UB nu T' -> Closed T T').

Lemma le_refl x: Le x x.
Proof. exists eq. split; [reflexivity|]. intros a b e. subst. constructor. Qed.

Section Trans.
Variables (R1 R2: Ty -> Ty -> Prop) (S1: Sim R1) (S2: Sim R2).
Definition R0 (x y: Ty): Prop := R1 x y \/ R2 x y \/ x = y.
Lemma SimR0: Sim R0.
Proof.
  intros x z [h|[h|h]].
  - eapply Step_mono; [|apply S1; exact h]. intros; left; assumption.
  - eapply Step_mono; [|apply S2; exact h]. intros; right; left; assumption.
  - subst. constructor.
Qed.
Lemma R0_refl x: R0 x x. Proof. right; right; reflexivity. Qed.

Definition RR (x z: Ty): Prop := exists y y', R0 x y /\ (y = y' \/ Closed y y') /\ R0 y' z.
Lemma R0_RR x z: R0 x z -> RR x z.
Proof. intros h. exists x, x. split; [apply R0_refl|]. split; [left; reflexivity|exact h]. Qed.
Lemma Cl_RR x z: Closed x z -> RR x z.
Proof. intros h. exists x, z. split; [apply R0_refl|]. split; [right; exact h|apply R0_refl]. Qed.
Lemma R0R0_RR x y z: R0 x y -> R0 y z -> RR x z.
Proof. intros h1 h2. exists y, y. split; [exact h1|]. split; [left; reflexivity|exact h2]. Qed.
Lemma RR_chain x y y' z: R0 x y -> Closed y y' -> R0 y' z -> RR x z.
Proof. intros h1 h2 h3. exists y, y'. split; [exact h1|]. split; [right; exact h2|exact h3]. Qed.

Lemma ClStep x z: Closed x z -> Step RR x z.
Proof.
  intros c. destruct c.
  - constructor.
  - eapply StLB; [eassumption|]. apply R0_RR, R0_refl.
  - constructor; assumption.
  - eapply StUB; [eassumption|]. apply R0_RR, R0_refl.
  - eapply StLB; [eassumption|]. apply R0_RR, R0_refl.
  - apply StInst. intros p. destruct (H p) as [h1 h2]. destruct (var I p) eqn:e; simpl; apply Cl_RR; auto.
Qed.

Definition C' (a b: Ty): Prop := a = b \/ Closed a b.

Lemma SP_chain s a b c d: SignedP R0 s a b -> SignedP C' s b c -> SignedP R0 s c d -> SignedP RR s a d.
Proof.
  destruct s; simpl; intros h1 h2 h3.
  - exists c, b. split; [exact h3|]. split; [exact h2|exact h1].
  - exists b, c. split; [exact h1|]. split; [exact h2|exact h3].
Qed.

Lemma SP_refl s a: SignedP R0 s a a. Proof. destruct s; apply R0_refl. Qed.

Lemma ClII_SP I cs cs' (H: forall p: scheme.(IParameter) I, (var I p = positive -> Closed (look (scpath p) cs) (look (scpath p) cs')) /\ (var I p = negative -> Closed (look (scpath p) cs') (look (scpath p) cs))) p: SignedP C' (var I p) (look (scpath p) cs) (look (scpath p) cs').
Proof.
  destruct (H p) as [h1 h2]. destruct (var I p) eqn:e; simpl.
  - right. apply h2. reflexivity.
  - right. apply h1. reflexivity.
Qed.

Lemma Key2 x I cs1 cs' z (hc: forall p: scheme.(IParameter) I, (var I p = positive -> Closed (look (scpath p) cs1) (look (scpath p) cs')) /\ (var I p = negative -> Closed (look (scpath p) cs') (look (scpath p) cs1))):
  R0 x (tinst I cs1) -> R0 (tinst I cs') z -> Step RR x z.
Proof.
  intros hx hz.
  pose proof (SimR0 _ _ hx) as sx. pose proof (SimR0 _ _ hz) as sz.
  inversion sz; subst; try (constructor; fail); try discriminate.
  - (* sz Id *)
    inversion sx; subst; try discriminate.
    + apply ClStep. constructor. exact hc.
    + apply StInst. intros p. eapply SP_chain; [eauto|apply ClII_SP; exact hc|apply SP_refl].
    + eapply StUB; [eassumption|]. eapply RR_chain; [eassumption|constructor; exact hc|apply R0_refl].
  - (* sz Inst *)
    inversion sx; subst; try discriminate.
    + apply StInst. intros p. eapply SP_chain; [apply SP_refl|apply ClII_SP; exact hc|eauto].
    + apply StInst. intros p. eapply SP_chain; [eauto|apply ClII_SP; exact hc|eauto].
    + eapply StUB; [eassumption|]. eapply RR_chain; [eassumption|constructor; exact hc|exact hz].
  - eapply StLB; [eassumption|]. eapply RR_chain; [exact hx|constructor; exact hc|eassumption].
Qed.
Lemma SP_C'refl s a: SignedP C' s a a. Proof. destruct s; left; reflexivity. Qed.


(* T is a definite lower bound and Closed T T' with T' an instance *)
Lemma Key2def x T T' z: IsDef T -> (exists I cs, T' = tinst I cs) -> R0 x T -> Closed T T' -> R0 T' z -> Step RR x z.
Proof.
  intros dT [I [cs' e]] hx hc hz. subst T'.
  destruct dT as [e|[I1 [cs1 e]]]; subst.
  - inversion hc.
  - inversion hc; subst. eapply Key2; eassumption.
Qed.

Lemma RR_R0 x z: R0 x z -> RR x z. Proof. apply R0_RR. Qed.

Lemma Key_eq x y z: R0 x y -> R0 y z -> Step RR x z.
Proof.
  intros hx hz.
  pose proof (SimR0 _ _ hx) as sx. pose proof (SimR0 _ _ hz) as sz. pose proof sx as sx0. pose proof sz as sz0.
  inversion sz as [|?|? ? hE|? ? ? hch|? ? ? hU hR|? ? ? hL hR]; subst.
  - eapply Step_mono; [exact R0_RR|exact sx0].
  - constructor.
  - inversion sx; subst.
    + constructor; assumption.
    + constructor; eapply Etrans; eassumption.
    + eapply StUB; [eassumption|]. eapply R0R0_RR; eassumption.
    + eapply StLB; [eapply LBprop; eassumption|]. apply R0_RR; assumption.
  - inversion sx; subst.
    + eapply Step_mono; [exact R0_RR|exact sz0].
    + apply StInst. intros p. eapply SP_chain; [eauto|apply SP_C'refl|eauto].
    + eapply StUB; [eassumption|]. eapply R0R0_RR; eassumption.
  - inversion sx; subst.
    + eapply Step_mono; [exact R0_RR|exact sz0].
    + eapply StUB; [eapply UBprop; eassumption|]. apply R0_RR; assumption.
    + eapply StUB; [eassumption|]. eapply R0R0_RR; eassumption.
    + destruct (UBdef _ _ hU) as [I [cs e]]. eapply Key2def; [eapply LBdef; eassumption|exists I, cs; exact e|eassumption|eapply bridge; eassumption|exact hR].
  - eapply StLB; [eassumption|]. eapply R0R0_RR; eassumption.
Qed.
Lemma Key_cl x y y' z: R0 x y -> Closed y y' -> R0 y' z -> Step RR x z.
Proof.
  intros hx hc hz.
  assert (hCl: forall x y y' z, R0 x y -> Closed y y' -> R0 y' z -> RR x z).
  { intros. eapply RR_chain; eassumption. }
  pose proof (SimR0 _ _ hz) as sz. pose proof sz as sz0.
  pose proof (SimR0 _ _ hx) as sx. pose proof sx as sx0.
  inversion hc; subst.
  - (* ClAny *)
    inversion sz; subst; try constructor.
    eapply StLB; [eassumption|]. eapply RR_chain; eassumption.
  - (* ClAnyVar *)
    inversion sz; subst.
    + eapply StLB; [eassumption|]. apply R0_RR; assumption.
    + constructor.
    + eapply StLB; [eapply LBprop; eassumption|]. apply R0_RR; assumption.
    + match goal with Hu: UB ?m ?T, Hl: LB ?m tany |- _ => destruct (UBdef _ _ Hu) as [I [cs e]]; subst; pose proof (bridge _ _ _ Hl Hu) as b; inversion b end.
    + eapply StLB; [eassumption|]. eapply RR_chain; eassumption.
  - (* ClVV *)
    inversion sz; subst; try (constructor; fail).
    + (* Id: z = tvar mu *)
      inversion sx; subst.
      * constructor; assumption.
      * constructor; eapply Etrans; eassumption.
      * eapply StUB; [eassumption|]. eapply RR_chain; eassumption.
      * eapply StLB; [eapply LBprop; eassumption|]. apply R0_RR; assumption.
    + (* Var *)
      inversion sx; subst.
      * constructor; eapply Etrans; eassumption.
      * constructor; eapply Etrans; [eapply Etrans|]; eassumption.
      * eapply StUB; [eassumption|]. eapply RR_chain; eassumption.
      * eapply StLB; [eapply LBprop; [|eapply LBprop]; eassumption|]. apply R0_RR; assumption.
    + (* UB *)
      inversion sx; subst.
      * eapply StUB; [eapply UBprop; eassumption|]. apply R0_RR; assumption.
      * eapply StUB; [eapply UBprop; [|eapply UBprop]; eassumption|]. apply R0_RR; assumption.
      * eapply StUB; [eassumption|]. eapply RR_chain; eassumption.
      * destruct (UBdef _ _ H1) as [I [cs e]]. eapply Key2def; [eapply LBdef; eassumption|exists I, cs; exact e|eassumption|eapply bridge; [eapply LBprop; eassumption|eassumption]|eassumption].
    + eapply StLB; [eassumption|]. eapply RR_chain; eassumption.
  - (* ClVI *)
    inversion sz; subst; try (constructor; fail).
    + inversion sx; subst.
      * eapply StUB; [eassumption|]. apply R0_RR; assumption.
      * eapply StUB; [eapply UBprop; eassumption|]. apply R0_RR; assumption.
      * eapply StUB; [eassumption|]. eapply RR_chain; eassumption.
      * eapply Key2def; [eapply LBdef; eassumption|exists I, cs; reflexivity|eassumption|eapply bridge; eassumption|assumption].
    + inversion sx; subst.
      * eapply StUB; [eassumption|]. apply R0_RR; assumption.
      * eapply StUB; [eapply UBprop; eassumption|]. apply R0_RR; assumption.
      * eapply StUB; [eassumption|]. eapply RR_chain; eassumption.
      * eapply Key2def; [eapply LBdef; eassumption|exists I, cs; reflexivity|eassumption|eapply bridge; eassumption|assumption].
    + eapply StLB; [eassumption|]. eapply RR_chain; eassumption.
  - (* ClIV *)
    inversion sz; subst; try (constructor; fail).
    + eapply StLB; [eassumption|]. apply R0_RR; assumption.
    + eapply StLB; [eapply LBprop; eassumption|]. apply R0_RR; assumption.
    + match goal with Hu: UB _ _ |- _ => destruct (UBdef _ _ Hu) as [I' [cs' e]] end. eapply Key2def; [right; do 2 eexists; reflexivity|exists I', cs'; exact e|eassumption|eapply bridge; eassumption|eassumption].
    + eapply StLB; [eassumption|]. eapply RR_chain; eassumption.
  - (* ClII *)
    eapply Key2; eassumption.
Qed.

Lemma Key x y y' z: R0 x y -> C' y y' -> R0 y' z -> Step RR x z.
Proof.
  intros hx [e|hc] hz; subst.
  - eapply Key_eq; eassumption.
  - eapply Key_cl; eassumption.
Qed.

Lemma SimRR: Sim RR.
Proof. intros x z [y [y' [h1 [h2 h3]]]]. eapply Key; eassumption. Qed.

End Trans.

Lemma le_trans x y z: Le x y -> Le y z -> Le x z.
Proof.
  intros [R1 [h1 S1]] [R2 [h2 S2]]. exists (RR R1 R2). split.
  - exists y, y. split; [left; exact h1|]. split; [left; reflexivity|]. right; left; exact h2.
  - eapply SimRR; eassumption.
Qed.

Lemma le_any x: Le x tany.
Proof. exists (fun a b => b = tany). split; [reflexivity|]. intros a b e; subst. constructor. Qed.

Lemma Closed_Le x y: Closed x y -> Le x y.
Proof.
  intros h. exists (fun a b => Closed a b \/ a = b). split; [left; exact h|].
  intros a b [c|e].
  - destruct c.
    + constructor.
    + eapply StLB; [eassumption|]. right; reflexivity.
    + constructor; assumption.
    + eapply StUB; [eassumption|]. right; reflexivity.
    + eapply StLB; [eassumption|]. right; reflexivity.
    + apply StInst. intros p. destruct (H p) as [h1 h2]. destruct (var I p) eqn:ev; simpl; left; auto.
  - subst. constructor.
Qed.

Lemma Le_Step x y: Le x y -> Step Le x y.
Proof.
  intros [R [h S]]. eapply Step_mono; [|apply S; exact h]. intros a b hab. exists R. split; assumption.
Qed.

Lemma Le_Sim: Sim Le.
Proof. intros x y h. apply Le_Step; exact h. Qed.
End Pres.

(* ---- part B3 ---- *)
Require Import List Lia Eqdep_dec. Import ListNotations.

Record Pres: Type := mkPres
{ pE: Atom -> Atom -> Prop;
  pLB: Atom -> Ty -> Prop;
  pUB: Atom -> Ty -> Prop;
}.

Section Space.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.

Record Laws (E: Atom -> Atom -> Prop) (LB UB: Atom -> Ty -> Prop): Prop := mkLaws
{ lEtrans: forall a b c, E a b -> E b c -> E a c;
  lLBprop: forall nu mu T, E nu mu -> LB nu T -> LB mu T;
  lUBprop: forall nu mu T, E nu mu -> UB mu T -> UB nu T;
  lLBdef: forall nu T, LB nu T -> IsDef T;
  lUBdef: forall nu T, UB nu T -> exists I cs, T = tinst I cs;
  lbridge: forall nu T T', LB nu T -> UB nu T' -> Closed E LB UB T T';
}.

Definition mkTy (I: scheme.(Interface)) (args: scheme.(IParameter) I -> Ty): Ty
:= tinst I (map (fun p => (scpath p, args p)) enum_of).

Lemma look_map_in (I: scheme.(Interface)) (args: scheme.(IParameter) I -> Ty) (l: list (scheme.(IParameter) I)) p: In p l -> look (scpath p) (map (fun q => (scpath q, args q)) l) = args p.
Proof.
  induction l as [|q l IH]; simpl; intros h; [destruct h|].
  destruct (BPath_eq_dec (scpath p) (scpath q)) as [e|ne].
  - apply scpath_inj in e. subst. reflexivity.
  - apply IH. destruct h as [h|h]; [subst; exfalso; apply ne; reflexivity|exact h].
Qed.

Lemma look_mkTy I args p: look (scpath p) (match mkTy I args with tinst _ cs => cs | _ => nil end) = args p.
Proof. unfold mkTy. apply look_map_in. apply enum_of_complete. Qed.

Lemma sq_forall {A: Type} (l: list A) (Qp: A -> Prop) (Qs: A -> SProp)
  (conv: forall a, Qs a -> forall Q: SProp, (Qp a -> Q) -> Q) (H: forall a, Qs a) (Q: SProp)
  : ((forall a, In a l -> Qp a) -> Q) -> Q.
Proof.
  induction l as [|a0 l IH]; intros k.
  - apply k. intros a h. destruct h.
  - apply (conv a0 (H a0) Q). intros q0. apply IH. intros all'. apply k.
    intros a ina. destruct ina as [e|ina]; [subst; exact q0|apply all'; exact ina].
Qed.

Lemma convert_refl (I: scheme.(Interface)) `{ss: SSet scheme.(Interface)} (e: eqS I I) (p: scheme.(IParameter) I): convert e scheme.(IParameter) p = p.
Proof.
  unfold convert. generalize (eqS_eq e) as h. intros h.
  assert (h = eq_refl) as ->; [|reflexivity].
  apply UIP_dec. intros x y. destruct (dec_eq x y); [left|right]; assumption.
Qed.

Context (E: Atom -> Atom -> Prop) (LB UB: Atom -> Ty -> Prop) (Lw: Laws E LB UB).
Notation PLe := (Le E LB UB).

Definition LeS (x y: Ty): SProp := forall Q: SProp, (PLe x y -> Q) -> Q.
Lemma LeS_intro x y: PLe x y -> LeS x y. Proof. intros h Q k. exact (k h). Qed.
Lemma LeS_refl x: LeS x x. Proof. apply LeS_intro, le_refl. Qed.
Lemma LeS_trans x y z: LeS x y -> LeS y z -> LeS x z.
Proof.
  intros h1 h2 Q k. apply h1. intros a. apply h2. intros b. apply k.
  eapply le_trans; [exact (lEtrans E LB UB Lw)|exact (lLBprop E LB UB Lw)|exact (lUBprop E LB UB Lw)|exact (lLBdef E LB UB Lw)|exact (lUBdef E LB UB Lw)|exact (lbridge E LB UB Lw)|exact a|exact b].
Qed.

Lemma Le_var I (args args': scheme.(IParameter) I -> Ty): (forall p, SignedP PLe (var I p) (args p) (args' p)) -> PLe (mkTy I args) (mkTy I args').
Proof.
  intros all. exists (fun a b => PLe a b \/ (a = mkTy I args /\ b = mkTy I args')). split.
  - right. split; reflexivity.
  - intros a b [h|[ea eb]].
    + eapply Step_mono; [|apply Le_Step; exact h]. intros; left; assumption.
    + subst. unfold mkTy. apply StInst. intros p.
      rewrite !look_map_in by apply enum_of_complete.
      specialize (all p); destruct (var I p) eqn:ev; simpl in *; left; exact all.
Qed.

Lemma conv_var I (a b: Ty) (p: scheme.(IParameter) I): Signed LeS (var I p) a b -> forall Q: SProp, (SignedP PLe (var I p) a b -> Q) -> Q.
Proof.
  intros s Q k. unfold var in *. destruct ((hierarchy.(hinterface) I).(uisvariance) p); simpl in *; apply s; exact k.
Qed.

Lemma LeS_var I (args args': scheme.(IParameter) I -> Ty): (forall p, Signed LeS (var I p) (args p) (args' p)) -> LeS (mkTy I args) (mkTy I args').
Proof.
  intros H Q k.
  apply (sq_forall enum_of (fun p => SignedP PLe (var I p) (args p) (args' p)) (fun p => Signed LeS (var I p) (args p) (args' p)) (fun p => conv_var I (args p) (args' p) p) H Q).
  intros all. apply k. apply Le_var. intros p. apply all. apply enum_of_complete.
Qed.

Lemma inv_eq I (args: scheme.(IParameter) I -> Ty) I' (args': scheme.(IParameter) I' -> Ty): PLe (mkTy I args) (mkTy I' args') -> I = I'.
Proof.
  intros h. apply Le_Step in h. unfold mkTy in h. inversion h; subst; reflexivity.
Qed.

Lemma inv_children I (args args': scheme.(IParameter) I -> Ty): PLe (mkTy I args) (mkTy I args') -> forall p, SignedP PLe (var I p) (args p) (args' p).
Proof.
  intros h p. pose proof (Le_Step _ _ _ _ _ h) as st. unfold mkTy in st.
  inversion st; subst.
  - apply (f_equal (look (scpath p))) in H1. rewrite !look_map_in in H1 by apply enum_of_complete. rewrite H1. destruct (var I p); simpl; apply le_refl.
  - pose proof (H0 p) as hp. rewrite !look_map_in in hp by apply enum_of_complete. exact hp.
Qed.

Lemma inv_any I (args: scheme.(IParameter) I -> Ty): PLe tany (mkTy I args) -> False.
Proof. intros h. apply Le_Step in h. unfold mkTy in h. inversion h. Qed.

Definition UnR (t: Ty): SProp := forall T, IsDef T -> LeS T t -> FalseS.

Definition PSpace: TypeSpace :=
{| SpaceType := Ty;
   stany := tany;
   stinterface := mkTy;
   SubSpaceType := LeS;
   sstrefl := LeS_refl;
   ssttrans := LeS_trans;
   sstvariance := LeS_var;
   sstinheritance := fun I args => LeS_intro _ _ (le_any E LB UB _);
   UnReachable := UnR;
   sstur := fun t t' h u T d l => u T d (LeS_trans _ _ _ l h);
|}.

Lemma PSpace_consistent `{ss: SSet scheme.(Interface)}: ConsistentTypeSpace PSpace.
Proof.
  constructor.
  - intros I args I' args' h.
    refine (h _ (fun hle => _)).
    pose proof (inv_eq _ _ _ _ hle) as e. destruct e.
    pose proof (inv_children _ _ _ hle) as hc.
    refine (@ex_introSS _ _ (eqS_refl I) _).
    intros p. cbn.
    rewrite convert_refl.
    pose proof (hc p) as hp. unfold var in hp. destruct ((hierarchy.(hinterface) I).(uisvariance) p); simpl in *; apply LeS_intro; exact hp.
  - intros u. exact (u tany (or_introl eq_refl) (LeS_refl tany)).
  - intros I args h. refine (h _ (fun hle => _)). exact (false_falseS (inv_any _ _ hle)).
  - intros I args u. exact (u (mkTy I args) (or_intror (ex_intro _ I (ex_intro _ _ eq_refl))) (LeS_refl _)).
Qed.
End Space.

(* ---- part C1 ---- *)
Require Import List Lia Bool. Import ListNotations.

Definition aeqb (a b: Atom): bool := if Atom_eq_dec a b then true else false.
Lemma aeqb_iff a b: aeqb a b = true <-> a = b.
Proof. unfold aeqb. destruct (Atom_eq_dec a b); split; intros; congruence. Qed.

Fixpoint cs_eqb_aux (eq: Ty -> Ty -> bool) (l1 l2: list (BPath * Ty)): bool
:= match l1, l2 with
   | nil, nil => true
   | (c, t) :: r, (c', t') :: r' => (if BPath_eq_dec c c' then true else false) && eq t t' && cs_eqb_aux eq r r'
   | _, _ => false
   end.

Lemma cs_eqb_aux_sound f (Hf: forall a b, f a b = true -> a = b) l1: forall l2, cs_eqb_aux f l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|[c t] r IH]; intros [|[c' t'] r'] h; simpl in h; try discriminate; [reflexivity|].
  apply andb_true_iff in h as [h h3]. apply andb_true_iff in h as [h1 h2].
  destruct (BPath_eq_dec c c'); [|discriminate]. subst. apply Hf in h2. subst. f_equal. apply IH. exact h3.
Qed.

Lemma cs_eqb_aux_refl f l: (forall c t, In (c, t) l -> f t t = true) -> cs_eqb_aux f l l = true.
Proof.
  induction l as [|[c t] r IH]; intros H; simpl; [reflexivity|].
  destruct (BPath_eq_dec c c); [|congruence]. simpl.
  rewrite (H c t (or_introl eq_refl)). simpl. apply IH. intros c0 t0 h. eapply H. right; exact h.
Qed.

Section Eq.
Context {Interface_Finite: Finite scheme.(Interface)}.

Fixpoint ty_eqb (n: nat) (a b: Ty): bool
:= match n with
   | 0 => false
   | S n => match a, b with
            | tany, tany => true
            | tvar x, tvar y => aeqb x y
            | tinst Ia cs, tinst Ja ds => (if dec_eq Ia Ja then true else false) && cs_eqb_aux (ty_eqb n) cs ds
            | _, _ => false
            end
   end.

Lemma ty_eqb_sound n: forall a b, ty_eqb n a b = true -> a = b.
Proof.
  induction n; intros a b h; simpl in h; [discriminate|].
  destruct a, b; try discriminate; try reflexivity.
  - apply aeqb_iff in h. subst. reflexivity.
  - apply andb_true_iff in h as [h1 h2]. destruct (dec_eq I I0); [|discriminate]. subst.
    f_equal. eapply cs_eqb_aux_sound; [exact IHn|exact h2].
Qed.

Lemma ty_eqb_refl n: forall a, ty_size a <= n -> ty_eqb n a a = true.
Proof.
  induction n; intros a h; [destruct a; simpl in h; lia|].
  destruct a; simpl; try reflexivity.
  - apply aeqb_iff. reflexivity.
  - destruct (dec_eq I I); [|congruence]. simpl. apply cs_eqb_aux_refl. intros c t hin.
    apply IHn. apply in_cs_size in hin. rewrite ty_size_inst in h. lia.
Qed.

Definition teqb (a b: Ty): bool := ty_eqb (ty_size a) a b.
Lemma teqb_iff a b: teqb a b = true <-> a = b.
Proof.
  split; intros h; [eapply ty_eqb_sound; exact h|]. subst. apply ty_eqb_refl. lia.
Qed.
End Eq.

Inductive Fact: Type := FE (a b: Atom) | FL (a: Atom) (t: Ty) | FU (a: Atom) (t: Ty) | FFail.

Section Alg.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.

Definition fact_eqb (f g: Fact): bool
:= match f, g with
   | FE a b, FE a' b' => aeqb a a' && aeqb b b'
   | FL a t, FL a' t' => aeqb a a' && teqb t t'
   | FU a t, FU a' t' => aeqb a a' && teqb t t'
   | FFail, FFail => true
   | _, _ => false
   end.

Lemma fact_eqb_iff f g: fact_eqb f g = true <-> f = g.
Proof.
  destruct f, g; simpl; split; intros h; try discriminate; try reflexivity;
  repeat (match goal with
          | H: _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
          | H: aeqb _ _ = true |- _ => apply aeqb_iff in H
          | H: teqb _ _ = true |- _ => apply teqb_iff in H
          end); subst; try reflexivity; try congruence.
  all: injection h as; subst; apply andb_true_iff; split; first [apply aeqb_iff|apply teqb_iff]; reflexivity.
Qed.

Definition mem (f: Fact) (l: list Fact): bool := existsb (fact_eqb f) l.
Lemma mem_iff f l: mem f l = true <-> In f l.
Proof.
  unfold mem. rewrite existsb_exists. split.
  - intros [g [h1 h2]]. apply fact_eqb_iff in h2. subst. exact h1.
  - intros h. exists f. split; [exact h|]. apply fact_eqb_iff. reflexivity.
Qed.

Fixpoint dec (n: nat) (t t': Ty): list Fact
:= match n with
   | 0 => [FFail]
   | S n => match t, t' with
                   | _, tany => nil
                   | tany, tvar m => [FL m tany]
                   | tany, _ => [FFail]
                   | tvar a, tvar b => [FE a b]
                   | tvar a, _ => [FU a t']
                   | _, tvar b => [FL b t]
                   | tinst Ia cs, tinst Ja ds =>
                       if dec_eq Ia Ja
                       then flat_map (fun p => match var Ia p with
                                               | positive => dec n (look (scpath p) cs) (look (scpath p) ds)
                                               | negative => dec n (look (scpath p) ds) (look (scpath p) cs)
                                               end) enum_of
                       else [FFail]
                   end
   end.

Definition decf (t t': Ty): list Fact := dec (S (ty_size t + ty_size t')) t t'.

Section Closure.
Variable fs: list Fact.
Definition fE (a b: Atom): Prop := In (FE a b) fs.
Definition fLB (a: Atom) (t: Ty): Prop := In (FL a t) fs.
Definition fUB (a: Atom) (t: Ty): Prop := In (FU a t) fs.

Lemma dec_closed n: forall t t', (forall f, In f (dec n t t') -> In f fs) -> ~ In FFail fs -> Closed fE fLB fUB t t'.
Proof.
  induction n as [|n IH]; intros t t' hs nf; simpl in hs.
  - exfalso. apply nf. apply hs. left. reflexivity.
  - destruct t' as [|b|Ja ds].
    + constructor.
    + destruct t as [|a|Ia cs]; simpl in hs; constructor; apply hs; left; reflexivity.
    + destruct t as [|a|Ia cs]; simpl in hs.
      * exfalso. apply nf. apply hs. left. reflexivity.
      * constructor. apply hs. left; reflexivity.
      * revert hs. destruct (dec_eq Ia Ja) as [e|ne]; intros hs.
        -- subst. constructor. intros p. split; intros ev.
           ++ apply IH; [|exact nf]. intros f hf. apply hs. apply in_flat_map. exists p. split; [apply enum_of_complete|]. rewrite ev. exact hf.
           ++ apply IH; [|exact nf]. intros f hf. apply hs. apply in_flat_map. exists p. split; [apply enum_of_complete|]. rewrite ev. exact hf.
        -- exfalso. apply nf. apply hs. left. reflexivity.
Qed.
End Closure.
End Alg.

(* ---- part C2 ---- *)
Require Import List Lia Bool. Import ListNotations.

Lemma forallb_false_ex {A} (f: A -> bool) (l: list A): forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  induction l as [|a l IH]; simpl; [discriminate|]. intros h. destruct (f a) eqn:e; simpl in h.
  - destruct (IH h) as [x [h1 h2]]. exists x. split; [right; exact h1|exact h2].
  - exists a. split; [left; reflexivity|exact e].
Qed.

Section Pigeon.
Context {X: Type} (mem: X -> list X -> bool) (mem_iff: forall x l, mem x l = true <-> In x l).
Variable nw: list X -> list X.

Fixpoint satg (n: nat) (l: list X): list X
:= match n with
   | 0 => l
   | S n => let l' := nw l in if forallb (fun f => mem f l) l' then l else satg n (l ++ l')
   end.

Definition cnt (U l: list X): nat := length (filter (fun u => mem u l) U).

Lemma filter_len_strict (p q: X -> bool) (l: list X): (forall x, p x = true -> q x = true) -> (exists x, In x l /\ p x = false /\ q x = true) -> length (filter p l) < length (filter q l).
Proof.
  intros H [x [hx [hp hq]]]. induction l as [|a l IH]; [destruct hx|].
  simpl. destruct hx as [e|hx].
  - subst. rewrite hp, hq. simpl.
    assert (length (filter p l) <= length (filter q l)).
    { clear - H. induction l as [|b l IH]; simpl; [lia|]. destruct (p b) eqn:e1; [rewrite (H _ e1); simpl; lia|]. destruct (q b); simpl; lia. }
    lia.
  - specialize (IH hx). destruct (p a) eqn:e1.
    + rewrite (H _ e1). simpl. lia.
    + destruct (q a); simpl; lia.
Qed.

Variable U: list X.
Hypothesis HU: forall l, (forall x, In x l -> In x U) -> forall x, In x (nw l) -> In x U.

Lemma cnt_le l: cnt U l <= length U.
Proof. unfold cnt. apply filter_length_le. Qed.

Lemma satg_fix n l: (forall x, In x l -> In x U) -> length U < n + cnt U l -> (forall x, In x (nw (satg n l)) -> In x (satg n l)) /\ (forall x, In x (satg n l) -> In x U).
Proof.
  induction n as [|n IH] in l |- *; intros hl hn; simpl.
  - pose proof (cnt_le l). lia.
  - destruct (forallb (fun f => mem f l) (nw l)) eqn:e.
    + split; [|exact hl]. intros x hx. apply forallb_forall with (x := x) in e; [|exact hx]. apply mem_iff. exact e.
    + apply IH.
      * intros x hx. apply in_app_or in hx as [hx|hx]; [apply hl; exact hx|]. eapply HU; eauto.
      * assert (cnt U l < cnt U (l ++ nw l)); [|lia].
        apply forallb_false_ex in e as [x [hx hf]]. unfold cnt. apply filter_len_strict.
        -- intros u hu. apply mem_iff in hu. apply mem_iff. apply in_or_app. left. exact hu.
        -- exists x. split; [|split].
           ++ eapply HU; eauto.
           ++ destruct (mem x l) eqn:e2; [simpl in hf; discriminate|reflexivity].
           ++ apply mem_iff. apply in_or_app. right. exact hx.
Qed.
End Pigeon.

Section Inv.
Context {X: Type} (mem: X -> list X -> bool) (nw: list X -> list X).
Lemma satg_inv (P: X -> Prop) (HP: forall l, (forall x, In x l -> P x) -> forall x, In x (nw l) -> P x) n l: (forall x, In x l -> P x) -> forall x, In x (satg mem nw n l) -> P x.
Proof.
  induction n as [|n IH] in l |- *; simpl; intros hl.
  - exact hl.
  - destruct (forallb (fun f => mem f l) (nw l)).
    + exact hl.
    + apply IH. intros x hx. apply in_app_or in hx as [hx|hx]; [apply hl; exact hx|]. apply (HP l hl). exact hx.
Qed.
Lemma satg_invS (P: X -> SProp) (HP: forall l, (forall x, In x l -> P x) -> forall x, In x (nw l) -> P x) n l: (forall x, In x l -> P x) -> forall x, In x (satg mem nw n l) -> P x.
Proof.
  induction n as [|n IH] in l |- *; simpl; intros hl.
  - exact hl.
  - destruct (forallb (fun f => mem f l) (nw l)).
    + exact hl.
    + apply IH. intros x hx. apply in_app_or in hx as [hx|hx]; [apply hl; exact hx|]. apply (HP l hl). exact hx.
Qed.
End Inv.

(* ---- part C3 ---- *)
Require Import List Lia Bool. Import ListNotations.

Definition children (t: Ty): list Ty := match t with tinst _ cs => map snd cs | _ => nil end.

Fixpoint subs (t: Ty): list Ty
:= match t with
   | tinst _ cs => t :: (fix go (l: list (BPath * Ty)): list Ty := match l with nil => nil | (_, x) :: r => subs x ++ go r end) cs
   | _ => [t]
   end.

Lemma subs_go_flat cs: (fix go (l: list (BPath * Ty)): list Ty := match l with nil => nil | (_, x) :: r => subs x ++ go r end) cs = flat_map subs (map snd cs).
Proof. induction cs as [|[c x] r IH]; simpl; [reflexivity|]. f_equal. exact IH. Qed.

Lemma subs_inst I cs: subs (tinst I cs) = tinst I cs :: flat_map subs (map snd cs).
Proof. simpl. f_equal. apply subs_go_flat. Qed.

Lemma subs_self t: In t (subs t).
Proof. destruct t; simpl; left; reflexivity. Qed.

Lemma subs_child t u: In u (children t) -> In u (subs t).
Proof.
  destruct t as [|a|I cs]; intros h; [destruct h|destruct h|].
  rewrite subs_inst. right. apply in_flat_map. exists u. split; [exact h|apply subs_self].
Qed.

Lemma subs_closed n: forall t, ty_size t <= n -> forall u, In u (subs t) -> forall v, In v (children u) -> In v (subs t).
Proof.
  induction n as [|n IH]; intros t ht u hu v hv.
  - destruct t; simpl in ht; lia.
  - destruct t as [|a|I cs].
    + simpl in hu. destruct hu as [e|[]]. subst. simpl in hv. destruct hv.
    + simpl in hu. destruct hu as [e|[]]. subst. simpl in hv. destruct hv.
    + rewrite subs_inst in hu. destruct hu as [e|hu].
      * subst. apply subs_child. exact hv.
      * rewrite subs_inst. right. apply in_flat_map in hu as [x [hx hu]].
        apply in_flat_map. exists x. split; [exact hx|].
        apply in_map_iff in hx as [[c x'] [e hx]]. simpl in e. subst x'.
        apply in_cs_size in hx. rewrite ty_size_inst in ht.
        eapply IH; [lia|exact hu|exact hv].
Qed.

Lemma look_child I cs c: look c cs = tany \/ In (look c cs) (children (tinst I cs)).
Proof.
  induction cs as [|[c' t] r IH]; simpl; [left; reflexivity|].
  destruct (BPath_eq_dec c c'); [right; left; reflexivity|].
  destruct IH as [h|h]; [left; exact h|right; right; exact h].
Qed.

Record Cond := mkCond { crho: Ty; ccons: scheme.(Interface) -> option (list (Ty * Ty)) }.

Section Sat.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Variables (seed: list (Ty * Ty)) (conds: list Cond).

Definition lbs (fs: list Fact) (r: Ty): list Ty
:= match r with
   | tvar nu => flat_map (fun f => match f with FL a T => if aeqb a nu then [T] else nil | _ => nil end) fs
   | _ => [r]
   end.

Definition head_is (I: scheme.(Interface)) (T: Ty): bool
:= match T with tinst J _ => if dec_eq J I then true else false | _ => false end.
Definition is_any (T: Ty): bool := match T with tany => true | _ => false end.

Definition cond_facts (fs: list Fact) (c: Cond): list Fact
:= flat_map (fun I => if existsb (head_is I) (lbs fs (crho c))
                      then match ccons c I with None => [FFail] | Some l => flat_map (fun p => decf (fst p) (snd p)) l end
                      else nil) enum_of
   ++ (if existsb is_any (lbs fs (crho c)) then [FFail] else nil).

Definition rule_facts (fs: list Fact): list Fact
:= flat_map (fun f => match f with
     | FE a b => flat_map (fun g => match g with
                    | FE b' c => if aeqb b b' then [FE a c] else nil
                    | FL a' T => if aeqb a a' then [FL b T] else nil
                    | FU b' T => if aeqb b b' then [FU a T] else nil
                    | FFail => nil
                    end) fs
     | FL a T => flat_map (fun g => match g with FU a' T' => if aeqb a a' then decf T T' else nil | _ => nil end) fs
     | _ => nil
     end) fs.

Definition seed_facts: list Fact := flat_map (fun p => decf (fst p) (snd p)) seed.

Definition new_facts (fs: list Fact): list Fact := rule_facts fs ++ seed_facts ++ flat_map (cond_facts fs) conds.

Definition cond_trees (c: Cond): list Ty
:= crho c :: flat_map (fun I => match ccons c I with Some l => flat_map (fun p => [fst p; snd p]) l | None => nil end) enum_of.
Definition Tseed: list Ty := flat_map (fun p => [fst p; snd p]) seed ++ flat_map cond_trees conds.
Definition Tall: list Ty := tany :: flat_map subs Tseed.
Definition Aall: list Atom := flat_map (fun t => match t with tvar a => [a] | _ => nil end) Tall.

Definition wf_fact (f: Fact): Prop
:= match f with
   | FE a b => In a Aall /\ In b Aall
   | FL a T => In a Aall /\ In T Tall
   | FU a T => In a Aall /\ In T Tall
   | FFail => True
   end.

Definition Uni: list Fact
:= FFail :: map (fun p => FE (fst p) (snd p)) (list_prod Aall Aall)
   ++ map (fun p => FL (fst p) (snd p)) (list_prod Aall Tall)
   ++ map (fun p => FU (fst p) (snd p)) (list_prod Aall Tall).

Lemma wf_Uni f: wf_fact f -> In f Uni.
Proof.
  destruct f; simpl; intros h; unfold Uni; simpl.
  - destruct h as [h1 h2]. right. apply in_or_app. left. apply in_map_iff. exists (a, b). split; [reflexivity|apply in_prod_iff; split; assumption].
  - destruct h as [h1 h2]. right. apply in_or_app. right. apply in_or_app. left. apply in_map_iff. exists (a, t). split; [reflexivity|apply in_prod_iff; split; assumption].
  - destruct h as [h1 h2]. right. apply in_or_app. right. apply in_or_app. right. apply in_map_iff. exists (a, t). split; [reflexivity|apply in_prod_iff; split; assumption].
  - left. reflexivity.
Qed.

Lemma Uni_wf f: In f Uni -> wf_fact f.
Proof.
  unfold Uni. intros h. destruct h as [h|h]; [subst; exact I|].
  repeat (apply in_app_or in h as [h|h]);
  apply in_map_iff in h as [[x y] [e h]]; subst; apply in_prod_iff in h; exact h.
Qed.

Lemma Tall_any: In tany Tall. Proof. left. reflexivity. Qed.
Lemma Tall_var a: In (tvar a) Tall -> In a Aall.
Proof. intros h. unfold Aall. apply in_flat_map. exists (tvar a). split; [exact h|]. left. reflexivity. Qed.

Lemma Tall_child t: In t Tall -> forall u, In u (children t) -> In u Tall.
Proof.
  intros h u hu. destruct h as [e|h]; [subst; simpl in hu; destruct hu|].
  right. apply in_flat_map in h as [s [hs h]]. apply in_flat_map. exists s. split; [exact hs|].
  eapply (subs_closed (ty_size s)); [lia|exact h|exact hu].
Qed.
Lemma Tall_look t I cs c: t = tinst I cs -> In t Tall -> In (look c cs) Tall.
Proof.
  intros e h. subst. destruct (look_child I cs c) as [h2|h2]; [rewrite h2; apply Tall_any|].
  eapply Tall_child; eassumption.
Qed.

Lemma dec_wf n: forall t t', In t Tall -> In t' Tall -> forall f, In f (dec n t t') -> wf_fact f.
Proof.
  induction n as [|n IH]; intros t t' ht ht' f hf; simpl in hf.
  - destruct hf as [e|[]]. subst. exact I.
  - destruct t' as [|b|Ja ds]; destruct t as [|a|Ia cs]; simpl in hf.
    + destruct hf.
    + destruct hf.
    + destruct hf.
    + destruct hf as [e|[]]. subst. simpl. split; [apply Tall_var; exact ht'|exact Tall_any].
    + destruct hf as [e|[]]. subst. simpl. split; [apply Tall_var; exact ht|apply Tall_var; exact ht'].
    + destruct hf as [e|[]]. subst. simpl. split; [apply Tall_var; exact ht'|exact ht].
    + destruct hf as [e|[]]. subst. exact I.
    + destruct hf as [e|[]]. subst. simpl. split; [apply Tall_var; exact ht|exact ht'].
    + revert hf. destruct (dec_eq Ia Ja) as [e|ne]; intros hf.
      * apply in_flat_map in hf as [p [_ hf]]. destruct (var Ia p); eapply IH; try exact hf; eapply Tall_look; eauto.
      * destruct hf as [e|[]]. subst. exact I.
Qed.
Lemma Tseed_Tall t: In t Tseed -> In t Tall.
Proof. intros h. right. apply in_flat_map. exists t. split; [exact h|apply subs_self]. Qed.

Lemma seed_pair_Tall p: In p seed -> In (fst p) Tall /\ In (snd p) Tall.
Proof.
  intros h. split; apply Tseed_Tall; unfold Tseed; apply in_or_app; left; apply in_flat_map; exists p; split; [exact h| |exact h|]; simpl; [left; reflexivity|right; left; reflexivity].
Qed.

Lemma cond_rho_Tall c: In c conds -> In (crho c) Tall.
Proof.
  intros h. apply Tseed_Tall. unfold Tseed. apply in_or_app. right. apply in_flat_map. exists c. split; [exact h|]. left. reflexivity.
Qed.

Lemma cond_pair_Tall c I l p: In c conds -> ccons c I = Some l -> In p l -> In (fst p) Tall /\ In (snd p) Tall.
Proof.
  intros hc hI hp. assert (forall t, In t [fst p; snd p] -> In t Tall) as H.
  { intros t ht. apply Tseed_Tall. unfold Tseed. apply in_or_app. right. apply in_flat_map. exists c. split; [exact hc|].
    right. apply in_flat_map. exists I. split; [apply enum_of_complete|]. rewrite hI. apply in_flat_map. exists p. split; [exact hp|exact ht]. }
  split; apply H; [left; reflexivity|right; left; reflexivity].
Qed.

Lemma decf_wf t t': In t Tall -> In t' Tall -> forall f, In f (decf t t') -> wf_fact f.
Proof. intros h1 h2 f hf. unfold decf in hf. exact (dec_wf _ _ _ h1 h2 f hf). Qed.

Lemma lbs_Tall fs r: In r Tall -> (forall f, In f fs -> wf_fact f) -> forall T, In T (lbs fs r) -> In T Tall.
Proof.
  intros hr hfs T hT. destruct r as [|nu|I0 cs]; simpl in hT.
  - destruct hT as [e|[]]. subst. exact hr.
  - apply in_flat_map in hT as [f [hf hT]]. destruct f; simpl in hT; try (destruct hT as []).
    destruct (aeqb a nu); [|simpl in hT; destruct hT]. simpl in hT. destruct hT as [e|[]]. subst. apply hfs in hf. exact (proj2 hf).
  - destruct hT as [e|[]]. subst. exact hr.
Qed.

Lemma new_wf fs: (forall f, In f fs -> wf_fact f) -> forall f, In f (new_facts fs) -> wf_fact f.
Proof.
  intros H f hf. unfold new_facts in hf. apply in_app_or in hf as [hf|hf]; [|apply in_app_or in hf as [hf|hf]].
  - unfold rule_facts in hf. apply in_flat_map in hf as [f1 [h1 hf]]. pose proof (H _ h1) as w1.
    destruct f1; try (destruct hf).
    + apply in_flat_map in hf as [g [hg hf]]. pose proof (H _ hg) as w2. destruct g; try (destruct hf).
      * destruct (aeqb b a0); [|simpl in hf; destruct hf]. simpl in hf. destruct hf as [e|[]]. subst. simpl in *. split; [exact (proj1 w1)|exact (proj2 w2)].
      * destruct (aeqb a a0); [|simpl in hf; destruct hf]. simpl in hf. destruct hf as [e|[]]. subst. simpl in *. split; [exact (proj2 w1)|exact (proj2 w2)].
      * destruct (aeqb b a0); [|simpl in hf; destruct hf]. simpl in hf. destruct hf as [e|[]]. subst. simpl in *. split; [exact (proj1 w1)|exact (proj2 w2)].
    + apply in_flat_map in hf as [g [hg hf]]. pose proof (H _ hg) as w2. destruct g; try (destruct hf).
      destruct (aeqb a a0); [|simpl in hf; destruct hf]. exact (decf_wf _ _ (proj2 w1) (proj2 w2) _ hf).
  - unfold seed_facts in hf. apply in_flat_map in hf as [p [hp hf]]. destruct (seed_pair_Tall p hp) as [h1 h2]. exact (decf_wf _ _ h1 h2 f hf).
  - apply in_flat_map in hf as [c [hc hf]]. unfold cond_facts in hf. apply in_app_or in hf as [hf|hf].
    + apply in_flat_map in hf as [I [_ hf]]. destruct (existsb (head_is I) (lbs fs (crho c))); [|simpl in hf; destruct hf].
      destruct (ccons c I) as [l|] eqn:hl; [|destruct hf as [e|[]]; subst; exact Logic.I].
      apply in_flat_map in hf as [p [hp hf]]. destruct (cond_pair_Tall c I l p hc hl hp) as [h1 h2]. exact (decf_wf _ _ h1 h2 f hf).
    + destruct (existsb is_any (lbs fs (crho c))); [|simpl in hf; destruct hf]. simpl in hf. destruct hf as [e|[]]. subst. exact I.
Qed.
End Sat.

(* ---- part C4 ---- *)
Require Import List Lia Bool. Import ListNotations.

Section Res.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Variables (seed: list (Ty * Ty)) (conds: list Cond).

Definition okf (f: Fact): Prop
:= match f with
   | FL _ T => IsDef T
   | FU _ T => exists I cs, T = tinst I cs
   | _ => True
   end.

Lemma dec_ok n: forall t t' f, In f (dec n t t') -> okf f.
Proof.
  induction n as [|n IH]; intros t t' f hf; simpl in hf.
  - destruct hf as [e|[]]. subst. exact Logic.I.
  - destruct t' as [|b|Ja ds]; destruct t as [|a|Ia cs]; simpl in hf.
    + destruct hf.
    + destruct hf.
    + destruct hf.
    + destruct hf as [e|[]]. subst. simpl. left. reflexivity.
    + destruct hf as [e|[]]. subst. exact Logic.I.
    + destruct hf as [e|[]]. subst. simpl. right. eauto.
    + destruct hf as [e|[]]. subst. exact Logic.I.
    + destruct hf as [e|[]]. subst. simpl. eauto.
    + revert hf. destruct (dec_eq Ia Ja) as [e|ne]; intros hf.
      * apply in_flat_map in hf as [p [_ hf]]. destruct (var Ia p); eapply IH; exact hf.
      * destruct hf as [e|[]]. subst. exact Logic.I.
Qed.

Lemma decf_ok t t' f: In f (decf t t') -> okf f.
Proof. unfold decf. apply dec_ok. Qed.

Lemma new_ok fs: (forall f, In f fs -> okf f) -> forall f, In f (new_facts seed conds fs) -> okf f.
Proof.
  intros H f hf. unfold new_facts in hf. apply in_app_or in hf as [hf|hf]; [|apply in_app_or in hf as [hf|hf]].
  - unfold rule_facts in hf. apply in_flat_map in hf as [f1 [h1 hf]].
    destruct f1; try (destruct hf).
    + apply in_flat_map in hf as [g [hg hf]]. pose proof (H _ hg) as w2. destruct g; try (destruct hf).
      * destruct (aeqb b a0); [|simpl in hf; destruct hf]. simpl in hf. destruct hf as [e|[]]. subst. exact Logic.I.
      * destruct (aeqb a a0); [|simpl in hf; destruct hf]. simpl in hf. destruct hf as [e|[]]. subst. exact w2.
      * destruct (aeqb b a0); [|simpl in hf; destruct hf]. simpl in hf. destruct hf as [e|[]]. subst. exact w2.
    + apply in_flat_map in hf as [g [hg hf]]. destruct g; try (destruct hf).
      destruct (aeqb a a0); [|simpl in hf; destruct hf]. eapply decf_ok; exact hf.
  - unfold seed_facts in hf. apply in_flat_map in hf as [p [hp hf]]. eapply decf_ok; exact hf.
  - apply in_flat_map in hf as [c [hc hf]]. unfold cond_facts in hf. apply in_app_or in hf as [hf|hf].
    + apply in_flat_map in hf as [I [_ hf]]. destruct (existsb (head_is I) (lbs fs (crho c))); [|simpl in hf; destruct hf].
      destruct (ccons c I) as [l|] eqn:hl; [|destruct hf as [e|[]]; subst; exact Logic.I].
      apply in_flat_map in hf as [p [hp hf]]. eapply decf_ok; exact hf.
    + destruct (existsb is_any (lbs fs (crho c))); [|simpl in hf; destruct hf]. destruct hf as [e|[]]. subst. exact Logic.I.
Qed.

Definition SatRes: list Fact := satg mem (new_facts seed conds) (S (length (Uni seed conds))) nil.

Lemma SatRes_props: (forall f, In f (new_facts seed conds SatRes) -> In f SatRes) /\ (forall f, In f SatRes -> wf_fact seed conds f).
Proof.
  assert (HU: forall l, (forall x, In x l -> In x (Uni seed conds)) -> forall x, In x (new_facts seed conds l) -> In x (Uni seed conds)).
  { intros l hl x hx. apply wf_Uni. eapply new_wf; [|exact hx]. intros y hy. apply Uni_wf. apply hl. exact hy. }
  pose proof (satg_fix mem mem_iff (new_facts seed conds) (Uni seed conds) HU (S (length (Uni seed conds))) nil) as H.
  assert (hnil: forall x: Fact, In x nil -> In x (Uni seed conds)) by (intros x []).
  assert (hlen: length (Uni seed conds) < S (length (Uni seed conds)) + cnt mem (Uni seed conds) nil) by lia.
  destruct (H hnil hlen) as [h1 h2]. split; [exact h1|]. intros f hf. apply Uni_wf. apply h2. exact hf.
Qed.

Lemma SatRes_ok: forall f, In f SatRes -> okf f.
Proof.
  intros f hf. refine (satg_inv mem (new_facts seed conds) okf _ (S (length (Uni seed conds))) nil _ f hf).
  - intros l H x hx. eapply new_ok; eassumption.
  - intros x [].

Qed.
End Res.

(* ---- part C5 ---- *)
Require Import List Lia Bool. Import ListNotations.

Lemma aeqb_refl a: aeqb a a = true. Proof. apply aeqb_iff. reflexivity. Qed.

Section Out.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Variables (seed: list (Ty * Ty)) (conds: list Cond).
Notation R := (SatRes seed conds).

Definition CondClosed (fs: list Fact) (c: Cond): Prop
:= forall T, In T (lbs fs (crho c)) -> T <> tany /\ forall I, head_is I T = true -> exists l, ccons c I = Some l /\ forall p, In p l -> Closed (fE fs) (fLB fs) (fUB fs) (fst p) (snd p).

Lemma R_fix f: In f (new_facts seed conds R) -> In f R.
Proof. exact (proj1 (SatRes_props seed conds) f). Qed.

Lemma R_decf t t': (forall f, In f (decf t t') -> In f R) -> ~ In FFail R -> Closed (fE R) (fLB R) (fUB R) t t'.
Proof. intros h nf. unfold decf in h. eapply dec_closed; eassumption. Qed.

Theorem alg_laws: ~ In FFail R ->
  Laws (fE R) (fLB R) (fUB R)
  /\ (forall p, In p seed -> Closed (fE R) (fLB R) (fUB R) (fst p) (snd p))
  /\ (forall c, In c conds -> CondClosed R c).
Proof.
  intros nf. split; [|split].
  - constructor.
    + intros a b c h1 h2. unfold fE in *. apply R_fix. unfold new_facts. apply in_or_app. left. unfold rule_facts.
      apply in_flat_map. exists (FE a b). split; [exact h1|]. apply in_flat_map. exists (FE b c). split; [exact h2|].
      rewrite aeqb_refl. left. reflexivity.
    + intros nu mu T h1 h2. unfold fE, fLB in *. apply R_fix. unfold new_facts. apply in_or_app. left. unfold rule_facts.
      apply in_flat_map. exists (FE nu mu). split; [exact h1|]. apply in_flat_map. exists (FL nu T). split; [exact h2|].
      rewrite aeqb_refl. left. reflexivity.
    + intros nu mu T h1 h2. unfold fE, fUB in *. apply R_fix. unfold new_facts. apply in_or_app. left. unfold rule_facts.
      apply in_flat_map. exists (FE nu mu). split; [exact h1|]. apply in_flat_map. exists (FU mu T). split; [exact h2|].
      rewrite aeqb_refl. left. reflexivity.
    + intros nu T h. exact (SatRes_ok seed conds _ h).
    + intros nu T h. exact (SatRes_ok seed conds _ h).
    + intros nu T T' h1 h2. apply R_decf; [|exact nf]. intros f hf. apply R_fix. unfold new_facts. apply in_or_app. left. unfold rule_facts.
      apply in_flat_map. exists (FL nu T). split; [exact h1|]. apply in_flat_map. exists (FU nu T'). split; [exact h2|].
      rewrite aeqb_refl. exact hf.
  - intros p hp. apply R_decf; [|exact nf]. intros f hf. apply R_fix. unfold new_facts. apply in_or_app. right. apply in_or_app. left.
    unfold seed_facts. apply in_flat_map. exists p. split; [exact hp|exact hf].
  - intros c hc T hT. split.
    + intros e. subst. apply nf. apply R_fix. unfold new_facts. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists c. split; [exact hc|]. unfold cond_facts. apply in_or_app. right.
      assert (existsb is_any (lbs R (crho c)) = true) as ->; [|left; reflexivity].
      apply existsb_exists. exists tany. split; [exact hT|reflexivity].
    + intros I hI.
      destruct (ccons c I) as [l|] eqn:hl.
      * exists l. split; [reflexivity|]. intros p hp. apply R_decf; [|exact nf]. intros f hf. apply R_fix.
        unfold new_facts. apply in_or_app. right. apply in_or_app. right. apply in_flat_map. exists c. split; [exact hc|].
        unfold cond_facts. apply in_or_app. left. apply in_flat_map. exists I. split; [apply enum_of_complete|].
        assert (existsb (head_is I) (lbs R (crho c)) = true) as ->; [|rewrite hl; apply in_flat_map; exists p; split; [exact hp|exact hf]].
        apply existsb_exists. exists T. split; [exact hT|exact hI].
      * exfalso. apply nf. apply R_fix. unfold new_facts. apply in_or_app. right. apply in_or_app. right.
        apply in_flat_map. exists c. split; [exact hc|]. unfold cond_facts. apply in_or_app. left. apply in_flat_map. exists I.
        split; [apply enum_of_complete|].
        assert (existsb (head_is I) (lbs R (crho c)) = true) as ->; [|rewrite hl; left; reflexivity].
        apply existsb_exists. exists T. split; [exact hT|exact hI].
Qed.
End Out.

(* ---- part D0 ---- *)
Require Import List Lia. Import ListNotations.

Fixpoint bc_dec {K: Type} {V: K -> Type} {P: BPath -> K -> SProp} (t: BTree K V P): forall path: BPath, DeciderS (BContainsPath t path)
:= match t as t0 return forall path: BPath, DeciderS (BContainsPath t0 path) with
   | bempty => fun path => sbrightS (fun p => p)
   | bnode head f s => fun path =>
       match path as p0 return DeciderS (BContainsPath (bnode head f s) p0) with
       | bend => match head as h return DeciderS (optione FalseS (fun _ => TrueS) h) with
                 | None => sbrightS (fun p => p)
                 | Some _ => sbleftS trueS
                 end
       | bfirst x => bc_dec f x
       | bsecond x => bc_dec s x
       end
   end.

Definition scs_dec {A: Type} `{SubCountable A} {V: A -> Type} (s: SCMap A V) (a: A): DeciderS (SCMapContains s a)
:= bc_dec s (scpath a).

Record PItem {K: Type} {V: K -> Type} {P: BPath -> K -> SProp} (t: BTree K V P): Type
:= mkPItem { ipath: BPath; icp: BContainsPath t ipath }.
Arguments mkPItem {K V P t}.
Arguments ipath {K V P t}.
Arguments icp {K V P t}.

Fixpoint bt_items {K: Type} {V: K -> Type} {P: BPath -> K -> SProp} (t: BTree K V P): list (PItem t)
:= match t as t0 return list (PItem t0) with
   | bempty => nil
   | bnode head f s =>
       (match head as h return list (PItem (bnode h f s)) with
        | None => nil
        | Some e => cons (mkPItem (t := bnode (Some e) f s) bend trueS) nil
        end)
       ++ map (fun it: PItem f => mkPItem (t := bnode head f s) (bfirst (ipath it)) (icp it)) (bt_items f)
       ++ map (fun it: PItem s => mkPItem (t := bnode head f s) (bsecond (ipath it)) (icp it)) (bt_items s)
   end.

Lemma bt_items_complete {K: Type} {V: K -> Type} {P: BPath -> K -> SProp} (t: BTree K V P): forall (path: BPath) (c: BContainsPath t path), In (mkPItem path c) (bt_items t).
Proof.
  induction t as [P0|P0 head f IHf s IHs]; intros path c; simpl in *.
  - exact (falseSe c).
  - destruct path as [|x|x].
    + apply in_or_app. left. destruct head as [e|]; [|exact (falseSe c)]. left. reflexivity.
    + apply in_or_app. right. apply in_or_app. left. apply in_map_iff. exists (mkPItem x c). split; [reflexivity|apply IHf].
    + apply in_or_app. right. apply in_or_app. right. apply in_map_iff. exists (mkPItem x c). split; [reflexivity|apply IHs].
Qed.

Fixpoint bt_entry {K: Type} {V: K -> Type} {P: BPath -> K -> SProp} (t: BTree K V P): forall path: BPath, BContainsPath t path -> BEntry K V (P path)
:= match t as t0 return forall path: BPath, BContainsPath t0 path -> BEntry K V (P path) with
   | bempty => fun path c => falseSe c
   | bnode head f s => fun path =>
       match path as p0 return BContainsPath (bnode head f s) p0 -> BEntry K V (P p0) with
       | bend => match head as h return optione FalseS (fun _ => TrueS) h -> BEntry K V (P bend) with
                 | None => fun c => falseSe c
                 | Some e => fun _ => e
                 end
       | bfirst x => bt_entry f x
       | bsecond x => bt_entry s x
       end
   end.

Record Item {A: Type} `{SubCountable A} (s: SCSet A): Type
:= mkItem { imeth: A; icont: SCSetContains s imeth }.
Arguments mkItem {A _ s}.
Arguments imeth {A _ s}.
Arguments icont {A _ s}.

Definition scs_item {A: Type} `{SubCountable A} (s: SCSet A) (it: PItem s): Item s.
Proof.
  refine (mkItem (bekey (bt_entry s (ipath it) (icp it))) _).
  unfold SCSetContains, SCMapContains.
  exact (match bekeyP (bt_entry s (ipath it) (icp it)) in eqS _ y return BContainsPath s y -> BContainsPath s (scpath (bekey (bt_entry s (ipath it) (icp it)))) with eqS_refl _ => fun c => c end (icp it)).
Defined.

Definition scs_items {A: Type} `{SubCountable A} (s: SCSet A): list (Item s) := map (scs_item s) (bt_items s).

Lemma scs_items_complete {A: Type} `{SubCountable A} (s: SCSet A) (a: A) (c: SCSetContains s a): exists it, In it (scs_items s) /\ imeth it = a.
Proof.
  unfold SCSetContains, SCMapContains in c.
  exists (scs_item s (mkPItem (scpath a) c)). split.
  - apply in_map_iff. exists (mkPItem (scpath a) c). split; [reflexivity|apply bt_items_complete].
  - simpl. apply scpath_inj. apply eqS_eq. 
    exact (bekeyP (bt_entry s (scpath a) c)).
Qed.

(* ---- part D1 ---- *)
Require Import List Lia Bool. Import ListNotations.

Inductive Constr: Type := CSub (t t': Ty) | CInv (c: Cond) | CFail.

Section Gen.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.

Definition tsubstTy {V: Type} (b: V -> Ty) (u: UserType V): Ty := utfold tany mkTy b u.

Definition declSet (I: scheme.(Interface)): SCSet scheme.(Method) := (hierarchy.(hinterface) I).(uisbody).(ubsmethods).

Definition bI (pi: Pos) (I: scheme.(Interface)): scheme.(IParameter) I -> Ty
:= fun p => tvar (ARecv pi (scpath I) (scpath p)).

Definition invCons (pi: Pos) (rho: Ty) (m: scheme.(Method)) (aty: scheme.(MInput) m -> Ty) (res: Atom) (I: scheme.(Interface)): option (list (Ty * Ty))
:= match scs_dec (declSet I) m with
   | sbleftS d =>
       let sg := (hierarchy.(hinterface) I).(uisbody).(ubsmethod) m d in
       Some ((rho, mkTy I (bI pi I))
             :: map (fun k => (aty k, tsubstTy (bI pi I) (sg.(umsinput) k))) enum_of
             ++ [(tsubstTy (bI pi I) sg.(umsresult), tvar res)])
   | sbrightS _ => None
   end.

Definition gty {Input: Sort} (pi: Pos) (ctx: SortElimination Ty Input) (e: Expression Input): Ty
:= match e with
   | einput i => apply_elimination ctx i
   | einvoke _ _ _ => tvar (ARes pi)
   | eobject Ia _ _ => mkTy Ia (fun p => tvar (AObj pi (scpath p)))
   end.

Fixpoint gcs {Input: Sort} (pi: Pos) (ctx: SortElimination Ty Input) (e: Expression Input) {struct e}: list Constr
:= match e with
   | einput _ => nil
   | einvoke r m args =>
       CInv (mkCond (gty (pi ++ [PRecv]) ctx r) (invCons pi (gty (pi ++ [PRecv]) ctx r) m (fun k => gty (pi ++ [PArg (scpath k)]) ctx (args k)) (ARes pi)))
       :: gcs (pi ++ [PRecv]) ctx r
       ++ flat_map (fun k => gcs (pi ++ [PArg (scpath k)]) ctx (args k)) enum_of
   | eobject Ia methods bodies =>
       let a := fun p: scheme.(IParameter) Ia => tvar (AObj pi (scpath p)) in
       flat_map (fun d => match scs_dec methods (imeth d) with sbleftS _ => nil | sbrightS _ => [CFail] end) (scs_items (declSet Ia))
       ++ flat_map (fun it =>
            match scs_dec (declSet Ia) (imeth it) with
            | sbleftS d =>
                let sg := (hierarchy.(hinterface) Ia).(uisbody).(ubsmethod) (imeth it) d in
                let ctx' := pair_elimination (fun k => tsubstTy a (sg.(umsinput) k)) ctx in
                CSub (gty (pi ++ [PBody (scpath (imeth it))]) ctx' (bodies (imeth it) (icont it))) (tsubstTy a sg.(umsresult))
                :: gcs (pi ++ [PBody (scpath (imeth it))]) ctx' (bodies (imeth it) (icont it))
            | sbrightS _ =>
                let ctx' := pair_elimination (fun k => tvar (AExt pi (scpath (imeth it)) (scpath k))) ctx in
                gcs (pi ++ [PBody (scpath (imeth it))]) ctx' (bodies (imeth it) (icont it))
            end) (scs_items methods)
   end.
End Gen.

(* ---- part D2 ---- *)
Require Import List Lia Bool. Import ListNotations.

Definition falseSS {P: SProp} (f: FalseS): P := match f with end.

Section Comp.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.
Variable R: list Fact.
Hypothesis Lw: Laws (fE R) (fLB R) (fUB R).
Notation Sp := (PSpace (fE R) (fLB R) (fUB R) Lw).
Notation PLe := (Le (fE R) (fLB R) (fUB R)).
Notation Cl := (Closed (fE R) (fLB R) (fUB R)).

Lemma lbs_def r T: In T (lbs R r) -> IsDef T.
Proof.
  intros h. destruct r as [|nu|I0 cs]; simpl in h.
  - destruct h as [e|[]]. subst. left. reflexivity.
  - apply in_flat_map in h as [f [hf h]]. destruct f; simpl in h; try (destruct h).
    destruct (aeqb a nu); [|simpl in h; destruct h]. simpl in h. destruct h as [e|[]]. subst. exact (lLBdef _ _ _ Lw _ _ hf).
  - destruct h as [e|[]]. subst. right. eauto.
Qed.

Lemma lbs_var nu T: In (FL nu T) R -> In T (lbs R (tvar nu)).
Proof. intros h. simpl. apply in_flat_map. exists (FL nu T). split; [exact h|]. rewrite aeqb_refl. left. reflexivity. Qed.

Lemma le_var_inv T nu: PLe T (tvar nu) -> IsDef T -> exists T0, fLB R nu T0.
Proof.
  intros h dT. apply Le_Step in h. inversion h; subst; try (destruct dT as [e|[I0 [cs e]]]; discriminate).
  eauto.
Qed.

Lemma unr_nil nu: lbs R (tvar nu) = nil -> UnR (fE R) (fLB R) (fUB R) (tvar nu).
Proof.
  intros hnil T dT l. refine (l _ (fun hle => _)).
  assert (False) as HF.
  { destruct (le_var_inv T nu hle dT) as [T0 h0]. apply lbs_var in h0. rewrite hnil in h0. destruct h0. }
  exact (false_falseS HF).
Qed.

Lemma Cl_LeS x y: Cl x y -> LeS (fE R) (fLB R) (fUB R) x y.
Proof. intros h. apply LeS_intro. apply Closed_Le. exact h. Qed.

Lemma invoke_derive (Input: Sort) (ctx: SortElimination Ty Input) (pi: Pos) (er: Expression Input) (m: scheme.(Method)) (args: scheme.(MInput) m -> Expression Input)
  (Hr: CheckExpression Sp ctx er (gty (pi ++ [PRecv]) ctx er))
  (Ha: forall k, CheckExpression Sp ctx (args k) (gty (pi ++ [PArg (scpath k)]) ctx (args k)))
  (HC: CondClosed R (mkCond (gty (pi ++ [PRecv]) ctx er) (invCons pi (gty (pi ++ [PRecv]) ctx er) m (fun k => gty (pi ++ [PArg (scpath k)]) ctx (args k)) (ARes pi))))
  : CheckExpression Sp ctx (einvoke er m args) (tvar (ARes pi)).
Proof.
  set (tr := gty (pi ++ [PRecv]) ctx er) in *.
  set (aty := fun k => gty (pi ++ [PArg (scpath k)]) ctx (args k)) in *.
  destruct (lbs R tr) as [|T rest] eqn:hl.
  - destruct tr as [|nu|I0 cs]; simpl in hl; try discriminate.
    pose proof (unr_nil nu hl) as UR.
    exact (@ceinvoke Sp Input ctx er m args (tvar nu) (Build_SpaceMethodSignature Sp (scheme.(MInput) m) aty (tvar (ARes pi))) (@cmunreachable Sp m (tvar nu) (Build_SpaceMethodSignature Sp (scheme.(MInput) m) aty (tvar (ARes pi))) UR) Hr Ha).
  - assert (hT: In T (lbs R tr)) by (rewrite hl; left; reflexivity).
    destruct (HC T hT) as [nta HC2].
    destruct (lbs_def tr T hT) as [e|[I0 [cs e]]]; [exfalso; apply nta; exact e|].
    subst T.
    assert (hh: head_is I0 (tinst I0 cs) = true) by (simpl; destruct (dec_eq I0 I0); [reflexivity|congruence]).
    destruct (HC2 I0 hh) as [l [hl2 hcl]].
    simpl in hl2. unfold invCons in hl2.
    destruct (scs_dec (declSet I0) m) as [d|nd]; [|discriminate].
    injection hl2 as <-.
    set (b := bI pi I0).
    set (sg := (hierarchy.(hinterface) I0).(uisbody).(ubsmethod) m d).
    assert (hrecv: Cl tr (mkTy I0 b)) by (exact (hcl (tr, mkTy I0 b) (or_introl eq_refl))).
    assert (harg: forall k, Cl (aty k) (tsubstTy b (sg.(umsinput) k))).
    { intros k. apply (hcl (aty k, tsubstTy b (sg.(umsinput) k))). right. apply in_or_app. left. apply in_map_iff. exists k. split; [reflexivity|apply enum_of_complete]. }
    assert (hres: Cl (tsubstTy b sg.(umsresult)) (tvar (ARes pi))).
    { apply (hcl (tsubstTy b sg.(umsresult), tvar (ARes pi))). right. apply in_or_app. right. left. reflexivity. }
    refine (@cesub Sp Input ctx _ _ _ (@ceinvoke Sp Input ctx er m args (mkTy I0 b) (mssubst (space := Sp) b sg) (@cminterface Sp m I0 b d) (@cesub Sp Input ctx er tr (mkTy I0 b) Hr (Cl_LeS _ _ hrecv)) (fun k => @cesub Sp Input ctx (args k) (aty k) _ (Ha k) (Cl_LeS _ _ (harg k)))) (Cl_LeS _ _ hres)).
Qed.

Definition GOKc (c: Constr): Prop
:= match c with
   | CSub t t' => Cl t t'
   | CInv cond => CondClosed R cond
   | CFail => False
   end.
Definition GOK (cs: list Constr): Prop := forall c, In c cs -> GOKc c.

Lemma GOK_sub cs cs': (forall c, In c cs' -> In c cs) -> GOK cs -> GOK cs'.
Proof. intros h H c hc. apply H. apply h. exact hc. Qed.

Section Obj.
Variables (Input: Sort) (ctx: SortElimination Ty Input) (pi: Pos) (Ia: scheme.(Interface)) (methods: SCSet scheme.(Method))
  (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (scheme.(MInput) method :: Input)).

Definition objA: scheme.(IParameter) Ia -> Ty := fun p => tvar (AObj pi (scpath p)).

Definition declSg (m: scheme.(Method)) (d: SCSetContains (declSet Ia) m): UserMethodSignature (scheme.(IParameter) Ia) (scheme.(MInput) m)
:= (hierarchy.(hinterface) Ia).(uisbody).(ubsmethod) m d.

Definition extraCtx (m: scheme.(Method)): SortElimination Ty (scheme.(MInput) m :: Input)
:= pair_elimination (fun k => tvar (AExt pi (scpath m) (scpath k))) ctx.

Definition declCtx (m: scheme.(Method)) (d: SCSetContains (declSet Ia) m): SortElimination Ty (scheme.(MInput) m :: Input)
:= pair_elimination (fun k => tsubstTy objA ((declSg m d).(umsinput) k)) ctx.

Definition objSigs (m: scheme.(Method)) (c: SCSetContains methods m): SpaceMethodSignature Sp (scheme.(MInput) m)
:= match scs_dec (declSet Ia) m with
   | sbleftS d => Build_SpaceMethodSignature Sp _ (fun k => tsubstTy objA ((declSg m d).(umsinput) k)) (tsubstTy objA (declSg m d).(umsresult))
   | sbrightS _ => Build_SpaceMethodSignature Sp _ (fun k => tvar (AExt pi (scpath m) (scpath k))) (gty (pi ++ [PBody (scpath m)]) (extraCtx m) (bodies m c))
   end.

Lemma obj_no_missing: GOK (gcs pi ctx (eobject Ia methods bodies)) -> forall d, In d (scs_items (declSet Ia)) -> SCSetContains methods (imeth d).
Proof.
  intros HG d hd. destruct (scs_dec methods (imeth d)) as [p|np]; [exact p|].
  exfalso. assert (HF: GOKc CFail).
  { apply HG. unfold gcs. apply in_or_app. left. apply in_flat_map. exists d. split; [exact hd|].
    destruct (scs_dec methods (imeth d)) as [p|np']; [exact (falseSe (np p))|left; reflexivity]. }
  exact HF.
Qed.

Lemma obj_body_decl: GOK (gcs pi ctx (eobject Ia methods bodies)) -> forall it, In it (scs_items methods) -> forall d: SCSetContains (declSet Ia) (imeth it), scs_dec (declSet Ia) (imeth it) = sbleftS d -> GOK (CSub (gty (pi ++ [PBody (scpath (imeth it))]) (declCtx (imeth it) d) (bodies (imeth it) (icont it))) (tsubstTy objA (declSg (imeth it) d).(umsresult) ) :: gcs (pi ++ [PBody (scpath (imeth it))]) (declCtx (imeth it) d) (bodies (imeth it) (icont it))).
Proof.
  intros HG it hit d E c hc. apply HG. unfold gcs. apply in_or_app. right. apply in_flat_map. exists it. split; [exact hit|].
  rewrite E. exact hc.
Qed.

Lemma obj_body_extra: GOK (gcs pi ctx (eobject Ia methods bodies)) -> forall it, In it (scs_items methods) -> forall nd, scs_dec (declSet Ia) (imeth it) = sbrightS nd -> GOK (gcs (pi ++ [PBody (scpath (imeth it))]) (extraCtx (imeth it)) (bodies (imeth it) (icont it))).
Proof.
  intros HG it hit nd E c hc. apply HG. unfold gcs. apply in_or_app. right. apply in_flat_map. exists it. split; [exact hit|].
  rewrite E. exact hc.
Qed.
End Obj.

Section ObjD.
Variables (Input: Sort) (ctx: SortElimination Ty Input) (pi: Pos) (Ia: scheme.(Interface)) (methods: SCSet scheme.(Method))
  (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (scheme.(MInput) method :: Input)).
Hypothesis HG: GOK (gcs pi ctx (eobject Ia methods bodies)).

Lemma decl_in_False m (c': SCSetContains (declSet Ia) m) (np: SCSetContains methods m -> FalseS): False.
Proof.
  destruct (scs_items_complete (declSet Ia) m c') as [it [hit e]].
  pose proof (obj_no_missing Input ctx pi Ia methods bodies HG it hit) as h. subst m. exact (falseSe (np h)).
Qed.

Definition decl_in m (c': SCSetContains (declSet Ia) m): SCSetContains methods m
:= match scs_dec methods m with sbleftS p => p | sbrightS np => falseSS (false_falseS (decl_in_False m c' np)) end.

Lemma object_derive
  (IH: forall m (c: SCSetContains methods m) (ctx': SortElimination Ty (scheme.(MInput) m :: Input)) pi', GOK (gcs pi' ctx' (bodies m c)) -> CheckExpression Sp ctx' (bodies m c) (gty pi' ctx' (bodies m c)))
  : CheckExpression Sp ctx (eobject Ia methods bodies) (gty pi ctx (eobject Ia methods bodies)).
Proof.
  refine (@ceobject Sp Input ctx Ia methods bodies (objA pi Ia) (objSigs Input ctx pi Ia methods bodies) _ _).
  - refine (Build_SubSpaceBodySignature Sp {| sbsmethods := methods; sbsmethod := objSigs Input ctx pi Ia methods bodies |} (bssubst (space := Sp) (objA pi Ia) (hierarchy.(hinterface) Ia).(uisbody)) (fun m c' => decl_in m c') _).
    intros m c'. cbn [sbsmethod sbsmethods]. unfold objSigs.
    destruct (scs_dec (declSet Ia) m) as [d|nd]; [|exact (falseSS (nd c'))].
    constructor; [intros k; exact (LeS_refl _ _ _ _)|exact (LeS_refl _ _ _ _)].
  - intros m c.
    destruct (scs_items_complete methods m c) as [it [hit e]]. destruct e.
    unfold objSigs.
    destruct (scs_dec (declSet Ia) (imeth it)) as [d|nd] eqn:E.
    + pose proof (obj_body_decl Input ctx pi Ia methods bodies HG it hit d E) as hb.
      refine (@cesub Sp _ _ _ _ _ (IH _ c (declCtx Input ctx pi Ia (imeth it) d) (pi ++ [PBody (scpath (imeth it))]) _) (Cl_LeS _ _ (hb (CSub _ _) (or_introl eq_refl)))).
      eapply GOK_sub; [|exact hb]. intros c0 h0. right. exact h0.
    + exact (IH _ c (extraCtx Input ctx pi (imeth it)) (pi ++ [PBody (scpath (imeth it))]) (obj_body_extra Input ctx pi Ia methods bodies HG it hit nd E)).
Qed.
End ObjD.

Theorem gen_complete (Input: Sort) (e: Expression Input): forall (pi: Pos) (ctx: SortElimination Ty Input), GOK (gcs pi ctx e) -> CheckExpression Sp ctx e (gty pi ctx e).
Proof.
  induction e as [Input i|Input er IHr m args IHa|Input Ia methods bodies IHb]; intros pi ctx HG.
  - exact (@ceinput Sp Input ctx i).
  - simpl. apply invoke_derive.
    + apply IHr. eapply GOK_sub; [|exact HG]. intros c hc. right. apply in_or_app. left. exact hc.
    + intros k. apply IHa. eapply GOK_sub; [|exact HG]. intros c hc. right. apply in_or_app. right. apply in_flat_map. exists k. split; [apply enum_of_complete|exact hc].
    + exact (HG (CInv _) (or_introl eq_refl)).
  - exact (object_derive Input ctx pi Ia methods bodies HG (fun m c ctx' pi' => IHb m c pi' ctx')).
Qed.
End Comp.

(* ---- part E1 ---- *)
Require Import List Lia Bool Eqdep_dec. Import ListNotations.

Inductive ExS {A: Type} (P: A -> SProp): SProp := exS_intro (a: A) (p: P a).
Record AndS (P Q: SProp): SProp := andS { andL: P; andR: Q }.

Definition eqv (S: TypeSpace) (a b: S.(SpaceType)): SProp := AndS (S.(SubSpaceType) a b) (S.(SubSpaceType) b a).

Section Sem.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Definition interp (S: TypeSpace) (iota: Atom -> S.(SpaceType)): Ty -> S.(SpaceType)
:= fix go (t: Ty): S.(SpaceType)
:= match t with
   | tany => S.(stany)
   | tvar a => iota a
   | tinst Ia cs => S.(stinterface) Ia (fun p => (fix lk (l: list (BPath * Ty)): S.(SpaceType) := match l with nil => S.(stany) | (c, x) :: r => if BPath_eq_dec (scpath p) c then go x else lk r end) cs)
   end.

Variable S: TypeSpace.
Variable iota: Atom -> S.(SpaceType).
Notation Sb := S.(SubSpaceType).
Notation IT := (interp S iota).

Lemma eqv_refl a: eqv S a a. Proof. split; apply S.(sstrefl). Qed.
Lemma eqv_sym a b: eqv S a b -> eqv S b a. Proof. intros [h1 h2]. split; assumption. Qed.
Lemma eqv_trans a b c: eqv S a b -> eqv S b c -> eqv S a c.
Proof. intros [h1 h2] [h3 h4]. split; eapply S.(ssttrans); eassumption. Qed.
Lemma Sub_eqv a a' b b': Sb a b -> eqv S a a' -> eqv S b b' -> Sb a' b'.
Proof. intros h [h1 h2] [h3 h4]. eapply S.(ssttrans); [exact h2|]. eapply S.(ssttrans); [exact h|exact h3]. Qed.

Lemma stinterface_eqv Ia (f g: scheme.(IParameter) Ia -> S.(SpaceType)): (forall p, eqv S (f p) (g p)) -> eqv S (S.(stinterface) Ia f) (S.(stinterface) Ia g).
Proof.
  intros H. split; apply S.(sstvariance); intros p; specialize (H p); destruct H as [h1 h2];
  destruct ((hierarchy.(hinterface) Ia).(uisvariance) p); simpl; assumption.
Qed.

Lemma interp_lk Ia (p: scheme.(IParameter) Ia) (l: list (BPath * Ty)):
  (fix lk (l: list (BPath * Ty)): S.(SpaceType) := match l with nil => S.(stany) | (c, x) :: r => if BPath_eq_dec (scpath p) c then IT x else lk r end) l
  = IT (look (scpath p) l).
Proof.
  induction l as [|[c x] r IH]; simpl; [reflexivity|].
  destruct (BPath_eq_dec (scpath p) c); [reflexivity|exact IH].
Qed.

Lemma interp_inst Ia cs: eqv S (IT (tinst Ia cs)) (S.(stinterface) Ia (fun p => IT (look (scpath p) cs))).
Proof.
  simpl. apply stinterface_eqv. intros p. rewrite interp_lk. apply eqv_refl.
Qed.

Lemma interp_mkTy Ia (args: scheme.(IParameter) Ia -> Ty): eqv S (IT (mkTy Ia args)) (S.(stinterface) Ia (fun p => IT (args p))).
Proof.
  unfold mkTy. eapply eqv_trans; [apply interp_inst|]. apply stinterface_eqv. intros p.
  rewrite look_map_in by apply enum_of_complete. apply eqv_refl.
Qed.

Lemma interp_tsubstTy {V: Type} (b: V -> Ty) (u: UserType V): eqv S (IT (tsubstTy b u)) (tsubst (space := S) (fun v => IT (b v)) u).
Proof.
  induction u as [v| |Ia args IH]; simpl.
  - apply eqv_refl.
  - apply eqv_refl.
  - eapply eqv_trans; [apply interp_mkTy|]. apply stinterface_eqv. intros p. exact (IH p).
Qed.

Context {ss: SSet scheme.(Interface)}.
Hypothesis Cs: ConsistentTypeSpace S.

Definition Holds (f: Fact): SProp
:= match f with
   | FE a b => Sb (iota a) (iota b)
   | FL a T => Sb (IT T) (iota a)
   | FU a T => Sb (iota a) (IT T)
   | FFail => FalseS
   end.

Lemma any_not_inst Ia cs: Sb S.(stany) (IT (tinst Ia cs)) -> FalseS.
Proof.
  intros h. pose proof (interp_inst Ia cs) as e.
  assert (Sb S.(stany) (S.(stinterface) Ia (fun p => IT (look (scpath p) cs)))) as h2 by exact (Sub_eqv _ _ _ _ h (eqv_refl _) e).
  exact (Cs.(ctsanyinterface) Ia _ h2).
Qed.

Lemma inst_inv Ia cs Ja ds: Sb (IT (tinst Ia cs)) (IT (tinst Ja ds)) ->
  existsSS e: eqS Ia Ja, forall p: scheme.(IParameter) Ia, Signed Sb (var Ia p) (IT (look (scpath p) cs)) (IT (look (scpath (convert e scheme.(IParameter) p)) ds)).
Proof.
  intros h. pose proof (interp_inst Ia cs) as e1. pose proof (interp_inst Ja ds) as e2.
  assert (Sb (S.(stinterface) Ia (fun p => IT (look (scpath p) cs))) (S.(stinterface) Ja (fun p => IT (look (scpath p) ds)))) as h2 by exact (Sub_eqv _ _ _ _ h e1 e2).
  exact (Cs.(ctsinterface) Ia _ Ja _ h2).
Qed.

Arguments var : simpl never.
Lemma dec_sound n: forall t t', ty_size t + ty_size t' < n -> Sb (IT t) (IT t') -> forall g, In g (dec n t t') -> Holds g.
Proof.
  induction n as [|n IH]; intros t t' hn hs g hg; [lia|].
  simpl in hg.
  destruct t' as [|b|Ja ds]; destruct t as [|a|Ia cs]; simpl in hg.
  - destruct hg.
  - destruct hg.
  - destruct hg.
  - destruct hg as [e|[]]. subst. exact hs.
  - destruct hg as [e|[]]. subst. exact hs.
  - destruct hg as [e|[]]. subst. exact hs.
  - destruct hg as [e|[]]. subst. exact (any_not_inst _ _ hs).
  - destruct hg as [e|[]]. subst. exact hs.
  - revert hg. destruct (dec_eq Ia Ja) as [e|ne]; intros hg.
    + destruct e. apply in_flat_map in hg as [p [_ hg]].
      pose proof (inst_inv _ _ _ _ hs) as H. pose proof (proj2_exSS H p) as Hp.
      rewrite convert_refl in Hp.
      pose proof (look_lt Ia (scpath p) cs) as h1. pose proof (look_lt Ia (scpath p) ds) as h2.
      destruct (var Ia p) eqn:ev; simpl in Hp; simpl in hg.
      all: eapply IH; [|exact Hp|exact hg]; rewrite !ty_size_inst in *; lia.
    + destruct hg as [e|[]]. subst. pose proof (inst_inv _ _ _ _ hs) as H. exact (false_falseS (ne (eqS_eq (proj1_exSS H)))).
Qed.

Definition falseS_false (f: FalseS): False := match f with end.

Definition CondModel (c: Cond): SProp
:= AndS (forall (Ia: scheme.(Interface)) (args: scheme.(IParameter) Ia -> S.(SpaceType)),
            Sb (S.(stinterface) Ia args) (IT (crho c)) ->
            match ccons c Ia with
            | None => FalseS
            | Some l => forall p, In p l -> Sb (IT (fst p)) (IT (snd p))
            end)
         (Sb S.(stany) (IT (crho c)) -> FalseS).

Lemma lbs_sub fs T r: (forall g, In g fs -> Holds g) -> In T (lbs fs r) -> Sb (IT T) (IT r).
Proof.
  intros H h. destruct r as [|nu|Ia cs]; simpl in h.
  - destruct h as [e|[]]. subst. apply S.(sstrefl).
  - apply in_flat_map in h as [g [hg h]]. destruct g; simpl in h; try (destruct h).
    destruct (aeqb a nu) eqn:e; simpl in h; [|destruct h]. destruct h as [e2|[]]. subst.
    apply aeqb_iff in e. subst. exact (H _ hg).
  - destruct h as [e|[]]. subst. apply S.(sstrefl).
Qed.

Lemma sat_step_valid (seed: list (Ty * Ty)) (conds: list Cond)
  (Hseed: forall p, In p seed -> Sb (IT (fst p)) (IT (snd p)))
  (Hconds: forall c, In c conds -> CondModel c)
  (l: list Fact): (forall g, In g l -> Holds g) -> forall g, In g (new_facts seed conds l) -> Holds g.
Proof.
  intros H g hg. unfold new_facts in hg. apply in_app_or in hg as [hg|hg]; [|apply in_app_or in hg as [hg|hg]].
  - unfold rule_facts in hg. apply in_flat_map in hg as [f1 [h1 hg]]. pose proof (H _ h1) as w1.
    destruct f1; try (destruct hg).
    + apply in_flat_map in hg as [g2 [hg2 hg]]. pose proof (H _ hg2) as w2. destruct g2; try (destruct hg).
      * destruct (aeqb b a0) eqn:e; simpl in hg; [|destruct hg]. destruct hg as [e2|[]]. subst. apply aeqb_iff in e. subst.
        exact (S.(ssttrans) _ _ _ w1 w2).
      * destruct (aeqb a a0) eqn:e; simpl in hg; [|destruct hg]. destruct hg as [e2|[]]. subst. apply aeqb_iff in e. subst.
        exact (S.(ssttrans) _ _ _ w2 w1).
      * destruct (aeqb b a0) eqn:e; simpl in hg; [|destruct hg]. destruct hg as [e2|[]]. subst. apply aeqb_iff in e. subst.
        exact (S.(ssttrans) _ _ _ w1 w2).
    + apply in_flat_map in hg as [g2 [hg2 hg]]. pose proof (H _ hg2) as w2. destruct g2; try (destruct hg).
      destruct (aeqb a a0) eqn:e; simpl in hg; [|destruct hg]. apply aeqb_iff in e. subst.
      eapply dec_sound; [|exact (S.(ssttrans) _ _ _ w1 w2)|exact hg]. unfold decf in hg. lia.
  - unfold seed_facts in hg. apply in_flat_map in hg as [p [hp hg]]. eapply dec_sound; [|exact (Hseed p hp)|exact hg]. unfold decf. lia.
  - apply in_flat_map in hg as [c [hc hg]]. unfold cond_facts in hg. apply in_app_or in hg as [hg|hg].
    + apply in_flat_map in hg as [Ia [_ hg]].
      destruct (existsb (head_is Ia) (lbs l (crho c))) eqn:ex; [|simpl in hg; destruct hg].
      apply existsb_exists in ex as [T [hT hh]]. destruct T as [|nu|Ja cs]; simpl in hh; try discriminate.
      destruct (dec_eq Ja Ia); [|discriminate]. subst.
      pose proof (lbs_sub l _ _ H hT) as w. pose proof (interp_inst Ia cs) as e1.
      assert (Sb (S.(stinterface) Ia (fun p => IT (look (scpath p) cs))) (IT (crho c))) as w2 by exact (Sub_eqv _ _ _ _ w e1 (eqv_refl _)).
      pose proof (andL _ _ (Hconds c hc) Ia _ w2) as hm.
      destruct (ccons c Ia) as [l'|]; [|destruct hg as [e|[]]; subst; exact hm].
      apply in_flat_map in hg as [p [hp hg]]. eapply dec_sound; [|exact (hm p hp)|exact hg]. unfold decf. lia.
    + destruct (existsb is_any (lbs l (crho c))) eqn:ex; [|simpl in hg; destruct hg].
      apply existsb_exists in ex as [T [hT hh]]. destruct T; simpl in hh; try discriminate.
      pose proof (lbs_sub l _ _ H hT) as w. destruct hg as [e|[]]. subst.
      exact (andR _ _ (Hconds c hc) w).
Qed.
End Sem.

(* ---- part E2 ---- *)
Require Import List Lia Bool Eqdep_dec. Import ListNotations.

Definition apos (a: Atom): Pos := match a with AObj p _ => p | ARes p => p | ARecv p _ _ => p | AExt p _ _ => p end.
Definition inside (pi: Pos) (a: Atom): Prop := exists s, apos a = pi ++ s.

Fixpoint is_prefix_b (pi p: Pos): bool
:= match pi, p with
   | nil, _ => true
   | t :: r, t' :: r' => (if Tok_eq_dec t t' then true else false) && is_prefix_b r r'
   | _, _ => false
   end.

Lemma is_prefix_b_iff pi p: is_prefix_b pi p = true <-> exists s, p = pi ++ s.
Proof.
  induction pi as [|t r IH] in p |- *; simpl.
  - split; [intros _; exists p; reflexivity|reflexivity].
  - destruct p as [|t' r'].
    + split; [discriminate|intros [s e]; discriminate].
    + destruct (Tok_eq_dec t t'); simpl.
      * subst. rewrite IH. split; [intros [s e]; exists s; rewrite e; reflexivity|intros [s e]; exists s; injection e as e; exact e].
      * split; [discriminate|intros [s e]; injection e as e1 e2; congruence].
Qed.

Definition inside_b (pi: Pos) (a: Atom): bool := is_prefix_b pi (apos a).
Lemma inside_b_iff pi a: inside_b pi a = true <-> inside pi a.
Proof. unfold inside_b, inside. apply is_prefix_b_iff. Qed.

Lemma inside_trans pi t a: inside (pi ++ [t]) a -> inside pi a.
Proof. intros [s e]. exists ([t] ++ s). rewrite e. symmetry. apply app_assoc. Qed.

Lemma inside_sib pi t1 t2 a: inside (pi ++ [t1]) a -> inside (pi ++ [t2]) a -> t1 = t2.
Proof.
  intros [s1 e1] [s2 e2]. rewrite e1 in e2. rewrite <- !app_assoc in e2. apply app_inv_head in e2. simpl in e2. congruence.
Qed.

Lemma not_inside_local pi t a: apos a = pi -> ~ inside (pi ++ [t]) a.
Proof.
  intros e [s h]. rewrite e in h. apply (f_equal (@length Tok)) in h. rewrite !app_length in h. simpl in h. lia.
Qed.

Fixpoint AtomIn (a: Atom) (t: Ty): Prop
:= match t with
   | tany => False
   | tvar b => a = b
   | tinst _ cs => (fix go (l: list (BPath * Ty)): Prop := match l with nil => False | (_, x) :: r => AtomIn a x \/ go r end) cs
   end.

Lemma AtomIn_inst a Ia cs: AtomIn a (tinst Ia cs) <-> exists c x, In (c, x) cs /\ AtomIn a x.
Proof.
  simpl. induction cs as [|[c x] r IH]; simpl; split; [intros []|intros [c [x [[] _]]]|..].
  - intros [h|h]; [exists c, x; split; [left; reflexivity|exact h]|]. apply IH in h as [c' [x' [h1 h2]]]. exists c', x'. split; [right; exact h1|exact h2].
  - intros [c' [x' [[e|h1] h2]]]; [left; injection e as e1 e2; subst; exact h2|right; apply IH; exists c', x'; split; assumption].
Qed.

Lemma AtomIn_look a Ia c cs: AtomIn a (look c cs) -> AtomIn a (tinst Ia cs).
Proof.
  intros h. apply AtomIn_inst. induction cs as [|[c' x] r IH]; simpl in h.
  - simpl in h. destruct h.
  - destruct (BPath_eq_dec c c'); [subst; exists c', x; split; [left; reflexivity|exact h]|].
    destruct (IH h) as [c2 [x2 [h1 h2]]]. exists c2, x2. split; [right; exact h1|exact h2].
Qed.

Section Ext.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Variable S: TypeSpace.
Notation Sb := S.(SubSpaceType).

Definition AgreeV (Q: Atom -> Prop) (i1 i2: Atom -> S.(SpaceType)): SProp := forall a, Q a -> eqv S (i1 a) (i2 a).

Lemma AgreeV_refl Q i: AgreeV Q i i. Proof. intros a _. apply eqv_refl. Qed.
Lemma AgreeV_sym Q i1 i2: AgreeV Q i1 i2 -> AgreeV Q i2 i1. Proof. intros h a q. apply eqv_sym. apply h. exact q. Qed.
Lemma AgreeV_trans Q i1 i2 i3: AgreeV Q i1 i2 -> AgreeV Q i2 i3 -> AgreeV Q i1 i3. Proof. intros h1 h2 a q. eapply eqv_trans; [apply h1|apply h2]; exact q. Qed.
Lemma AgreeV_mono Q Q' i1 i2: (forall a, Q' a -> Q a) -> AgreeV Q i1 i2 -> AgreeV Q' i1 i2. Proof. intros h h1 a q. apply h1. apply h. exact q. Qed.

Lemma interp_ext (i1 i2: Atom -> S.(SpaceType)) (Q: Atom -> Prop) (H: AgreeV Q i1 i2) n: forall t, ty_size t <= n -> (forall a, AtomIn a t -> Q a) -> eqv S (interp S i1 t) (interp S i2 t).
Proof.
  induction n as [|n IH]; intros t ht hq; [destruct t; simpl in ht; lia|].
  destruct t as [|b|Ia cs].
  - apply eqv_refl.
  - simpl. apply H. apply hq. simpl. reflexivity.
  - eapply eqv_trans; [apply interp_inst|]. eapply eqv_trans; [|apply eqv_sym; apply interp_inst].
    apply stinterface_eqv. intros p. apply IH.
    + pose proof (look_lt Ia (scpath p) cs). rewrite ty_size_inst in *. lia.
    + intros a ha. apply hq. eapply AtomIn_look. exact ha.
Qed.

Lemma tsubst_eqv {V: Type} (b b': V -> S.(SpaceType)) (u: UserType V): (forall v, eqv S (b v) (b' v)) -> eqv S (tsubst (space := S) b u) (tsubst (space := S) b' u).
Proof.
  intros H. induction u as [v| |Ia args IH]; simpl.
  - apply H.
  - apply eqv_refl.
  - apply stinterface_eqv. intros p. apply IH.
Qed.

Fixpoint ctx_atoms (s: Sort): SortElimination Ty s -> Atom -> Prop
:= match s as s0 return SortElimination Ty s0 -> Atom -> Prop with
   | nil => fun _ _ => False
   | cons T s' => fun c a => (exists k: T, AtomIn a (fst c k)) \/ ctx_atoms s' (snd c) a
   end.

Fixpoint CtxRel (iota: Atom -> S.(SpaceType)) (s: Sort): SortElimination Ty s -> SortElimination S.(SpaceType) s -> SProp
:= match s as s0 return SortElimination Ty s0 -> SortElimination S.(SpaceType) s0 -> SProp with
   | nil => fun _ _ => TrueS
   | cons T s' => fun c d => AndS (forall k: T, Sb (interp S iota (fst c k)) (fst d k)) (CtxRel iota s' (snd c) (snd d))
   end.

Lemma ctx_atoms_apply (s: Sort): forall (c: SortElimination Ty s) (i: SumSort s) a, AtomIn a (apply_elimination c i) -> ctx_atoms s c a.
Proof.
  induction s as [|T s' IH]; intros c i a h.
  - destruct i.
  - destruct i as [k|i']; simpl in *.
    + left. exists k. exact h.
    + right. exact (IH _ _ _ h).
Qed.

Lemma CtxRel_apply iota (s: Sort): forall (c: SortElimination Ty s) (d: SortElimination S.(SpaceType) s) (i: SumSort s), CtxRel iota s c d -> Sb (interp S iota (apply_elimination c i)) (apply_elimination d i).
Proof.
  induction s as [|T s' IH]; intros c d i h.
  - destruct i.
  - destruct i as [k|i']; simpl in *.
    + exact (andL _ _ h k).
    + exact (IH _ _ i' (andR _ _ h)).
Qed.

Lemma CtxRel_ext iota iota' (s: Sort): forall (c: SortElimination Ty s) (d: SortElimination S.(SpaceType) s), AgreeV (ctx_atoms s c) iota iota' -> CtxRel iota s c d -> CtxRel iota' s c d.
Proof.
  induction s as [|T s' IH]; intros c d hA h; simpl in *.
  - exact h.
  - split.
    + intros k. pose proof (andL _ _ h k) as hk.
      assert (eqv S (interp S iota (fst c k)) (interp S iota' (fst c k))) as e.
      { eapply interp_ext; [exact hA|exact (le_n _)|]. intros a ha. left. exists k. exact ha. }
      exact (Sub_eqv S _ _ _ _ hk e (eqv_refl S _)).
    + eapply IH; [|exact (andR _ _ h)]. eapply AgreeV_mono; [|exact hA]. intros a ha. right. exact ha.
Qed.
End Ext.

(* ---- part E3 ---- *)
Require Import List Lia Bool Eqdep_dec. Import ListNotations.

Lemma AtomIn_mkTy {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)} a Ia (args: scheme.(IParameter) Ia -> Ty): AtomIn a (mkTy Ia args) -> exists p, AtomIn a (args p).
Proof.
  unfold mkTy. intros h. apply AtomIn_inst in h as [c [x [h1 h2]]]. apply in_map_iff in h1 as [p [e hp]].
  injection e as e1 e2. subst x. exists p. exact h2.
Qed.

Lemma AtomIn_tsubstTy {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)} {V: Type} (b: V -> Ty) (u: UserType V) a: AtomIn a (tsubstTy b u) -> exists v, AtomIn a (b v).
Proof.
  induction u as [v| |Ia args IH]; simpl; intros h.
  - exists v. exact h.
  - destruct h.
  - apply AtomIn_mkTy in h as [p hp]. exact (IH p hp).
Qed.

Section Disp.
Variable S: TypeSpace.
Notation Sb := S.(SubSpaceType).

Definition dispatch (base: Atom -> S.(SpaceType)) (cs: list (Pos * (Atom -> S.(SpaceType)))): Atom -> S.(SpaceType)
:= fun a => match find (fun pc => inside_b (fst pc) a) cs with Some pc => (snd pc) a | None => base a end.

Lemma dispatch_none base cs a: (forall pc ic, In (pc, ic) cs -> ~ inside pc a) -> dispatch base cs a = base a.
Proof.
  intros h. unfold dispatch. destruct (find (fun pc => inside_b (fst pc) a) cs) as [[pc ic]|] eqn:e; [|reflexivity].
  exfalso. apply find_some in e as [e1 e2]. apply inside_b_iff in e2. exact (h pc ic e1 e2).
Qed.

Lemma dispatch_some base cs a pc ic: In (pc, ic) cs -> inside pc a -> (forall pc' ic', In (pc', ic') cs -> inside pc' a -> ic' a = ic a) -> dispatch base cs a = ic a.
Proof.
  intros hin hi uniq. unfold dispatch.
  destruct (find (fun pc => inside_b (fst pc) a) cs) as [[pc' ic']|] eqn:e.
  - apply find_some in e as [e1 e2]. apply inside_b_iff in e2. exact (uniq pc' ic' e1 e2).
  - exfalso. apply find_none with (x := (pc, ic)) in e; [|exact hin]. simpl in e. apply inside_b_iff in hi. rewrite hi in e. discriminate.
Qed.

Lemma child_agree (base ic i i': Atom -> S.(SpaceType)) (pc: Pos) (Qc Qp: Atom -> Prop)
  (H1: AgreeV S (fun a => ~ inside pc a) base ic)
  (H2: forall a, inside pc a -> eqv S (i a) (ic a))
  (H3: forall a, ~ inside pc a -> Qc a -> Qp a)
  (H3b: forall a, ~ inside pc a -> Qc a -> eqv S (i a) (base a))
  (H4: forall a, inside pc a -> Qp a)
  (H5: AgreeV S Qp i i'): AgreeV S Qc ic i'.
Proof.
  intros a qa. destruct (inside_b pc a) eqn:e.
  - apply inside_b_iff in e as hi. eapply eqv_trans; [apply eqv_sym; apply H2; exact hi|]. apply H5. apply H4. exact hi.
  - assert (hn: ~ inside pc a) by (intros hi; apply inside_b_iff in hi; rewrite hi in e; discriminate).
    eapply eqv_trans; [apply eqv_sym; apply H1; exact hn|].
    eapply eqv_trans; [apply eqv_sym; apply H3b; assumption|]. apply H5. apply H3; assumption.
Qed.
End Disp.

Definition falseSS' {P: SProp} (f: FalseS): P := match f with end.

Lemma exS_choice {A K X: Type} (key: A -> K) (l: list A) (dk: forall k k': K, {k = k'} + {k <> k'}) (P: A -> X -> SProp) (d: X)
  : (forall a a', In a l -> In a' l -> key a = key a' -> a = a') -> (forall a, In a l -> ExS (P a)) -> ExS (fun F: K -> X => forall a, In a l -> P a (F (key a))).
Proof.
  induction l as [|a0 l IH]; intros hinj H.
  - refine (exS_intro _ (fun _ => d) _). intros a h. destruct h.
  - destruct (H a0 (or_introl eq_refl)) as [x0 px0].
    refine (match IH (fun a a' ha ha' e => hinj a a' (or_intror ha) (or_intror ha') e) (fun a ha => H a (or_intror ha)) with exS_intro _ F' pF' => _ end).
    refine (exS_intro _ (fun k => if dk k (key a0) then x0 else F' k) _).
    intros a ha. destruct ha as [e|ha].
    + subst. destruct (dk (key a) (key a)) as [_|n]; [exact px0|exact (falseSS' (false_falseS (n eq_refl)))].
    + destruct (dk (key a) (key a0)) as [e|n].
      * pose proof (hinj a a0 (or_intror ha) (or_introl eq_refl) e) as ea. destruct ea. exact px0.
      * exact (pF' a ha).
Qed.

Definition bp_eqb (a b: BPath): bool := if BPath_eq_dec a b then true else false.

Section Param.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Definition param_of {X: Type} (Ia: scheme.(Interface)) (c: BPath) (d: X) (f: scheme.(IParameter) Ia -> X): X
:= match find (fun p => bp_eqb (scpath p) c) enum_of with Some p => f p | None => d end.

Lemma param_of_scpath {X: Type} Ia (p0: scheme.(IParameter) Ia) (d: X) (f: scheme.(IParameter) Ia -> X): param_of Ia (scpath p0) d f = f p0.
Proof.
  unfold param_of. destruct (find (fun p => bp_eqb (scpath p) (scpath p0)) enum_of) as [p|] eqn:e.
  - apply find_some in e as [_ e2]. unfold bp_eqb in e2. destruct (BPath_eq_dec (scpath p) (scpath p0)); [|discriminate].
    apply scpath_inj in e. subst. reflexivity.
  - exfalso. apply find_none with (x := p0) in e; [|apply enum_of_complete]. unfold bp_eqb in e. destruct (BPath_eq_dec (scpath p0) (scpath p0)); [discriminate|congruence].
Qed.
End Param.

(* ---- part E4 ---- *)
Require Import List Lia Bool Eqdep_dec. Import ListNotations.

Lemma Pos_eqb_dec (a b: Pos): {a = b} + {a <> b}. Proof. apply Pos_eq_dec. Defined.

Section Sound.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.
Context {ss: SSet scheme.(Interface)}.
Variable S: TypeSpace.
Hypothesis Cs: ConsistentTypeSpace S.
Notation Sb := S.(SubSpaceType).
Notation IT := (interp S).

Definition ModelCc (iota: Atom -> S.(SpaceType)) (c: Constr): SProp
:= match c with
   | CSub t t' => Sb (IT iota t) (IT iota t')
   | CInv cond => CondModel S iota cond
   | CFail => FalseS
   end.
Definition ModelC (iota: Atom -> S.(SpaceType)) (cs: list Constr): SProp := forall c, In c cs -> ModelCc iota c.

Definition Qpi (pi: Pos) (Input: Sort) (ctxT: SortElimination Ty Input) (a: Atom): Prop := inside pi a \/ ctx_atoms Input ctxT a.
Definition OuterCtx (pi: Pos) (Input: Sort) (ctxT: SortElimination Ty Input): Prop := forall a, ctx_atoms Input ctxT a -> exists r, r <> nil /\ pi = apos a ++ r.

Definition SoundBody (Input: Sort) (pi: Pos) (ctxT: SortElimination Ty Input) (e: Expression Input) (t: S.(SpaceType)) (iota0 iota: Atom -> S.(SpaceType)): SProp
:= AndS (AgreeV S (fun a => ~ inside pi a) iota0 iota)
        (forall iota', AgreeV S (Qpi pi Input ctxT) iota iota' -> AndS (ModelC iota' (gcs pi ctxT e)) (Sb (IT iota' (gty pi ctxT e)) t)).
Definition SoundConcl (Input: Sort) (pi: Pos) (ctxT: SortElimination Ty Input) (e: Expression Input) (t: S.(SpaceType)) (iota0: Atom -> S.(SpaceType)): SProp
:= ExS (SoundBody Input pi ctxT e t iota0).

Lemma outer_child Input pi ctxT tok: OuterCtx pi Input ctxT -> OuterCtx (pi ++ [tok]) Input ctxT.
Proof.
  intros H a ha. destruct (H a ha) as [r [hr e]]. exists (r ++ [tok]). split.
  - intros e2. apply app_eq_nil in e2 as [_ e3]. discriminate.
  - rewrite e. rewrite app_assoc. reflexivity.
Qed.

Lemma ctx_not_inside Input pi ctxT: OuterCtx pi Input ctxT -> forall a, ctx_atoms Input ctxT a -> forall tok, ~ inside (pi ++ [tok]) a.
Proof.
  intros H a ha tok [s e]. destruct (H a ha) as [r [hr e2]].
  rewrite e2 in e. apply (f_equal (@length Tok)) in e. rewrite !length_app in e. simpl in e. destruct r; [congruence|simpl in e; lia].
Qed.

Lemma ctx_not_local Input pi ctxT: OuterCtx pi Input ctxT -> forall a, ctx_atoms Input ctxT a -> apos a <> pi.
Proof.
  intros H a ha e. destruct (H a ha) as [r [hr e2]]. rewrite e in e2.
  apply (f_equal (@length Tok)) in e2. rewrite length_app in e2. destruct r; [congruence|simpl in e2; lia].
Qed.

Definition ibase (iota0: Atom -> S.(SpaceType)) (pi: Pos) (res: S.(SpaceType)) (rec: BPath -> BPath -> option S.(SpaceType)): Atom -> S.(SpaceType)
:= fun a => match a with
            | ARes p' => if Pos_eqb_dec p' pi then res else iota0 a
            | ARecv p' jc c => if Pos_eqb_dec p' pi then match rec jc c with Some x => x | None => iota0 a end else iota0 a
            | _ => iota0 a
            end.

Lemma ibase_out iota0 pi res rec a: apos a <> pi -> ibase iota0 pi res rec a = iota0 a.
Proof.
  intros h. unfold ibase. destruct a; simpl in h; try reflexivity; (destruct (Pos_eqb_dec _ pi); [congruence|reflexivity]).
Qed.
Lemma ibase_res iota0 pi res rec: ibase iota0 pi res rec (ARes pi) = res.
Proof. unfold ibase. destruct (Pos_eqb_dec pi pi); [reflexivity|congruence]. Qed.
Lemma ibase_rec iota0 pi res rec jc c x: rec jc c = Some x -> ibase iota0 pi res rec (ARecv pi jc c) = x.
Proof. intros h. unfold ibase. destruct (Pos_eqb_dec pi pi); [|congruence]. rewrite h. reflexivity. Qed.

Lemma inside_self pi a: apos a = pi -> inside pi a.
Proof. intros e. exists nil. rewrite app_nil_r. exact e. Qed.

Lemma invoke_core (Input: Sort) (ctxS: SortElimination S.(SpaceType) Input) (er: Expression Input) (m: scheme.(Method)) (args: scheme.(MInput) m -> Expression Input) (tr: S.(SpaceType)) (sg: SpaceMethodSignature S (scheme.(MInput) m))
  (rec: BPath -> BPath -> option S.(SpaceType))
  (IHr: forall pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl Input pi ctxT er tr iota0)
  (IHk: forall k pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl Input pi ctxT (args k) (sg.(smsinput) k) iota0)
  (Hcond: forall pi ctxT iota', Sb (IT iota' (gty (pi ++ [PRecv]) ctxT er)) tr -> (forall k: scheme.(MInput) m, Sb (IT iota' (gty (pi ++ [PArg (scpath k)]) ctxT (args k))) (sg.(smsinput) k)) -> eqv S (iota' (ARes pi)) sg.(smsresult) -> (forall jc c x, rec jc c = Some x -> eqv S (iota' (ARecv pi jc c)) x) -> ModelCc iota' (CInv (mkCond (gty (pi ++ [PRecv]) ctxT er) (invCons pi (gty (pi ++ [PRecv]) ctxT er) m (fun k: scheme.(MInput) m => gty (pi ++ [PArg (scpath k)]) ctxT (args k)) (ARes pi)))))
  : forall pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl Input pi ctxT (einvoke er m args) sg.(smsresult) iota0.
Proof.
  intros pi ctxT iota0 Ho Hr.
  set (pr := pi ++ [PRecv]).
  set (ib := ibase iota0 pi sg.(smsresult) rec).
  assert (Hag0: AgreeV S (ctx_atoms Input ctxT) iota0 ib).
  { intros a ha. unfold ib. rewrite (ibase_out iota0 pi _ rec a (ctx_not_local Input pi ctxT Ho a ha)). apply eqv_refl. }
  pose proof (CtxRel_ext S iota0 ib Input ctxT ctxS Hag0 Hr) as Hrb.
  pose proof (IHr pr ctxT ib (outer_child Input pi ctxT PRecv Ho) Hrb) as Rr.
  destruct Rr as [ior Br]. destruct Br as [Ar Rr'].
  assert (HF: ExS (fun F: BPath -> (Atom -> S.(SpaceType)) => forall k: scheme.(MInput) m, In k enum_of -> SoundBody Input (pi ++ [PArg (scpath k)]) ctxT (args k) (sg.(smsinput) k) ib (F (scpath k)))).
  { apply (exS_choice (fun k: scheme.(MInput) m => scpath k) enum_of BPath_eq_dec (fun (k: scheme.(MInput) m) iot => SoundBody Input (pi ++ [PArg (scpath k)]) ctxT (args k) (sg.(smsinput) k) ib iot) ib).
    - intros k k' _ _ e. exact (scpath_inj e).
    - intros k _. exact (IHk k (pi ++ [PArg (scpath k)]) ctxT ib (outer_child Input pi ctxT _ Ho) Hrb). }
  destruct HF as [F HF].
  set (chl := (pr, ior) :: map (fun k: scheme.(MInput) m => (pi ++ [PArg (scpath k)], F (scpath k))) enum_of).
  set (io := dispatch S ib chl).
  assert (none: forall a, (forall tok, ~ inside (pi ++ [tok]) a) -> io a = ib a).
  { intros a h. unfold io. apply dispatch_none. intros pc ic hin. subst chl. destruct hin as [e|hin].
    - injection e as e1 e2. subst. apply h.
    - apply in_map_iff in hin as [k [e _]]. injection e as e1 e2. subst. apply h. }
  assert (uniq_r: forall a, inside pr a -> io a = ior a).
  { intros a hi. unfold io. eapply dispatch_some; [left; reflexivity|exact hi|].
    intros pc' ic' hin hi'. destruct hin as [e|hin].
    - injection e as e1 e2. subst. reflexivity.
    - apply in_map_iff in hin as [k [e _]]. injection e as e1 e2. subst. pose proof (inside_sib pi PRecv (PArg (scpath k)) a hi hi') as h. discriminate. }
  assert (uniq_k: forall (k: scheme.(MInput) m) a, inside (pi ++ [PArg (scpath k)]) a -> io a = F (scpath k) a).
  { intros k a hi. unfold io. eapply dispatch_some; [right; apply in_map_iff; exists k; split; [reflexivity|apply enum_of_complete]|exact hi|].
    intros pc' ic' hin hi'. destruct hin as [e|hin].
    - injection e as e1 e2. subst. pose proof (inside_sib pi (PArg (scpath k)) PRecv a hi hi') as h. discriminate.
    - apply in_map_iff in hin as [k' [e _]]. injection e as e1 e2. subst. pose proof (inside_sib pi (PArg (scpath k)) (PArg (scpath k')) a hi hi') as h.
      injection h as h. rewrite h. reflexivity. }
  refine (exS_intro _ io (andS _ _ _ _)).
  - intros a hn. assert (ha: forall tok, ~ inside (pi ++ [tok]) a) by (intros tok hh; apply hn; eapply inside_trans; exact hh).
    rewrite (none a ha). unfold ib. rewrite (ibase_out iota0 pi _ rec a); [apply eqv_refl|]. intros e. apply hn. apply inside_self. exact e.
  - intros iota' Hag.
    assert (Agr_r: AgreeV S (Qpi pr Input ctxT) ior iota').
    { eapply (child_agree S ib ior io iota' pr (Qpi pr Input ctxT) (Qpi pi Input ctxT) Ar).
      - intros a hi. rewrite (uniq_r a hi). apply eqv_refl.
      - intros a hn qa. destruct qa as [qa|qa]; [exfalso; exact (hn qa)|]. right. exact qa.
      - intros a hn qa. destruct qa as [qa|qa]; [exfalso; exact (hn qa)|]. rewrite (none a (ctx_not_inside Input pi ctxT Ho a qa)). apply eqv_refl.
      - intros a hi. left. eapply inside_trans. exact hi.
      - exact Hag. }
    assert (Agr_k: forall k: scheme.(MInput) m, AgreeV S (Qpi (pi ++ [PArg (scpath k)]) Input ctxT) (F (scpath k)) iota').
    { intros k. pose proof (andL _ _ (HF k (enum_of_complete k))) as Ak.
      eapply (child_agree S ib (F (scpath k)) io iota' (pi ++ [PArg (scpath k)]) (Qpi (pi ++ [PArg (scpath k)]) Input ctxT) (Qpi pi Input ctxT) Ak).
      - intros a hi. rewrite (uniq_k k a hi). apply eqv_refl.
      - intros a hn qa. destruct qa as [qa|qa]; [exfalso; exact (hn qa)|]. right. exact qa.
      - intros a hn qa. destruct qa as [qa|qa]; [exfalso; exact (hn qa)|]. rewrite (none a (ctx_not_inside Input pi ctxT Ho a qa)). apply eqv_refl.
      - intros a hi. left. eapply inside_trans. exact hi.
      - exact Hag. }
    assert (hres: eqv S (iota' (ARes pi)) sg.(smsresult)).
    { assert (hi: Qpi pi Input ctxT (ARes pi)) by (left; apply inside_self; reflexivity).
      eapply eqv_trans; [apply eqv_sym; exact (Hag _ hi)|].
      rewrite (none (ARes pi)); [|intros tok; apply not_inside_local; reflexivity].
      unfold ib. rewrite ibase_res. apply eqv_refl. }
    assert (hrec: forall jc c x, rec jc c = Some x -> eqv S (iota' (ARecv pi jc c)) x).
    { intros jc c x h. assert (hi: Qpi pi Input ctxT (ARecv pi jc c)) by (left; apply inside_self; reflexivity).
      eapply eqv_trans; [apply eqv_sym; exact (Hag _ hi)|].
      rewrite (none (ARecv pi jc c)); [|intros tok; apply not_inside_local; reflexivity].
      unfold ib. rewrite (ibase_rec iota0 pi _ rec jc c x h). apply eqv_refl. }
    refine (andS _ _ _ _).
    + intros c hc. simpl in hc. destruct hc as [e|hc].
      * subst c. eapply Hcond.
        -- exact (andR _ _ (Rr' iota' Agr_r)).
        -- intros k. exact (andR _ _ (andR _ _ (HF k (enum_of_complete k)) iota' (Agr_k k))).
        -- exact hres.
        -- exact hrec.
      * apply in_app_or in hc as [hc|hc].
        -- exact (andL _ _ (Rr' iota' Agr_r) c hc).
        -- apply in_flat_map in hc as [k [hk hc]]. exact (andL _ _ (andR _ _ (HF k hk) iota' (Agr_k k)) c hc).
    + simpl. exact (andL _ _ hres).
Qed.

Lemma invoke_case (Input: Sort) (ctxS: SortElimination S.(SpaceType) Input) (er: Expression Input) (m: scheme.(Method)) (args: scheme.(MInput) m -> Expression Input) (tr: S.(SpaceType)) (sg: SpaceMethodSignature S (scheme.(MInput) m))
  (CM: CheckMethod (space := S) m tr sg)
  (IHr: forall pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl Input pi ctxT er tr iota0)
  (IHk: forall k pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl Input pi ctxT (args k) (sg.(smsinput) k) iota0)
  : forall pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl Input pi ctxT (einvoke er m args) sg.(smsresult) iota0.
Proof.
  revert IHr IHk. induction CM as [tr sg u|J0 b d0]; intros IHr IHk.
  - refine (invoke_core Input ctxS er m args tr sg (fun _ _ => None) IHr IHk _).
    intros pi ctxT iota' Hrecv Hargs Hres Hrec. refine (andS _ _ _ _).
    + intros J args' h1. exact (falseSS' (Cs.(ctsinterfaceunreachable) J args' (S.(sstur) _ _ (S.(ssttrans) _ _ _ h1 Hrecv) u))).
    + intros h1. exact (Cs.(ctsanyunreachable) (S.(sstur) _ _ (S.(ssttrans) _ _ _ h1 Hrecv) u)).
  - refine (invoke_core Input ctxS er m args (S.(stinterface) J0 b) (mssubst (space := S) b ((hierarchy.(hinterface) J0).(uisbody).(ubsmethod) m d0))
              (fun jc c => if BPath_eq_dec jc (scpath J0) then Some (param_of J0 c S.(stany) b) else None) IHr IHk _).
    intros pi ctxT iota' Hrecv Hargs Hres Hrec.
    assert (hb: forall p, eqv S (IT iota' (bI pi J0 p)) (b p)).
    { intros p. assert (h: (fun jc c => if BPath_eq_dec jc (scpath J0) then Some (param_of J0 c S.(stany) b) else None) (scpath J0) (scpath p) = Some (b p)).
      { simpl. destruct (BPath_eq_dec (scpath J0) (scpath J0)); [|congruence]. rewrite param_of_scpath. reflexivity. }
      exact (Hrec _ _ _ h). }
    assert (hrecv: eqv S (IT iota' (mkTy J0 (bI pi J0))) (S.(stinterface) J0 b)).
    { eapply eqv_trans; [apply interp_mkTy|]. apply stinterface_eqv. intros p. exact (hb p). }
    assert (hsub: forall u: UserType (scheme.(IParameter) J0), eqv S (IT iota' (tsubstTy (bI pi J0) u)) (tsubst (space := S) b u)).
    { intros u. eapply eqv_trans; [apply interp_tsubstTy|]. apply tsubst_eqv. intros p. exact (hb p). }
    refine (andS _ _ _ _).
    + intros J args' h1. pose proof (Cs.(ctsinterface) J args' J0 b (S.(ssttrans) _ _ _ h1 Hrecv)) as H.
      pose proof (eqS_eq (proj1_exSS H)) as e. destruct e.
      cbn [ccons]. unfold invCons. destruct (scs_dec (declSet J) m) as [d|nd]; [|exact (falseSS' (nd d0))].
      cbn. intros p hp. simpl in hp. destruct hp as [e|hp].
      * subst p. simpl. exact (Sub_eqv S _ _ _ _ Hrecv (eqv_refl S _) (eqv_sym S _ _ hrecv)).
      * apply in_app_or in hp as [hp|hp].
        -- apply in_map_iff in hp as [k [e _]]. subst p. simpl.
           exact (Sub_eqv S _ _ _ _ (Hargs k) (eqv_refl S _) (eqv_sym S _ _ (hsub _))).
        -- destruct hp as [e|[]]. subst p. simpl.
           exact (Sub_eqv S _ _ _ _ (S.(sstrefl) _) (eqv_sym S _ _ (hsub _)) (eqv_sym S _ _ Hres)).
    + intros h1. exact (Cs.(ctsanyinterface) J0 b (S.(ssttrans) _ _ _ h1 Hrecv)).
Qed.
End Sound.

(* ---- part E5 ---- *)
Require Import List Lia Bool Eqdep_dec. Import ListNotations.

Definition code_of {T: Type} {FT: Finite T} {X: Type} (c: BPath) (d: X) (f: T -> X): X
:= match find (fun p => bp_eqb (scpath p) c) enum_of with Some p => f p | None => d end.

Lemma code_of_scpath {T: Type} {FT: Finite T} {X: Type} (p0: T) (d: X) (f: T -> X): code_of (scpath p0) d f = f p0.
Proof.
  unfold code_of. destruct (find (fun p => bp_eqb (scpath p) (scpath p0)) enum_of) as [p|] eqn:e.
  - apply find_some in e as [_ e2]. unfold bp_eqb in e2. destruct (BPath_eq_dec (scpath p) (scpath p0)); [|discriminate].
    apply scpath_inj in e. subst. reflexivity.
  - exfalso. apply find_none with (x := p0) in e; [|apply enum_of_complete]. unfold bp_eqb in e. destruct (BPath_eq_dec (scpath p0) (scpath p0)); [discriminate|congruence].
Qed.

Lemma item_key_inj {A: Type} `{SubCountable A} (s: SCSet A) (it it': Item s): scpath (imeth it) = scpath (imeth it') -> it = it'.
Proof.
  intros e. apply scpath_inj in e. destruct it as [m c], it' as [m' c']. simpl in e. subst. reflexivity.
Qed.

Section Obj.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.
Context {ss: SSet scheme.(Interface)}.
Variable S: TypeSpace.
Hypothesis Cs: ConsistentTypeSpace S.
Notation Sb := S.(SubSpaceType).
Notation IT := (interp S).

Variables (Input: Sort) (ctxS: SortElimination S.(SpaceType) Input) (Ia: scheme.(Interface)) (methods: SCSet scheme.(Method))
  (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (scheme.(MInput) method :: Input))
  (arguments: scheme.(IParameter) Ia -> S.(SpaceType))
  (signatures: forall method: scheme.(Method), SCSetContains methods method -> SpaceMethodSignature S (scheme.(MInput) method)).

Definition extData (it_find: BPath -> option (Item methods)): BPath -> BPath -> option S.(SpaceType)
:= fun mc kc => match it_find mc with
                | Some it => Some (code_of kc S.(stany) (fun k => (signatures (imeth it) (icont it)).(smsinput) k))
                | None => None
                end.

Definition findItem (mc: BPath): option (Item methods) := find (fun it => bp_eqb (scpath (imeth it)) mc) (scs_items methods).

Lemma findItem_scpath (it: Item methods): In it (scs_items methods) -> findItem (scpath (imeth it)) = Some it.
Proof.
  intros h. unfold findItem. destruct (find (fun it' => bp_eqb (scpath (imeth it')) (scpath (imeth it))) (scs_items methods)) as [it'|] eqn:e.
  - apply find_some in e as [e1 e2]. unfold bp_eqb in e2. destruct (BPath_eq_dec (scpath (imeth it')) (scpath (imeth it))); [|discriminate].
    f_equal. apply item_key_inj. exact e.
  - exfalso. apply find_none with (x := it) in e; [|exact h]. unfold bp_eqb in e. destruct (BPath_eq_dec (scpath (imeth it)) (scpath (imeth it))); [discriminate|congruence].
Qed.

Definition ibaseO (iota0: Atom -> S.(SpaceType)) (pi: Pos): Atom -> S.(SpaceType)
:= fun a => match a with
            | AObj p' c => if Pos_eqb_dec p' pi then code_of c (iota0 a) arguments else iota0 a
            | AExt p' mc kc => if Pos_eqb_dec p' pi then match extData findItem mc kc with Some x => x | None => iota0 a end else iota0 a
            | _ => iota0 a
            end.

Lemma ibaseO_out iota0 pi a: apos a <> pi -> ibaseO iota0 pi a = iota0 a.
Proof. intros h. unfold ibaseO. destruct a; simpl in h; try reflexivity; (destruct (Pos_eqb_dec _ pi); [congruence|reflexivity]). Qed.
Lemma ibaseO_obj iota0 pi p: ibaseO iota0 pi (AObj pi (scpath p)) = arguments p.
Proof. unfold ibaseO. destruct (Pos_eqb_dec pi pi); [|congruence]. apply code_of_scpath. Qed.
Lemma ibaseO_ext iota0 pi (it: Item methods) k: In it (scs_items methods) -> ibaseO iota0 pi (AExt pi (scpath (imeth it)) (scpath k)) = (signatures (imeth it) (icont it)).(smsinput) k.
Proof.
  intros h. unfold ibaseO. destruct (Pos_eqb_dec pi pi); [|congruence]. unfold extData. rewrite (findItem_scpath it h).
  apply code_of_scpath.
Qed.
End Obj.

Section ObjCase.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.
Context {ss: SSet scheme.(Interface)}.
Variable S: TypeSpace.
Hypothesis Cs: ConsistentTypeSpace S.
Notation Sb := S.(SubSpaceType).
Notation IT := (interp S).

Variables (Input: Sort) (ctxS: SortElimination S.(SpaceType) Input) (Ia: scheme.(Interface)) (methods: SCSet scheme.(Method))
  (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (scheme.(MInput) method :: Input))
  (arguments: scheme.(IParameter) Ia -> S.(SpaceType))
  (signatures: forall method: scheme.(Method), SCSetContains methods method -> SpaceMethodSignature S (scheme.(MInput) method)).
Hypothesis HSub: SubSpaceBodySignature {| sbsmethods := methods; sbsmethod := signatures |} (bssubst (space := S) arguments (hierarchy.(hinterface) Ia).(uisbody)).

Definition bodyCtx (ctxT: SortElimination Ty Input) (pi: Pos) (it: Item methods): SortElimination Ty (scheme.(MInput) (imeth it) :: Input)
:= match scs_dec (declSet Ia) (imeth it) with
   | sbleftS d => declCtx Input ctxT pi Ia (imeth it) d
   | sbrightS _ => extraCtx Input ctxT pi (imeth it)
   end.

Lemma bodyCtx_outer pi ctxT it: OuterCtx pi Input ctxT -> OuterCtx (pi ++ [PBody (scpath (imeth it))]) (scheme.(MInput) (imeth it) :: Input) (bodyCtx ctxT pi it).
Proof.
  intros Ho a ha. unfold bodyCtx in ha. simpl in ha.
  assert (hl: forall (T: Ty -> Prop), True) by (intros; exact Logic.I).
  destruct (scs_dec (declSet Ia) (imeth it)) as [d|nd]; simpl in ha; destruct ha as [[k hk]|ha].
  - apply AtomIn_tsubstTy in hk as [p hp]. simpl in hp. subst a. exists [PBody (scpath (imeth it))]. split; [discriminate|reflexivity].
  - destruct (outer_child Input pi ctxT (PBody (scpath (imeth it))) Ho a ha) as [r hr]. exists r. exact hr.
  - simpl in hk. subst a. exists [PBody (scpath (imeth it))]. split; [discriminate|reflexivity].
  - destruct (outer_child Input pi ctxT (PBody (scpath (imeth it))) Ho a ha) as [r hr]. exists r. exact hr.
Qed.

Lemma bodyCtx_rel pi ctxT iota0 (it: Item methods): In it (scs_items methods) -> OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS ->
  CtxRel S (ibaseO S Ia methods arguments signatures iota0 pi) (scheme.(MInput) (imeth it) :: Input) (bodyCtx ctxT pi it) (pair_elimination (signatures (imeth it) (icont it)).(smsinput) ctxS).
Proof.
  intros hit Ho Hr. set (ib := ibaseO S Ia methods arguments signatures iota0 pi).
  assert (Hag0: AgreeV S (ctx_atoms Input ctxT) iota0 ib).
  { intros a ha. unfold ib. rewrite (ibaseO_out S Ia methods arguments signatures iota0 pi a (ctx_not_local Input pi ctxT Ho a ha)). apply eqv_refl. }
  pose proof (CtxRel_ext S iota0 ib Input ctxT ctxS Hag0 Hr) as Hrb.
  unfold bodyCtx. destruct (scs_dec (declSet Ia) (imeth it)) as [d|nd].
  - simpl. refine (andS _ _ _ Hrb). intros k.
    pose proof (HSub.(ssbsmethod) (imeth it) d) as H.
    assert (hsub: forall u: UserType (scheme.(IParameter) Ia), eqv S (IT ib (tsubstTy (objA pi Ia) u)) (tsubst (space := S) arguments u)).
    { intros u. eapply eqv_trans; [apply interp_tsubstTy|]. apply tsubst_eqv. intros p. change (eqv S (ib (AObj pi (scpath p))) (arguments p)). unfold ib. rewrite (ibaseO_obj S Ia methods arguments signatures iota0 pi p). apply eqv_refl. }
    exact (Sub_eqv S _ _ _ _ (ssmsinput H k) (eqv_sym S _ _ (hsub _)) (eqv_refl S _)).
  - simpl. refine (andS _ _ _ Hrb). intros k.
    pose proof (ibaseO_ext S Ia methods arguments signatures iota0 pi it k hit) as h. fold ib in h.
    change (Sb (ib (AExt pi (scpath (imeth it)) (scpath k))) ((signatures (imeth it) (icont it)).(smsinput) k)).
    rewrite h. apply S.(sstrefl).
Qed.

Lemma bodyCtx_atoms pi ctxT (it: Item methods) a: ctx_atoms (scheme.(MInput) (imeth it) :: Input) (bodyCtx ctxT pi it) a -> apos a = pi \/ ctx_atoms Input ctxT a.
Proof.
  unfold bodyCtx. destruct (scs_dec (declSet Ia) (imeth it)) as [d|nd]; simpl; intros [[k hk]|h].
  - apply AtomIn_tsubstTy in hk as [p hp]. simpl in hp. subst a. left. reflexivity.
  - right. exact h.
  - simpl in hk. subst a. left. reflexivity.
  - right. exact h.
Qed.

Lemma object_case
  (IHb: forall m (c: SCSetContains methods m) pi' ctxT' iota0', OuterCtx pi' (scheme.(MInput) m :: Input) ctxT' -> CtxRel S iota0' (scheme.(MInput) m :: Input) ctxT' (pair_elimination (signatures m c).(smsinput) ctxS) -> SoundConcl S (scheme.(MInput) m :: Input) pi' ctxT' (bodies m c) (signatures m c).(smsresult) iota0')
  : forall pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl S Input pi ctxT (eobject Ia methods bodies) (S.(stinterface) Ia arguments) iota0.
Proof.
  intros pi ctxT iota0 Ho Hr.
  set (ib := ibaseO S Ia methods arguments signatures iota0 pi).
  set (items := scs_items methods).
  assert (HF: ExS (fun F: BPath -> (Atom -> S.(SpaceType)) => forall it: Item methods, In it items -> SoundBody S (scheme.(MInput) (imeth it) :: Input) (pi ++ [PBody (scpath (imeth it))]) (bodyCtx ctxT pi it) (bodies (imeth it) (icont it)) (signatures (imeth it) (icont it)).(smsresult) ib (F (scpath (imeth it))))).
  { apply (exS_choice (fun it: Item methods => scpath (imeth it)) items BPath_eq_dec (fun (it: Item methods) iot => SoundBody S (scheme.(MInput) (imeth it) :: Input) (pi ++ [PBody (scpath (imeth it))]) (bodyCtx ctxT pi it) (bodies (imeth it) (icont it)) (signatures (imeth it) (icont it)).(smsresult) ib iot) ib).
    - intros it it' _ _ e. exact (item_key_inj methods it it' e).
    - intros it hit. exact (IHb (imeth it) (icont it) (pi ++ [PBody (scpath (imeth it))]) (bodyCtx ctxT pi it) ib (bodyCtx_outer pi ctxT it Ho) (bodyCtx_rel pi ctxT iota0 it hit Ho Hr)). }
  destruct HF as [F HF].
  set (chl := map (fun it: Item methods => (pi ++ [PBody (scpath (imeth it))], F (scpath (imeth it)))) items).
  set (io := dispatch S ib chl).
  assert (none: forall a, (forall tok, ~ inside (pi ++ [tok]) a) -> io a = ib a).
  { intros a h. unfold io. apply dispatch_none. intros pc ic hin. subst chl. apply in_map_iff in hin as [it [e _]].
    injection e as e1 e2. subst. apply h. }
  assert (uniq: forall it: Item methods, In it items -> forall a, inside (pi ++ [PBody (scpath (imeth it))]) a -> io a = F (scpath (imeth it)) a).
  { intros it hit a hi. unfold io. eapply dispatch_some; [apply in_map_iff; exists it; split; [reflexivity|exact hit]|exact hi|].
    intros pc' ic' hin hi'. apply in_map_iff in hin as [it' [e _]]. injection e as e1 e2. subst.
    pose proof (inside_sib pi (PBody (scpath (imeth it))) (PBody (scpath (imeth it'))) a hi hi') as h. injection h as h. rewrite h. reflexivity. }
  assert (hlocal: forall a, apos a = pi -> forall tok, ~ inside (pi ++ [tok]) a).
  { intros a h tok. apply not_inside_local. exact h. }
  refine (exS_intro _ io (andS _ _ _ _)).
  - intros a hn. assert (ha: forall tok, ~ inside (pi ++ [tok]) a) by (intros tok hh; apply hn; eapply inside_trans; exact hh).
    rewrite (none a ha). unfold ib. rewrite (ibaseO_out S Ia methods arguments signatures iota0 pi a); [apply eqv_refl|]. intros e. apply hn. apply inside_self. exact e.
  - intros iota' Hag.
    assert (Agr: forall it: Item methods, In it items -> AgreeV S (Qpi (pi ++ [PBody (scpath (imeth it))]) (scheme.(MInput) (imeth it) :: Input) (bodyCtx ctxT pi it)) (F (scpath (imeth it))) iota').
    { intros it hit. pose proof (andL _ _ (HF it hit)) as Ak.
      eapply (child_agree S ib (F (scpath (imeth it))) io iota' (pi ++ [PBody (scpath (imeth it))]) _ (Qpi pi Input ctxT) Ak).
      - intros a hi. rewrite (uniq it hit a hi). apply eqv_refl.
      - intros a hn qa. destruct qa as [qa|qa]; [exfalso; exact (hn qa)|].
        destruct (bodyCtx_atoms pi ctxT it a qa) as [e|q]; [left; apply inside_self; exact e|right; exact q].
      - intros a hn qa. destruct qa as [qa|qa]; [exfalso; exact (hn qa)|].
        assert (hh: forall tok, ~ inside (pi ++ [tok]) a) by (destruct (bodyCtx_atoms pi ctxT it a qa) as [e|q]; [exact (hlocal a e)|exact (ctx_not_inside Input pi ctxT Ho a q)]).
        rewrite (none a hh). apply eqv_refl.
      - intros a hi. left. eapply inside_trans. exact hi.
      - exact Hag. }
    assert (hobj: forall p, eqv S (iota' (AObj pi (scpath p))) (arguments p)).
    { intros p. assert (hi: Qpi pi Input ctxT (AObj pi (scpath p))) by (left; apply inside_self; reflexivity).
      eapply eqv_trans; [apply eqv_sym; exact (Hag _ hi)|].
      rewrite (none (AObj pi (scpath p))); [|intros tok; apply not_inside_local; reflexivity].
      unfold ib. rewrite (ibaseO_obj S Ia methods arguments signatures iota0 pi p). apply eqv_refl. }
    refine (andS _ _ _ _).
    + intros c hc. cbn [gcs] in hc. apply in_app_or in hc as [hc|hc].
      * apply in_flat_map in hc as [d [hd hc]].
        destruct (scs_dec methods (imeth d)) as [p|np]; [destruct hc|].
        simpl in hc. destruct hc as [e|[]]. subst c. simpl.
        exact (np (HSub.(ssbsmethods) (imeth d) (icont d))).
      * apply in_flat_map in hc as [it [hit hc]].
        pose proof (HF it hit) as HFit. pose proof (Agr it hit) as AgrIt. unfold bodyCtx in HFit, AgrIt.
        destruct (scs_dec (declSet Ia) (imeth it)) as [d|nd] eqn:E.
        -- pose proof (andR _ _ HFit iota' AgrIt) as Hm.
           simpl in hc. destruct hc as [e|hc]; [|exact (andL _ _ Hm c hc)].
           subst c. simpl.
           pose proof (HSub.(ssbsmethod) (imeth it) d) as Hs.
           assert (hsub: eqv S (IT iota' (tsubstTy (objA pi Ia) (((hierarchy.(hinterface) Ia).(uisbody).(ubsmethod) (imeth it) d).(umsresult)))) (tsubst (space := S) arguments ((hierarchy.(hinterface) Ia).(uisbody).(ubsmethod) (imeth it) d).(umsresult))).
           { eapply eqv_trans; [apply interp_tsubstTy|]. apply tsubst_eqv. intros p. exact (hobj p). }
           exact (Sub_eqv S _ _ _ _ (S.(ssttrans) _ _ _ (andR _ _ Hm) (ssmsresult Hs)) (eqv_refl S _) (eqv_sym S _ _ hsub)).
        -- pose proof (andR _ _ HFit iota' AgrIt) as Hm.
           simpl in hc. exact (andL _ _ Hm c hc).
    + change (Sb (IT iota' (mkTy Ia (fun p => tvar (AObj pi (scpath p))))) (S.(stinterface) Ia arguments)).
      assert (e: eqv S (IT iota' (mkTy Ia (fun p => tvar (AObj pi (scpath p))))) (S.(stinterface) Ia arguments)).
      { eapply eqv_trans; [apply interp_mkTy|]. apply stinterface_eqv. intros p. exact (hobj p). }
      exact (andL _ _ e).
Qed.
End ObjCase.

Section Final.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.
Context {ss: SSet scheme.(Interface)}.
Variable S: TypeSpace.
Hypothesis Cs: ConsistentTypeSpace S.
Notation Sb := S.(SubSpaceType).
Notation IT := (interp S).

Theorem gen_sound (Input: Sort) (ctxS: SortElimination S.(SpaceType) Input) (e: Expression Input) (t: S.(SpaceType)) (D: CheckExpression S ctxS e t):
  forall pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl S Input pi ctxT e t iota0.
Proof.
  refine (CheckExpression_sind S (fun Input ctxS e t _ => forall pi ctxT iota0, OuterCtx pi Input ctxT -> CtxRel S iota0 Input ctxT ctxS -> SoundConcl S Input pi ctxT e t iota0) _ _ _ _ Input ctxS e t D).
  - intros Input0 ctx0 e0 t0 t0' c IH le pi ctxT iota0 Ho Hr.
    destruct (IH pi ctxT iota0 Ho Hr) as [io [A R]].
    refine (exS_intro _ io (andS _ _ A _)). intros iota' Hag.
    pose proof (R iota' Hag) as [M Sc]. refine (andS _ _ M (S.(ssttrans) _ _ _ Sc le)).
  - intros Input0 ctx0 input pi ctxT iota0 Ho Hr.
    refine (exS_intro _ iota0 (andS _ _ (AgreeV_refl S _ _) _)). intros iota' Hag.
    refine (andS _ _ (fun c (hc: In c (@nil Constr)) => match (hc: False) with end) _). simpl.
    pose proof (CtxRel_apply S iota0 Input0 ctxT ctx0 input Hr) as H0.
    assert (ee: eqv S (IT iota0 (apply_elimination ctxT input)) (IT iota' (apply_elimination ctxT input))).
    { assert (HA: AgreeV S (ctx_atoms Input0 ctxT) iota0 iota') by (eapply AgreeV_mono; [|exact Hag]; intros a ha; right; exact ha).
      exact (interp_ext S iota0 iota' (ctx_atoms Input0 ctxT) HA _ _ (le_n _) (fun a ha => ctx_atoms_apply Input0 ctxT input a ha)). }
    exact (Sub_eqv S _ _ _ _ H0 ee (eqv_refl S _)).
  - intros Input0 ctx0 er m args tr sg CM Dr IHr Dk IHk. exact (invoke_case S Cs Input0 ctx0 er m args tr sg CM IHr IHk).
  - intros Input0 ctx0 Ia methods bodies arguments signatures HSub Hb IHb. exact (object_case S Input0 ctx0 Ia methods bodies arguments signatures HSub IHb).
Qed.
End Final.

(* ---- part F1 ---- *)
Require Import List Lia. Import ListNotations.

Definition falseSS'' {P: SProp} (f: FalseS): P := match f with end.

Section DecComb.
Context {T: Type} {FT: Finite T}.
Variable P: T -> SProp.
Variable d: forall t, DeciderS (P t).

Lemma in_tail (a q: T) l: In q (a :: l) -> a <> q -> In q l.
Proof. intros [e|h] ne; [exfalso; apply ne; exact e|exact h]. Qed.

Fixpoint all_or_fail (l: list T): DeciderS (forall q, In q l -> P q)
:= match l as l0 return DeciderS (forall q, In q l0 -> P q) with
   | nil => sbleftS (fun q h => match (h: False) with end)
   | a :: l' =>
       match d a with
       | sbrightS nf => sbrightS (fun H => nf (H a (or_introl eq_refl)))
       | sbleftS pa =>
           match all_or_fail l' with
           | sbrightS nf' => sbrightS (fun H => nf' (fun q hq => H q (or_intror hq)))
           | sbleftS H' => sbleftS (fun q hq =>
               match dec_eq a q with
               | left e => match e with eq_refl => pa end
               | right ne => H' q (in_tail a q l' hq ne)
               end)
           end
       end
   end.

Definition forall_dec: DeciderS (forall t, P t)
:= match all_or_fail enum_of with
   | sbleftS H => sbleftS (fun t => H t (enum_of_complete t))
   | sbrightS nf => sbrightS (fun all => nf (fun q _ => all q))
   end.
End DecComb.

(* ---- part F2 ---- *)
Require Import Eqdep_dec List Bool. Import ListNotations.

Lemma Sign_eq_dec (a b: Sign): {a = b} + {a <> b}. Proof. decide equality. Defined.

Section X.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.

Lemma uv_inv_iface {Var} (variance: Var -> Sign) I args sign: UserVariance variance (utinterface I args) sign -> forall p, UserVariance variance (args p) (multiply sign ((hierarchy.(hinterface) I).(uisvariance) p)).
Proof.
  intros h. inversion h. apply (inj_pair2_eq_dec _ (fun x y => dec_eq x y)) in H1. subst. assumption.
Qed.

Fixpoint uv_dec {Var: Type} (variance: Var -> Sign) (u: UserType Var) (sign: Sign) {struct u}: DeciderS (UserVariance variance u sign).
Proof.
  destruct u as [v| |Ia args].
  - destruct (Sign_eq_dec (variance v) sign) as [e|ne].
    + exact (sbleftS (match e in _ = s0 return UserVariance variance (utvariable v) s0 with eq_refl => uvvariable (variance := variance) v end)).
    + refine (sbrightS (fun h => _)). inversion h. exact (false_falseS (ne H1)).
  - exact (sbleftS (uvany (variance := variance) sign)).
  - destruct (forall_dec (fun p => UserVariance variance (args p) (multiply sign ((hierarchy.(hinterface) Ia).(uisvariance) p))) (fun p => uv_dec Var variance (args p) _)) as [H|nf].
    + exact (sbleftS (uvinterface (variance := variance) Ia args sign H)).
    + exact (sbrightS (fun h => nf (uv_inv_iface variance Ia args sign h))).
Defined.
End X.

Section Items.
Context {A: Type} `{SA: SubCountable A}.
Variable s: SCSet A.
Variable Q: forall a: A, SCSetContains s a -> SProp.
Variable d: forall it: Item s, DeciderS (Q (imeth it) (icont it)).

Lemma Q_transport (a b: A) (ca: SCSetContains s a) (cb: SCSetContains s b): a = b -> Q a ca -> Q b cb.
Proof. intros e. destruct e. intros h. exact h. Qed.

Fixpoint items_all (l: list (Item s)): DeciderS (forall it, In it l -> Q (imeth it) (icont it))
:= match l as l0 return DeciderS (forall it, In it l0 -> Q (imeth it) (icont it)) with
   | nil => sbleftS (fun q h => match (h: False) with end)
   | a :: l' =>
       match d a with
       | sbrightS nf => sbrightS (fun H => nf (H a (or_introl eq_refl)))
       | sbleftS pa =>
           match items_all l' with
           | sbrightS nf' => sbrightS (fun H => nf' (fun q hq => H q (or_intror hq)))
           | sbleftS H' => sbleftS (fun q hq =>
               match dec_eq (imeth a) (imeth q) with
               | left e => Q_transport (imeth a) (imeth q) (icont a) (icont q) e pa
               | right ne => H' q (match hq with or_introl e => match ne (f_equal imeth e) with end | or_intror h => h end)
               end)
           end
       end
   end.

Lemma item_none (a: A) (c: SCSetContains s a): find (fun it => bp_eqb (scpath (imeth it)) (scpath a)) (scs_items s) = None -> False.
Proof.
  intros e. destruct (scs_items_complete s a c) as [it [hit ea]]. apply find_none with (x := it) in e; [|exact hit].
  unfold bp_eqb in e. rewrite ea in e. destruct (BPath_eq_dec (scpath a) (scpath a)); [discriminate|congruence].
Qed.

Lemma find_item (a: A) (it: Item s): find (fun it => bp_eqb (scpath (imeth it)) (scpath a)) (scs_items s) = Some it -> In it (scs_items s) /\ imeth it = a.
Proof.
  intros e. apply find_some in e as [h1 h2]. split; [exact h1|]. unfold bp_eqb in h2. destruct (BPath_eq_dec (scpath (imeth it)) (scpath a)); [|discriminate]. exact (scpath_inj e).
Qed.

Definition scs_forall_dec: DeciderS (forall a (c: SCSetContains s a), Q a c)
:= match items_all (scs_items s) with
   | sbleftS H => sbleftS (fun a c =>
       (match find (fun it => bp_eqb (scpath (imeth it)) (scpath a)) (scs_items s) as r return find (fun it => bp_eqb (scpath (imeth it)) (scpath a)) (scs_items s) = r -> Q a c with
        | Some it => fun e => Q_transport (imeth it) a (icont it) c (proj2 (find_item a it e)) (H it (proj1 (find_item a it e)))
        | None => fun e => falseSS'' (false_falseS (item_none a c e))
        end) eq_refl)
   | sbrightS nf => sbrightS (fun all => nf (fun it _ => all (imeth it) (icont it)))
   end.
End Items.

(* ---- part F3 ---- *)
Require Import List. Import ListNotations.

Section Hier.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.

Definition mv_dec (I: scheme.(Interface)) (m: scheme.(Method)) (c: SCSetContains (declSet I) m): DeciderS (UserMethodSignatureV ((hierarchy.(hinterface) I).(uisbody).(ubsmethod) m c) (hierarchy.(hinterface) I).(uisvariance)).
Proof.
  set (sg := (hierarchy.(hinterface) I).(uisbody).(ubsmethod) m c).
  destruct (forall_dec (fun k => UserVariance (hierarchy.(hinterface) I).(uisvariance) (sg.(umsinput) k) negative) (fun k => uv_dec _ _ negative)) as [Hin|nin].
  - destruct (uv_dec (hierarchy.(hinterface) I).(uisvariance) sg.(umsresult) positive) as [Hres|nres].
    + exact (sbleftS {| umsinputv := Hin; umsresultv := Hres |}).
    + exact (sbrightS (fun r => nres r.(umsresultv))).
  - exact (sbrightS (fun r => nin r.(umsinputv))).
Defined.

Definition hb_dec (I: scheme.(Interface)): DeciderS (UserBodySignatureV (hierarchy.(hinterface) I).(uisbody) (hierarchy.(hinterface) I).(uisvariance)).
Proof.
  destruct (scs_forall_dec (declSet I) (fun m c => UserMethodSignatureV ((hierarchy.(hinterface) I).(uisbody).(ubsmethod) m c) (hierarchy.(hinterface) I).(uisvariance)) (fun it => mv_dec I (imeth it) (icont it))) as [H|nf].
  - exact (sbleftS {| ubsmethodv := H |}).
  - exact (sbrightS (fun r => nf r.(ubsmethodv))).
Defined.

Definition hi_dec (I: scheme.(Interface)): DeciderS (UserInterfaceSignatureV (hierarchy.(hinterface) I)).
Proof.
  destruct (hb_dec I) as [H|nf].
  - exact (sbleftS {| uisbodyv := H |}).
  - exact (sbrightS (fun r => nf r.(uisbodyv))).
Defined.

Definition hierarchyv_dec: DeciderS HierarchyV.
Proof.
  destruct (forall_dec (fun I => UserInterfaceSignatureV (hierarchy.(hinterface) I)) hi_dec) as [H|nf].
  - exact (sbleftS {| hinterfacev := H |}).
  - exact (sbrightS (fun r => nf r.(hinterfacev))).
Defined.
End Hier.

(* ---- part G1 ---- *)
Require Import List Lia Bool. Import ListNotations.

Definition is_fail (c: Constr): bool := match c with CFail => true | _ => false end.
Definition seed_of (cs: list Constr): list (Ty * Ty) := flat_map (fun c => match c with CSub t t' => [(t, t')] | _ => nil end) cs.
Definition conds_of (cs: list Constr): list Cond := flat_map (fun c => match c with CInv k => [k] | _ => nil end) cs.

Section Final2.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.
Context {ss: SSet scheme.(Interface)}.

Definition prog_cs (p: Program): list Constr
:= gcs [] (nil_elimination (T' := Ty)) p.(pexpression) ++ [CSub (gty [] (nil_elimination (T' := Ty)) p.(pexpression)) (tsubstTy emptye p.(ptype))].

Lemma accept_ok (p: Program) (hv: HierarchyV) (nf1: existsb is_fail (prog_cs p) = false) (nf2: ~ In FFail (SatRes (seed_of (prog_cs p)) (conds_of (prog_cs p)))): ProgramV p.
Proof.
  set (cs := prog_cs p) in *.
  destruct (alg_laws (seed_of cs) (conds_of cs) nf2) as [Lw [Hseed Hconds]].
  set (R := SatRes (seed_of cs) (conds_of cs)) in *.
  assert (HG: GOK R cs).
  { intros c hc. destruct c as [t t'|k|].
    - simpl. apply (Hseed (t, t')). unfold seed_of. apply in_flat_map. exists (CSub t t'). split; [exact hc|left; reflexivity].
    - simpl. apply Hconds. unfold conds_of. apply in_flat_map. exists (CInv k). split; [exact hc|left; reflexivity].
    - exfalso. assert (existsb is_fail cs = true) by (apply existsb_exists; exists CFail; split; [exact hc|reflexivity]). congruence. }
  assert (HG1: GOK R (gcs [] (nil_elimination (T' := Ty)) p.(pexpression))).
  { eapply GOK_sub; [|exact HG]. intros c hc. unfold cs, prog_cs. apply in_or_app. left. exact hc. }
  pose proof (gen_complete R Lw _ p.(pexpression) [] (nil_elimination (T' := Ty)) HG1) as D.
  assert (hfin: Closed (fE R) (fLB R) (fUB R) (gty [] (nil_elimination (T' := Ty)) p.(pexpression)) (tsubstTy emptye p.(ptype))).
  { assert (hmem: In (CSub (gty [] (nil_elimination (T' := Ty)) p.(pexpression)) (tsubstTy emptye p.(ptype))) cs) by (unfold cs, prog_cs; apply in_or_app; right; left; reflexivity).
    exact (HG _ hmem). }
  refine {| phierarchyv := hv; pexpressionv := _ |}.
  refine (@ex_introSSS TypeSpace _ _ (PSpace (fE R) (fLB R) (fUB R) Lw) (PSpace_consistent (fE R) (fLB R) (fUB R) Lw) _).
  exact (@cesub (PSpace (fE R) (fLB R) (fUB R) Lw) _ _ _ _ _ D (Cl_LeS R _ _ hfin)).
Qed.
End Final2.

(* ---- part G2 ---- *)
Require Import List Lia Bool. Import ListNotations.

Section Final3.
Context {Interface_Finite: Finite scheme.(Interface)}.
Context {IParameter_Finite: forall I: scheme.(Interface), Finite (scheme.(IParameter) I)}.
Context {MInput_Finite: forall m: scheme.(Method), Finite (scheme.(MInput) m)}.
Context {ss: SSet scheme.(Interface)}.

Lemma sat_valid (S: TypeSpace) (Cs: ConsistentTypeSpace S) (iota: Atom -> S.(SpaceType)) (seed: list (Ty * Ty)) (conds: list Cond)
  (Hseed: forall p, In p seed -> S.(SubSpaceType) (interp S iota (fst p)) (interp S iota (snd p)))
  (Hconds: forall c, In c conds -> CondModel S iota c):
  forall f, In f (SatRes seed conds) -> Holds S iota f.
Proof.
  intros f hf. unfold SatRes in hf.
  refine (satg_invS mem (new_facts seed conds) (Holds S iota) _ (Datatypes.S (length (Uni seed conds))) nil _ f hf).
  - intros l H x hx. exact (sat_step_valid S iota Cs seed conds Hseed Hconds l H x hx).
  - intros x [].
Qed.

Lemma reject_gen (p: Program) (Q: SProp)
  (k: forall (S: TypeSpace) (Cs: ConsistentTypeSpace S) (iota: Atom -> S.(SpaceType)), ModelC S iota (prog_cs p) -> Q): ProgramV p -> Q.
Proof.
  intros pv. destruct pv.(pexpressionv) as [S Cs D].
  pose proof (gen_sound S Cs _ nil_elimination p.(pexpression) _ D [] nil_elimination (fun _ => S.(stany)) (fun a ha => match (ha: False) with end) trueS) as H.
  destruct H as [io [A R]]. pose proof (R io (AgreeV_refl S _ _)) as [M Sc].
  refine (k S Cs io _). intros c hc. unfold prog_cs in hc. apply in_app_or in hc as [hc|hc].
  - exact (M c hc).
  - destruct hc as [e|[]]. subst c. simpl.
    assert (ee: eqv S (interp S io (tsubstTy emptye p.(ptype))) (tsubst (space := S) emptye p.(ptype))).
    { eapply eqv_trans; [apply interp_tsubstTy|]. apply tsubst_eqv. intros v. exact (match (v: empty) with end). }
    exact (Sub_eqv S _ _ _ _ Sc (eqv_refl S _) (eqv_sym S _ _ ee)).
Qed.

Lemma reject_fail (p: Program): ProgramV p -> existsb is_fail (prog_cs p) = true -> FalseS.
Proof.
  intros pv e. refine (reject_gen p FalseS _ pv). intros S Cs io M.
  apply existsb_exists in e as [c [hc e]]. destruct c; try discriminate. exact (M _ hc).
Qed.

Lemma reject_ffail (p: Program): ProgramV p -> In FFail (SatRes (seed_of (prog_cs p)) (conds_of (prog_cs p))) -> FalseS.
Proof.
  intros pv e. refine (reject_gen p FalseS _ pv). intros S Cs io M.
  assert (Hseed: forall q, In q (seed_of (prog_cs p)) -> S.(SubSpaceType) (interp S io (fst q)) (interp S io (snd q))).
  { intros q hq. unfold seed_of in hq. apply in_flat_map in hq as [c [hc hq]]. destruct c as [t t'|k|]; simpl in hq; try (destruct hq; fail).
    destruct hq as [e1|[]]. subst q. exact (M _ hc). }
  assert (Hconds: forall c, In c (conds_of (prog_cs p)) -> CondModel S io c).
  { intros c hc. unfold conds_of in hc. apply in_flat_map in hc as [c0 [hc0 hc]]. destruct c0 as [t t'|k|]; simpl in hc; try (destruct hc; fail).
    destruct hc as [e1|[]]. subst c. exact (M _ hc0). }
  exact (sat_valid S Cs io _ _ Hseed Hconds FFail e).
Qed.
End Final3.

(* ---- part G3 ---- *)
Require Import List Lia Bool. Import ListNotations.

Theorem programv_decider
      {Interface_Finite: Finite scheme.(Interface)}
      {IParameter_Finite: forall interface: scheme.(Interface), Finite (scheme.(IParameter) interface)}
      {MInput_Finite: forall method: scheme.(Method), Finite (scheme.(MInput) method)}
      (program: Program)
    : DeciderS (ProgramV program).
Proof.
  destruct hierarchyv_dec as [hv|nh].
  - destruct (existsb is_fail (prog_cs program)) eqn:ef.
    + exact (sbrightS (fun pv => reject_fail program pv ef)).
    + destruct (mem FFail (SatRes (seed_of (prog_cs program)) (conds_of (prog_cs program)))) eqn:em.
      * exact (sbrightS (fun pv => reject_ffail program pv (proj1 (mem_iff _ _) em))).
      * refine (sbleftS (accept_ok program hv ef _)). intros h. apply mem_iff in h. rewrite em in h. discriminate.
  - exact (sbrightS (fun pv => nh pv.(phierarchyv))).
Qed.
