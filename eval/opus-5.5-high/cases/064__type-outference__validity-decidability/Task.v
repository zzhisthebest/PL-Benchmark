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


(* ===== Helper development for programv_decider ===== *)

From Stdlib Require Import Bool Eqdep_dec PeanoNat Lia.
Import ListNotations.


(* ===== Generic helpers ===== *)

Inductive SqS (P: Prop): SProp := sqS (p: P).
Arguments sqS {_} _.

Inductive andS (A B: SProp): SProp := conjS (a: A) (b: B).
Arguments conjS {_ _} _ _.

Inductive exS {T: Type} (P: T -> SProp): SProp := exS_intro (t: T) (p: P t).
Arguments exS_intro {_} _ _ _.

Definition IsTS (b: bool): SProp := if b then TrueS else FalseS.

Record SigS {A: Type} {P: A -> SProp}: Type := sexist { sval: A; sprop: P sval }.
Arguments SigS {_} _.
Arguments sexist {_ _} _ _.

Lemma SigS_eq {A} {P: A -> SProp} (s s': SigS P): sval s = sval s' -> s = s'.
Proof. destruct s, s'; simpl; intro e; subst; reflexivity. Qed.

Record Fin (T: Type): Type := mkFin
{ fdec: forall t t': T, {t = t'} + {t <> t'};
  fenum: list T;
  fcomp: forall t, In t fenum }.
Arguments fdec {_} _ _ _.
Arguments fenum {_} _.
Arguments fcomp {_} _ _.
Arguments mkFin {_} _ _ _.

Definition fin_unit: Fin unit.
Proof. refine (mkFin _ [tt] _). - decide equality. - intros []; simpl; auto. Defined.

Definition fin_Empty: Fin Empty.
Proof. refine (mkFin _ [] _). - intros []. - intros []. Defined.

Definition fin_sum {A B} (FA: Fin A) (FB: Fin B): Fin (A + B).
Proof.
  refine (mkFin _ (map inl (fenum FA) ++ map inr (fenum FB)) _).
  - intros [a|b] [a'|b']; try (right; discriminate).
    + destruct (fdec FA a a'); [left; congruence | right; congruence].
    + destruct (fdec FB b b'); [left; congruence | right; congruence].
  - intros [a|b]; apply in_or_app; [left|right]; apply in_map; apply fcomp.
Defined.

Definition fin_sigT {A} {B: A -> Type} (FA: Fin A) (FB: forall a, Fin (B a)): Fin (sigT B).
Proof.
  refine (mkFin _ (flat_map (fun a => map (existT B a) (fenum (FB a))) (fenum FA)) _).
  - intros [a b] [a' b']. destruct (fdec FA a a') as [e|ne].
    + subst a'. destruct (fdec (FB a) b b') as [e|ne].
      * left; subst; reflexivity.
      * right; intro h. apply ne. apply (inj_pair2_eq_dec _ (fdec FA)) in h. exact h.
    + right; intro h; inversion h; auto.
  - intros [a b]. apply in_flat_map. exists a. split; [apply fcomp|]. apply in_map, fcomp.
Defined.

Definition fin_option {A} (FA: Fin A): Fin (option A).
Proof.
  refine (mkFin _ (None :: map Some (fenum FA)) _).
  - intros [a|] [a'|]; try (right; discriminate); [|left; reflexivity].
    destruct (fdec FA a a'); [left; congruence | right; congruence].
  - intros [a|]; simpl; auto. right; apply in_map, fcomp.
Defined.

Definition fin_SigS {A} {P: A -> SProp} (FA: Fin A) (d: forall a, DeciderS (P a)): Fin (SigS P).
Proof.
  refine (mkFin _ (flat_map (fun a => match d a with sbleftS p => [sexist a p] | sbrightS _ => [] end) (fenum FA)) _).
  - intros s s'. destruct (fdec FA (sval s) (sval s')) as [e|ne].
    + left; apply SigS_eq; exact e.
    + right; intro h; subst; auto.
  - intros [a p]. apply in_flat_map. exists a. split; [apply fcomp|].
    destruct (d a) as [p'|np]; [left; reflexivity|]. destruct (np p).
Defined.

(* SProp/eq helpers *)

Definition eqS_to_eq {T} (dec: forall t t': T, {t = t'} + {t <> t'}) {t t': T} (e: eqS t t'): t = t'
:= match dec t t' with
   | left q => q
   | right ne => falseSe ((match e in eqS _ u return (t = u -> False) -> FalseS with
                            | eqS_refl _ => fun k => false_falseS (k eq_refl) end) ne)
   end.

Lemma convert_refl {A} `{SSet A} (dec: forall t t': A, {t = t'} + {t <> t'}) {a: A} (e: eqS a a) (B: A -> Type) (b: B a): convert e B b = b.
Proof.
  unfold convert. generalize (eqS_eq e). intro q.
  rewrite (UIP_dec dec q eq_refl). reflexivity.
Qed.

(* finite forall squash *)
Lemma sq_forall {A} (FA: Fin A) (P: A -> Prop): (forall a, SqS (P a)) -> SqS (forall a, P a).
Proof.
  intro H.
  assert (G: forall l, SqS (forall a, In a l -> P a)).
  { induction l as [|a0 l IH].
    - apply sqS. intros a [].
    - destruct (H a0) as [p0]. destruct IH as [f]. apply sqS.
      intros a [e|i]; [subst; exact p0 | auto]. }
  destruct (G (fenum FA)) as [f]. apply sqS. intro a. apply f, fcomp.
Qed.

(* finite choice in SProp *)
Lemma fchoice {A} (FA: Fin A) {B: A -> Type} (dflt: forall a, B a) (P: forall a, B a -> SProp)
  : (forall a, exS (P a)) -> exS (fun f: forall a, B a => forall a, P a (f a)).
Proof.
  intro H.
  assert (G: forall l, exS (fun f: forall a, B a => forall a, In a l -> P a (f a))).
  { induction l as [|a0 l IH].
    - apply (exS_intro _ dflt). intros a [].
    - destruct IH as [f Hf]. destruct (H a0) as [b0 Hb0].
      apply (exS_intro _ (fun a => match fdec FA a0 a with left e => eq_rect a0 B b0 a e | right _ => f a end)).
      intros a Ia. destruct (fdec FA a0 a) as [e|ne].
      + clear Ia. destruct e. exact Hb0.
      + destruct Ia as [e|Ia]; [destruct (ne e)|]. apply Hf, Ia. }
  destruct (G (fenum FA)) as [f Hf]. apply (exS_intro _ f). intro a. apply Hf, fcomp.
Qed.

(* finite forall decision *)
Definition dec_forall {A} (FA: Fin A) (Q: A -> SProp) (d: forall a, DeciderS (Q a)): DeciderS (forall a, Q a).
Proof.
  assert (G: forall l, SumBoolS (forall a, In a l -> Q a) ((forall a, In a l -> Q a) -> FalseS)).
  { induction l as [|a0 l IH].
    - left. intros a [].
    - destruct (d a0) as [q0|nq0].
      + destruct IH as [f|n].
        * left. intros a [e|i]; [subst; exact q0| auto].
        * right. intro f. apply n. intros a i. apply f. right; exact i.
      + right. intro f. apply nq0, f. left; reflexivity. }
  destruct (G (fenum FA)) as [f|n].
  - left. intro a. apply f, fcomp.
  - right. intro f. apply n. intros a _. apply f.
Defined.

(* Finite instances from the library classes *)

Fixpoint tpaths (t: BTrunk): list (SigS (BTContains t))
:= match t as t return list (SigS (BTContains t)) with
   | bleaf => []
   | bbranch h f s =>
       (match h as h return list (SigS (BTContains (bbranch h f s))) with
        | oabsent => []
        | opresent => [sexist (P := BTContains (bbranch opresent f s)) bend trueS]
        end)
       ++ map (fun x => sexist (P := BTContains (bbranch h f s)) (bfirst (sval x)) (sprop x)) (tpaths f)
       ++ map (fun x => sexist (P := BTContains (bbranch h f s)) (bsecond (sval x)) (sprop x)) (tpaths s)
   end.

Lemma tpaths_complete (t: BTrunk) (p: BPath) (c: BTContains t p): In p (map sval (tpaths t)).
Proof.
  revert p c. induction t as [|h f IHf s IHs]; intros p c; [destruct c|].
  destruct p as [|p|p]; simpl in *.
  - destruct h; [destruct c|]. simpl; auto.
  - rewrite !map_app. apply in_or_app; right. apply in_or_app; left.
    rewrite map_map. simpl. specialize (IHf p c). apply (in_map bfirst) in IHf.
    rewrite map_map in IHf. exact IHf.
  - rewrite !map_app. apply in_or_app; right. apply in_or_app; right.
    rewrite map_map. simpl. specialize (IHs p c). apply (in_map bsecond) in IHs.
    rewrite map_map in IHs. exact IHs.
Qed.

Definition sc_dec {T} `{SubCountable T}: forall t t': T, {t = t'} + {t <> t'}
:= fun t t' => match dec_eq (DecEq := SubCountable_DecEq T) t t' with left e => left e | right n => right n end.

Definition fin_Finite (T: Type) `{Finite T}: Fin T.
Proof.
  refine (mkFin sc_dec (map (fun x => fpath T (sval x) (sprop x)) (tpaths (sftrunk T))) _).
  intro t. pose proof (tpaths_complete _ _ (sfcontains t)) as I.
  apply in_map_iff in I. destruct I as [x [ex Ix]].
  apply in_map_iff. exists x. split; [|exact Ix].
  apply scpath_inj. pose proof (fpath_eqS (sval x) (sprop x)) as E.
  apply (eqS_to_eq BPath_eq_dec) in E. rewrite <- E. exact ex.
Qed.

(* SCSet keys and membership decision *)

Fixpoint btkeys {K} {V: K -> Type} {P: BPath -> K -> SProp} (t: BTree K V P): list K
:= match t with
   | bempty => []
   | bnode h f s => optione [] (fun e => [bekey e]) h ++ btkeys f ++ btkeys s
   end.

Lemma btkeys_complete {K} {V: K -> Type}: forall {P: BPath -> K -> SProp} (t: BTree K V P) path (c: BContainsPath t path) (k: K),
  (forall k', P path k' -> k' = k) -> In k (btkeys t).
Proof.
  intros P t. induction t as [P|P h f IHf s IHs]; intros path c k Hk; [destruct c|].
  destruct path as [|path|path]; simpl in *.
  - destruct h as [e|]; [|destruct c]. simpl. left. apply Hk, (bekeyP e).
  - apply in_or_app; right; apply in_or_app; left. apply (IHf path c k Hk).
  - apply in_or_app; right; apply in_or_app; right. apply (IHs path c k Hk).
Qed.

Fixpoint btcontainsb {K} {V: K -> Type} {P: BPath -> K -> SProp} (t: BTree K V P): BPath -> bool
:= match t with
   | bempty => fun _ => false
   | bnode h f s => fun path => match path with
                                | bend => match h with Some _ => true | None => false end
                                | bfirst path => btcontainsb f path
                                | bsecond path => btcontainsb s path
                                end
   end.

Lemma btcontainsb_spec {K} {V: K -> Type}: forall {P: BPath -> K -> SProp} (t: BTree K V P) path,
  SumBoolS (BContainsPath t path) (BContainsPath t path -> FalseS).
Proof.
  intros P t. induction t as [P|P h f IHf s IHs]; intro path.
  - right; intro c; exact c.
  - destruct path as [|path|path]; simpl.
    + destruct h; simpl; [left; exact trueS| right; intro c; exact c].
    + apply IHf.
    + apply IHs.
Defined.

Definition sccontains_dec {A} `{SubCountable A} (s: SCSet A) (a: A): DeciderS (SCSetContains s a)
:= btcontainsb_spec s (scpath a).

Definition fin_SCSet {A} `{SubCountable A} (s: SCSet A): Fin (SigS (SCSetContains s)).
Proof.
  refine (mkFin _ (flat_map (fun a => match sccontains_dec s a with sbleftS p => [sexist a p] | sbrightS _ => [] end) (btkeys s)) _).
  - intros x y. destruct (sc_dec (sval x) (sval y)) as [e|ne].
    + left; apply SigS_eq; exact e.
    + right; intro h; subst; auto.
  - intros [a p]. apply in_flat_map. exists a. split.
    + apply (btkeys_complete s (scpath a) p a). intros k' e.
      apply scpath_inj. exact (eqS_to_eq BPath_eq_dec e).
    + simpl. destruct (sccontains_dec s a) as [p'|np]; [left; reflexivity|]. destruct (np p).
Defined.


Definition varI (I: scheme.(Interface)) (p: scheme.(IParameter) I): Sign
:= (hierarchy.(hinterface) I).(uisvariance) p.

Definition sel {T} (s: Sign) (x y: T): T := match s with positive => x | negative => y end.

Section Engine.

Context (IF: Fin scheme.(Interface)) (PF: forall I, Fin (scheme.(IParameter) I)).
Context {V: Type} (FV: Fin V).

Inductive Shape: Type
:= shopaque
 | shany
 | shiface (I: scheme.(Interface)) (zs: scheme.(IParameter) I -> V).

Context (sh: V -> Shape).

Definition Guard: Type := (V * option scheme.(Interface) * (list (V * V) * list V))%type.

Context (base: list (V * V)) (baseU: list V) (guards: list Guard).

Definition eqbV (x y: V): bool := if fdec FV x y then true else false.
Definition memb (l: list (V * V)) (x y: V): bool := existsb (fun ab => eqbV (fst ab) x && eqbV (snd ab) y) l.
Definition membU (l: list V) (x: V): bool := existsb (eqbV x) l.

Definition decI (I J: scheme.(Interface)): bool := if fdec IF I J then true else false.

Definition kindb (k: option scheme.(Interface)) (s: Shape): bool
:= match k, s with
   | None, shany => true
   | Some J, shiface I0 _ => decI I0 J
   | _, _ => false
   end.

Definition nonopaque (s: Shape): bool := match s with shopaque => false | _ => true end.
Definition isany (s: Shape): bool := match s with shany => true | _ => false end.

Definition compatb (s s': Shape): bool
:= match s, s' with
   | shiface I0 _, shiface J _ => decI I0 J
   | shany, shiface _ _ => false
   | _, _ => true
   end.

Definition align (s s': Shape): option (list (Sign * V * V))
:= match s, s' with
   | shiface I0 zs, shiface J zs' =>
       match fdec IF I0 J with
       | left e => Some (map (fun p => (varI I0 p, zs p, zs' (eq_rect I0 scheme.(IParameter) p J e))) (fenum (PF I0)))
       | right _ => None
       end
   | _, _ => None
   end.

Definition Rel: Type := V -> V -> bool.

Definition active (R: Rel) (g: V) (k: option scheme.(Interface)): bool
:= existsb (fun z => R z g && kindb k (sh z)) (fenum FV).

Definition signedb (R: Rel) (sab: Sign * V * V): bool
:= match sab with (s, a, b) => match s with positive => R a b | negative => R b a end end.

Definition hitb (x y: V) (sab: Sign * V * V): bool
:= match sab with (s, a, b) => match s with positive => eqbV a x && eqbV b y | negative => eqbV b x && eqbV a y end end.

Definition decompb (R: Rel) (x y: V): bool
:= existsb (fun z => existsb (fun z' => R z z' && match align (sh z) (sh z') with Some l => existsb (hitb x y) l | None => false end) (fenum FV)) (fenum FV).

Definition compb (R: Rel) (x y: V): bool
:= match align (sh x) (sh y) with Some l => forallb (signedb R) l | None => false end.

Definition gpairs (g: Guard): list (V * V) := fst (snd g).
Definition gunr (g: Guard): list V := snd (snd g).
Definition gnode (g: Guard): V := fst (fst g).
Definition gkind (g: Guard): option scheme.(Interface) := snd (fst g).

Definition stepR (R: Rel) (x y: V): bool
:= R x y || eqbV x y || memb base x y
   || existsb (fun z => R x z && R z y) (fenum FV)
   || decompb R x y || compb R x y
   || (nonopaque (sh x) && isany (sh y))
   || existsb (fun g => active R (gnode g) (gkind g) && memb (gpairs g) x y) guards.

Definition stepU (R: Rel) (U: V -> bool) (x: V): bool
:= U x || membU baseU x
   || existsb (fun y => R x y && U y) (fenum FV)
   || existsb (fun g => active R (gnode g) (gkind g) && membU (gunr g) x) guards.

Definition State: Type := (Rel * (V -> bool))%type.

Definition step (s: State): State := (stepR (fst s), stepU (fst s) (snd s)).

Definition stableb (s: State): bool
:= forallb (fun x => forallb (fun y => Bool.eqb (stepR (fst s) x y) (fst s x y)) (fenum FV)) (fenum FV)
   && forallb (fun x => Bool.eqb (stepU (fst s) (snd s) x) (snd s x)) (fenum FV).

Definition cnt (s: State): nat
:= length (filter (fun xy => fst s (fst xy) (snd xy)) (list_prod (fenum FV) (fenum FV)))
   + length (filter (snd s) (fenum FV)).

Fixpoint search (n: nat) (s: State): State
:= if stableb s then s else match n with O => s | S n => search n (step s) end.

Definition s0: State := (fun _ _ => false, fun _ => false).

Definition bound: nat := S (length (list_prod (fenum FV) (fenum FV)) + length (fenum FV)).

Definition final: State := search bound s0.

Definition consistentb (s: State): bool
:= forallb (fun x => forallb (fun y => negb (fst s x y) || compatb (sh x) (sh y)) (fenum FV)) (fenum FV)
   && forallb (fun x => negb (snd s x) || negb (nonopaque (sh x))) (fenum FV).

(* ---- counting ---- *)

Lemma forallb_false_iff {A} (f: A -> bool) (l: list A): forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  induction l as [|a l IH]; simpl; [discriminate|]. intro H.
  destruct (f a) eqn:E; simpl in H; [destruct (IH H) as [x [I F]]; eauto| eauto].
Qed.

Lemma filter_le {A} (f g: A -> bool) (l: list A): (forall a, In a l -> f a = true -> g a = true) -> length (filter f l) <= length (filter g l).
Proof.
  induction l as [|a l IH]; simpl; intros H; [lia|].
  destruct (f a) eqn:Ef.
  - rewrite (H a (or_introl eq_refl) Ef). simpl. apply le_n_S, IH. intros; apply H; auto.
  - destruct (g a); simpl; [apply le_S|]; apply IH; intros; apply H; auto.
Qed.

Lemma filter_lt {A} (f g: A -> bool) (l: list A): (forall a, In a l -> f a = true -> g a = true) -> (exists a, In a l /\ f a = false /\ g a = true) -> length (filter f l) < length (filter g l).
Proof.
  induction l as [|a l IH]; simpl; intros H [b [Ib [Fb Gb]]]; [destruct Ib|].
  destruct Ib as [e|Ib].
  - subst b. rewrite Fb, Gb. simpl. apply Nat.lt_succ_r, filter_le. intros; apply H; auto.
  - destruct (f a) eqn:Ef.
    + rewrite (H a (or_introl eq_refl) Ef). simpl. apply le_n_S, IH; [intros; apply H; auto| exists b; auto].
    + destruct (g a); simpl; [apply Nat.lt_lt_succ_r|]; apply IH; try (intros; apply H; auto); exists b; auto.
Qed.

Lemma filter_length_le {A} (f: A -> bool) l: length (filter f l) <= length l.
Proof. induction l; simpl; [lia|]. destruct (f a); simpl; lia. Qed.

Lemma stepR_mono R x y: R x y = true -> stepR R x y = true.
Proof. intro H. unfold stepR. rewrite H. reflexivity. Qed.

Lemma stepU_mono R U x: U x = true -> stepU R U x = true.
Proof. intro H. unfold stepU. rewrite H. reflexivity. Qed.

Lemma step_cnt s: stableb s = false -> cnt s < cnt (step s).
Proof.
  destruct s as [R U]. unfold stableb, cnt, step; simpl. intro H.
  apply andb_false_iff in H. destruct H as [H|H].
  - apply Nat.add_lt_le_mono.
    + apply filter_lt.
      * intros [x y] _; simpl; apply stepR_mono.
      * apply forallb_false_iff in H. destruct H as [x [Ix H]].
        apply forallb_false_iff in H. destruct H as [y [Iy H]].
        exists (x, y). split; [apply in_prod; auto|]. simpl.
        destruct (R x y) eqn:E; [rewrite stepR_mono in H; auto; discriminate|].
        destruct (stepR R x y); [auto|discriminate].
    + apply filter_le. intros x _; apply stepU_mono.
  - apply Nat.add_le_lt_mono.
    + apply filter_le. intros [x y] _; simpl; apply stepR_mono.
    + apply filter_lt; [intros x _; apply stepU_mono|].
      apply forallb_false_iff in H. destruct H as [x [Ix H]]. exists x. split; [auto|].
      destruct (U x) eqn:E; [rewrite stepU_mono in H; auto; discriminate|].
      destruct (stepU R U x); [auto|discriminate].
Qed.

Lemma cnt_bound s: cnt s < bound.
Proof.
  unfold cnt, bound. pose proof (filter_length_le (fun xy => fst s (fst xy) (snd xy)) (list_prod (fenum FV) (fenum FV))).
  pose proof (filter_length_le (snd s) (fenum FV)). lia.
Qed.

Lemma search_spec n s: stableb (search n s) = true \/ n + cnt s <= cnt (search n s).
Proof.
  revert s. induction n as [|n IH]; intro s; simpl; destruct (stableb s) eqn:E; auto.
  destruct (IH (step s)) as [H|H]; [auto|]. right. pose proof (step_cnt s E). lia.
Qed.

Lemma final_stable: stableb final = true.
Proof.
  unfold final. destruct (search_spec bound s0) as [H|H]; [exact H|].
  pose proof (cnt_bound (search bound s0)). lia.
Qed.

Lemma search_iter (P: State -> Prop): P s0 -> (forall s, P s -> P (step s)) -> P final.
Proof.
  intros H0 HS. unfold final. generalize s0 H0. induction bound as [|n IH]; intros s Hs; simpl; destruct (stableb s); auto.
Qed.

Lemma search_iterS (P: State -> SProp): P s0 -> (forall s, P s -> P (step s)) -> P final.
Proof.
  intros H0 HS. unfold final. generalize s0 H0. induction bound as [|n IH]; intros s Hs; simpl; destruct (stableb s); auto.
Qed.

(* ---- basic boolean lemmas ---- *)

Lemma eqbV_true x y: eqbV x y = true -> x = y.
Proof. unfold eqbV. destruct (fdec FV x y); congruence. Qed.

Lemma eqbV_refl x: eqbV x x = true.
Proof. unfold eqbV. destruct (fdec FV x x); congruence. Qed.

Lemma memb_true l x y: memb l x y = true -> In (x, y) l.
Proof.
  unfold memb. intro H. apply existsb_exists in H. destruct H as [[a b] [I H]].
  simpl in H. apply andb_true_iff in H. destruct H as [H1 H2].
  apply eqbV_true in H1, H2. subst. exact I.
Qed.

Lemma memb_in l x y: In (x, y) l -> memb l x y = true.
Proof.
  intro I. unfold memb. apply existsb_exists. exists (x, y). split; [exact I|]. simpl. rewrite !eqbV_refl. reflexivity.
Qed.

Lemma membU_true l x: membU l x = true -> In x l.
Proof.
  unfold membU. intro H. apply existsb_exists in H. destruct H as [a [I H]].
  apply eqbV_true in H. subst. exact I.
Qed.

Lemma membU_in l x: In x l -> membU l x = true.
Proof. intro I. unfold membU. apply existsb_exists. exists x. split; [exact I| apply eqbV_refl]. Qed.

Lemma decI_true I J: decI I J = true -> I = J.
Proof. unfold decI. destruct (fdec IF I J); congruence. Qed.

Lemma decI_refl I: decI I I = true.
Proof. unfold decI. destruct (fdec IF I I); congruence. Qed.

Lemma align_some s s' l: align s s' = Some l ->
  exists I zs zs', s = shiface I zs /\ s' = shiface I zs' /\ l = map (fun p => (varI I p, zs p, zs' p)) (fenum (PF I)).
Proof.
  destruct s as [| |I zs]; destruct s' as [| |J zs']; simpl; try discriminate.
  destruct (fdec IF I J) as [e|]; [|discriminate]. subst J. simpl. intro E. inversion E. eauto 10.
Qed.

Lemma align_iface I zs zs': align (shiface I zs) (shiface I zs') = Some (map (fun p => (varI I p, zs p, zs' p)) (fenum (PF I))).
Proof.
  simpl. destruct (fdec IF I I) as [e|n]; [|congruence].
  rewrite (UIP_dec (fdec IF) e eq_refl). reflexivity.
Qed.

(* ---- properties of a closed, consistent state ---- *)

Record Closed (R: Rel) (U: V -> bool): Prop :=
{ cl_refl: forall x, R x x = true;
  cl_trans: forall x y z, R x y = true -> R y z = true -> R x z = true;
  cl_base: forall x y, In (x, y) base -> R x y = true;
  cl_decomp: forall z z' I zs zs', R z z' = true -> sh z = shiface I zs -> sh z' = shiface I zs' ->
      forall p, R (sel (varI I p) (zs p) (zs' p)) (sel (varI I p) (zs' p) (zs p)) = true;
  cl_comp: forall z z' I zs zs', sh z = shiface I zs -> sh z' = shiface I zs' ->
      (forall p, R (sel (varI I p) (zs p) (zs' p)) (sel (varI I p) (zs' p) (zs p)) = true) -> R z z' = true;
  cl_any: forall x y, nonopaque (sh x) = true -> sh y = shany -> R x y = true;
  cl_gpairs: forall g, In g guards -> active R (gnode g) (gkind g) = true -> forall x y, In (x, y) (gpairs g) -> R x y = true;
  cl_baseU: forall x, In x baseU -> U x = true;
  cl_down: forall x y, R x y = true -> U y = true -> U x = true;
  cl_gunr: forall g, In g guards -> active R (gnode g) (gkind g) = true -> forall x, In x (gunr g) -> U x = true;
  cl_compat: forall x y, R x y = true -> compatb (sh x) (sh y) = true;
  cl_unr: forall x, U x = true -> nonopaque (sh x) = false;
}.

Lemma final_closed: consistentb final = true -> Closed (fst final) (snd final).
Proof.
  intro C. pose proof final_stable as S. destruct final as [R U]. simpl.
  unfold stableb in S; simpl in S. apply andb_true_iff in S. destruct S as [SR SU].
  assert (ER: forall x y, stepR R x y = R x y).
  { intros x y. rewrite forallb_forall in SR. specialize (SR x (fcomp FV x)).
    rewrite forallb_forall in SR. specialize (SR y (fcomp FV y)). apply eqb_prop in SR. exact SR. }
  assert (EU: forall x, stepU R U x = U x).
  { intros x. rewrite forallb_forall in SU. specialize (SU x (fcomp FV x)). apply eqb_prop in SU. exact SU. }
  unfold consistentb in C; simpl in C. apply andb_true_iff in C. destruct C as [CR CU].
  assert (HR: forall x y, (stepR R x y = true) -> R x y = true) by (intros; rewrite <- ER; auto).
  assert (HU: forall x, (stepU R U x = true) -> U x = true) by (intros; rewrite <- EU; auto).
  constructor.
  - intro x. apply HR. unfold stepR. rewrite eqbV_refl. rewrite !orb_true_r. reflexivity.
  - intros x y z H1 H2. apply HR. unfold stepR.
    assert (E: existsb (fun w => R x w && R w z) (fenum FV) = true).
    { apply existsb_exists. exists y. split; [apply fcomp| rewrite H1, H2; reflexivity]. }
    rewrite E. rewrite !orb_true_r. reflexivity.
  - intros x y I. apply HR. unfold stepR. rewrite (memb_in _ _ _ I). rewrite !orb_true_r. reflexivity.
  - intros z z' I zs zs' Hz Ez Ez' p. apply HR. unfold stepR.
    assert (E: decompb R (sel (varI I p) (zs p) (zs' p)) (sel (varI I p) (zs' p) (zs p)) = true).
    { unfold decompb. apply existsb_exists. exists z. split; [apply fcomp|].
      apply existsb_exists. exists z'. split; [apply fcomp|]. rewrite Hz. simpl.
      rewrite Ez, Ez', align_iface. apply existsb_exists. exists (varI I p, zs p, zs' p). split.
      - apply in_map_iff. exists p. split; [reflexivity| apply fcomp].
      - unfold hitb. destruct (varI I p); simpl; rewrite !eqbV_refl; reflexivity. }
    rewrite E. rewrite !orb_true_r. reflexivity.
  - intros z z' I zs zs' Ez Ez' H. apply HR. unfold stepR.
    assert (E: compb R z z' = true).
    { unfold compb. rewrite Ez, Ez', align_iface. apply forallb_forall. intros sab Isab.
      apply in_map_iff in Isab. destruct Isab as [p [ep _]]. subst sab. unfold signedb.
      specialize (H p). destruct (varI I p); exact H. }
    rewrite E. rewrite !orb_true_r. reflexivity.
  - intros x y Hx Hy. apply HR. unfold stepR. rewrite Hx, Hy. simpl. rewrite !orb_true_r. reflexivity.
  - intros g Ig A x y Ixy. apply HR. unfold stepR.
    assert (E: existsb (fun g => active R (gnode g) (gkind g) && memb (gpairs g) x y) guards = true).
    { apply existsb_exists. exists g. split; [exact Ig|]. rewrite A, memb_in; auto. }
    rewrite E. rewrite !orb_true_r. reflexivity.
  - intros x I. apply HU. unfold stepU. rewrite membU_in; auto. rewrite !orb_true_r. reflexivity.
  - intros x y H1 H2. apply HU. unfold stepU.
    assert (E: existsb (fun y => R x y && U y) (fenum FV) = true).
    { apply existsb_exists. exists y. split; [apply fcomp| rewrite H1, H2; reflexivity]. }
    rewrite E. rewrite !orb_true_r. reflexivity.
  - intros g Ig A x Ix. apply HU. unfold stepU.
    assert (E: existsb (fun g => active R (gnode g) (gkind g) && membU (gunr g) x) guards = true).
    { apply existsb_exists. exists g. split; [exact Ig|]. rewrite A, membU_in; auto. }
    rewrite E. rewrite !orb_true_r. reflexivity.
  - intros x y H. rewrite forallb_forall in CR. specialize (CR x (fcomp FV x)).
    rewrite forallb_forall in CR. specialize (CR y (fcomp FV y)). rewrite H in CR. exact CR.
  - intros x H. rewrite forallb_forall in CU. specialize (CU x (fcomp FV x)). rewrite H in CU.
    simpl in CU. destruct (nonopaque (sh x)); [discriminate|reflexivity].
Qed.

End Engine.


Section Model.

Context (IF: Fin scheme.(Interface)) (PF: forall I, Fin (scheme.(IParameter) I)).
Context {V: Type} (FV: Fin V) (sh: V -> Shape (V := V)) (base: list (V * V)) (baseU: list V) (guards: list (Guard (V := V))).
Context (R: Rel (V := V)) (U: V -> bool) (HC: Closed IF FV sh base baseU guards R U).
Context (UX: V -> bool)
        (UX_down: forall x y, R x y = true -> UX y = true -> UX x = true)
        (UX_op: forall z y, nonopaque (sh z) = true -> R z y = true -> UX y = true -> False).

Inductive Term: Type
:= tvar (x: V)
 | tany
 | tiface (I: scheme.(Interface)) (a: scheme.(IParameter) I -> Term).

Inductive Le: Term -> Term -> Prop
:= Lvv x y: R x y = true -> Le (tvar x) (tvar y)
 | Lva x z: R x z = true -> nonopaque (sh z) = true -> Le (tvar x) tany
 | Lvi x z J zs b: R x z = true -> sh z = shiface J zs ->
     (forall p, Le (sel (varI J p) (tvar (zs p)) (b p)) (sel (varI J p) (b p) (tvar (zs p)))) -> Le (tvar x) (tiface J b)
 | Lav z y: sh z = shany -> R z y = true -> Le tany (tvar y)
 | Laa: Le tany tany
 | Liva I a z y: sh z = shany -> R z y = true -> Le (tiface I a) (tvar y)
 | Liv I a z zs y: sh z = shiface I zs -> R z y = true ->
     (forall p, Le (sel (varI I p) (a p) (tvar (zs p))) (sel (varI I p) (tvar (zs p)) (a p))) -> Le (tiface I a) (tvar y)
 | Lia I a: Le (tiface I a) tany
 | Lii I a b: (forall p, Le (sel (varI I p) (a p) (b p)) (sel (varI I p) (b p) (a p))) -> Le (tiface I a) (tiface I b).

Definition Le_case (t t': Term): Prop
:= match t, t' with
   | tvar x, tvar y => R x y = true
   | tvar x, tany => exists z, R x z = true /\ nonopaque (sh z) = true
   | tvar x, tiface J b => exists z zs, R x z = true /\ sh z = shiface J zs /\
       forall p, Le (sel (varI J p) (tvar (zs p)) (b p)) (sel (varI J p) (b p) (tvar (zs p)))
   | tany, tvar y => exists z, sh z = shany /\ R z y = true
   | tany, tany => True
   | tany, tiface _ _ => False
   | tiface I0 a, tvar y => (exists z, sh z = shany /\ R z y = true) \/
       (exists z zs, sh z = shiface I0 zs /\ R z y = true /\
          forall p, Le (sel (varI I0 p) (a p) (tvar (zs p))) (sel (varI I0 p) (tvar (zs p)) (a p)))
   | tiface _ _, tany => True
   | tiface I0 a, tiface J b => exists e: I0 = J,
       forall p, Le (sel (varI I0 p) (a p) (b (eq_rect I0 _ p J e))) (sel (varI I0 p) (b (eq_rect I0 _ p J e)) (a p))
   end.

Lemma Le_inv t t': Le t t' -> Le_case t t'.
Proof.
  intro H; destruct H; simpl; eauto 10.
  exists eq_refl. simpl. auto.
Qed.

Lemma sel_le s (t t': Term): Le (sel s t t') (sel s t' t) -> (s = positive -> Le t t') /\ (s = negative -> Le t' t).
Proof. destruct s; simpl; split; intros; congruence || auto. Qed.

Lemma Le_refl t: Le t t.
Proof.
  induction t as [x| |I a IH].
  - constructor. apply (cl_refl _ _ _ _ _ _ _ _ HC).
  - constructor.
  - constructor. intro p. destruct (varI I p); apply IH.
Qed.

Lemma Le_var_R t x y: Le t (tvar x) -> R x y = true -> Le t (tvar y).
Proof.
  intros H Rxy. apply Le_inv in H. destruct t as [w| |I a]; simpl in H.
  - constructor. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
  - destruct H as [z [Ez Rz]]. apply (Lav z); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
  - destruct H as [[z [Ez Rz]]|[z [zs [Ez [Rz H]]]]].
    + apply (Liva I a z); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
    + apply (Liv I a z zs); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
Qed.

Lemma R_var_Le t x y: R x y = true -> Le (tvar y) t -> Le (tvar x) t.
Proof.
  intros Rxy H. apply Le_inv in H. destruct t as [w| |I a]; simpl in H.
  - constructor. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
  - destruct H as [z [Rz Nz]]. apply (Lva x z); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
  - destruct H as [z [zs [Rz [Ez H]]]]. apply (Lvi x z I zs); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
Qed.

Lemma any_iface_contra z z' J zs: sh z = shany -> sh z' = shiface J zs -> R z z' = true -> False.
Proof.
  intros Ez Ez' Rz. pose proof (cl_compat _ _ _ _ _ _ _ _ HC _ _ Rz) as C. rewrite Ez, Ez' in C. discriminate.
Qed.

Lemma iface_iface_eq z z' I J zs zs': sh z = shiface I zs -> sh z' = shiface J zs' -> R z z' = true -> I = J.
Proof.
  intros Ez Ez' Rz. pose proof (cl_compat _ _ _ _ _ _ _ _ HC _ _ Rz) as C. rewrite Ez, Ez' in C.
  apply (decI_true IF) in C. exact C.
Qed.

Lemma Le_trans_var: forall t1,
  (forall y t3, Le t1 (tvar y) -> Le (tvar y) t3 -> Le t1 t3) /\
  (forall y t3, Le t3 (tvar y) -> Le (tvar y) t1 -> Le t3 t1).
Proof.
  induction t1 as [x| |I a IH]; split; intros y t3 H1 H2.
  - apply Le_inv in H1. simpl in H1. eapply R_var_Le; eauto.
  - apply Le_inv in H2. simpl in H2. eapply Le_var_R; eauto.
  - apply Le_inv in H1; simpl in H1. destruct H1 as [z [Ez Rz]].
    apply Le_inv in H2. destruct t3 as [w| |J b]; simpl in H2.
    + apply (Lav z); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
    + constructor.
    + destruct H2 as [z' [zs [Rz' [Ez' _]]]]. exfalso. apply (any_iface_contra z z' J zs); auto.
      eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
  - apply Le_inv in H2; simpl in H2. destruct H2 as [z' [Rz' Nz']].
    apply Le_inv in H1. destruct t3 as [w| |J b]; simpl in H1.
    + apply (Lva w z'); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
    + constructor.
    + constructor.
  - apply Le_inv in H1; simpl in H1. apply Le_inv in H2. destruct t3 as [w| |J b]; simpl in H2.
    + destruct H1 as [[z [Ez Rz]]|[z [zs [Ez [Rz H]]]]].
      * apply (Liva I a z); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
      * apply (Liv I a z zs); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
    + constructor.
    + destruct H2 as [z' [zs' [Rz' [Ez' H']]]].
      destruct H1 as [[z [Ez Rz]]|[z [zs [Ez [Rz H]]]]].
      * exfalso. apply (any_iface_contra z z' J zs'); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
      * assert (Rzz: R z z' = true) by (eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto).
        pose proof (iface_iface_eq _ _ _ _ _ _ Ez Ez' Rzz) as e. subst J.
        pose proof (cl_decomp _ _ _ _ _ _ _ _ HC _ _ _ _ _ Rzz Ez Ez') as D.
        constructor. intro p. specialize (H p). specialize (H' p). specialize (D p). destruct (IH p) as [IH1 IH2].
        destruct (varI I p); simpl in *.
        -- apply (IH2 (zs p)); auto. eapply Le_var_R; eauto.
        -- apply (IH1 (zs' p)); auto. eapply Le_var_R; eauto.
  - apply Le_inv in H2; simpl in H2. destruct H2 as [z' [zs' [Rz' [Ez' H']]]].
    apply Le_inv in H1. destruct t3 as [w| |J b]; simpl in H1.
    + apply (Lvi w z' I zs'); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
    + destruct H1 as [z [Ez Rz]]. exfalso. apply (any_iface_contra z z' I zs'); auto.
      eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
    + destruct H1 as [[z [Ez Rz]]|[z [zs [Ez [Rz H]]]]].
      * exfalso. apply (any_iface_contra z z' I zs'); auto. eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto.
      * assert (Rzz: R z z' = true) by (eapply (cl_trans _ _ _ _ _ _ _ _ HC); eauto).
        pose proof (iface_iface_eq _ _ _ _ _ _ Ez Ez' Rzz) as e. subst J.
        pose proof (cl_decomp _ _ _ _ _ _ _ _ HC _ _ _ _ _ Rzz Ez Ez') as D.
        constructor. intro p. specialize (H p). specialize (H' p). specialize (D p). destruct (IH p) as [IH1 IH2].
        destruct (varI I p); simpl in *.
        -- apply (IH1 (zs p)); auto. eapply Le_var_R; eauto.
        -- apply (IH2 (zs' p)); auto. eapply Le_var_R; eauto.
Qed.

Lemma Le_trans: forall t2 t1 t3, Le t1 t2 -> Le t2 t3 -> Le t1 t3.
Proof.
  induction t2 as [y| |J b IH]; intros t1 t3 H1 H2.
  - eapply (proj1 (Le_trans_var t1)); eauto.
  - apply Le_inv in H2. destruct t3 as [w| |K c]; simpl in H2; [|exact H1|destruct H2].
    destruct H2 as [z' [Ez' Rz']]. apply Le_inv in H1. destruct t1 as [x| |I a]; simpl in H1.
    + destruct H1 as [z [Rz Nz]]. constructor.
      apply (cl_trans _ _ _ _ _ _ _ _ HC _ z); auto. apply (cl_trans _ _ _ _ _ _ _ _ HC _ z'); auto.
      apply (cl_any _ _ _ _ _ _ _ _ HC); auto.
    + apply (Lav z'); auto.
    + apply (Liva I a z'); auto.
  - apply Le_inv in H1. apply Le_inv in H2. destruct t1 as [x| |I a]; simpl in H1; [| destruct H1 |].
    + destruct H1 as [z [zs [Rz [Ez H]]]]. destruct t3 as [w| |K c]; simpl in H2.
      * destruct H2 as [[z' [Ez' Rz']]|[z' [zs' [Ez' [Rz' H']]]]].
        -- constructor. apply (cl_trans _ _ _ _ _ _ _ _ HC _ z); auto. apply (cl_trans _ _ _ _ _ _ _ _ HC _ z'); auto.
           apply (cl_any _ _ _ _ _ _ _ _ HC); auto. rewrite Ez; reflexivity.
        -- constructor. apply (cl_trans _ _ _ _ _ _ _ _ HC _ z); auto. apply (cl_trans _ _ _ _ _ _ _ _ HC _ z'); auto.
           apply (cl_comp _ _ _ _ _ _ _ _ HC _ _ J zs zs'); auto. intro p.
           specialize (H p); specialize (H' p). destruct (varI J p); simpl in *.
           ++ pose proof (IH p _ _ H' H) as L. apply Le_inv in L. exact L.
           ++ pose proof (IH p _ _ H H') as L. apply Le_inv in L. exact L.
      * apply (Lva x z); auto. rewrite Ez; reflexivity.
      * destruct H2 as [e H']. subst K. simpl in H'. apply (Lvi x z J zs); auto. intro p.
        specialize (H p); specialize (H' p). destruct (varI J p); simpl in *; eapply IH; eauto.
    + destruct H1 as [e H]. subst I. simpl in H. destruct t3 as [w| |K c]; simpl in H2.
      * destruct H2 as [[z' [Ez' Rz']]|[z' [zs' [Ez' [Rz' H']]]]].
        -- apply (Liva J a z'); auto.
        -- apply (Liv J a z' zs'); auto. intro p.
           specialize (H p); specialize (H' p). destruct (varI J p); simpl in *; eapply IH; eauto.
      * constructor.
      * destruct H2 as [e H']. subst K. simpl in H'. constructor. intro p.
        specialize (H p); specialize (H' p). destruct (varI J p); simpl in *; eapply IH; eauto.
Qed.

Definition Msub (t t': Term): SProp := SqS (Le t t').

Definition UnRM (t: Term): SProp := match t with tvar x => IsTS (UX x) | _ => FalseS end.

Lemma IsTS_true b: IsTS b -> b = true.
Proof. destruct b; simpl; intro h; [reflexivity| destruct h]. Qed.

Lemma UnRM_down t t': Msub t t' -> UnRM t' -> UnRM t.
Proof.
  intros [H] u. destruct t' as [y| |]; simpl in u; try destruct u.
  apply IsTS_true in u. apply Le_inv in H. destruct t as [x| |I a]; simpl in H.
  - simpl. rewrite (UX_down x y); auto. exact trueS.
  - destruct H as [z [Ez Rz]]. exfalso. apply (UX_op z y); auto. rewrite Ez; reflexivity.
  - destruct H as [[z [Ez Rz]]|[z [zs [Ez [Rz _]]]]]; exfalso; apply (UX_op z y); auto; rewrite Ez; reflexivity.
Qed.

Definition model: TypeSpace.
Proof.
  refine {| SpaceType := Term; stany := tany; stinterface := tiface; SubSpaceType := Msub; UnReachable := UnRM; sstur := UnRM_down |}.
  - intro t. apply sqS, Le_refl.
  - intros t t' t'' [H1] [H2]. apply sqS. eapply Le_trans; eauto.
  - intros I a a' H. assert (G: forall p, SqS (Le (sel (varI I p) (a p) (a' p)) (sel (varI I p) (a' p) (a p)))).
    { intro p. specialize (H p). unfold varI in *. destruct (uisvariance (hinterface hierarchy I) p); exact H. }
    apply (sq_forall (PF I)) in G. destruct G as [G]. apply sqS. constructor. exact G.
  - intros I a. apply sqS. constructor.
Defined.

Lemma model_consistent `{SI: SSet scheme.(Interface)}: ConsistentTypeSpace model.
Proof.
  constructor.
  - intros I a J b [H]. apply Le_inv in H. simpl in H. destruct H as [e H]. destruct e. simpl in H.
    refine {| proj1_exSS := eqS_refl I; proj2_exSS := _ |}. intro p.
    rewrite (convert_refl (fdec IF)). specialize (H p). unfold varI in H.
    destruct (uisvariance (hinterface hierarchy I) p); simpl; apply sqS; exact H.
  - intro h; exact h.
  - intros I a [H]. apply Le_inv in H. destruct H.
  - intros I a h; exact h.
Qed.

Lemma Le_shaped x I zs: sh x = shiface I zs -> Le (tvar x) (tiface I (fun p => tvar (zs p))) /\ Le (tiface I (fun p => tvar (zs p))) (tvar x).
Proof.
  intro E. split.
  - apply (Lvi x x I zs); auto. apply (cl_refl _ _ _ _ _ _ _ _ HC). intro p; destruct (varI I p); apply Le_refl.
  - apply (Liv I _ x zs); auto. apply (cl_refl _ _ _ _ _ _ _ _ HC). intro p; destruct (varI I p); apply Le_refl.
Qed.

Lemma Le_anyshaped x: sh x = shany -> Le (tvar x) tany /\ Le tany (tvar x).
Proof.
  intro E. split.
  - apply (Lva x x); [apply (cl_refl _ _ _ _ _ _ _ _ HC)| rewrite E; reflexivity].
  - apply (Lav x); auto. apply (cl_refl _ _ _ _ _ _ _ _ HC).
Qed.

End Model.

Arguments tvar {V} x.
Arguments tany {V}.
Arguments tiface {V} I a.

(* ===== completeness of the engine w.r.t. arbitrary consistent spaces ===== *)

Section Complete.

Context (IF: Fin scheme.(Interface)) (PF: forall I, Fin (scheme.(IParameter) I)).
Context {V: Type} (FV: Fin V) (sh: V -> Shape (V := V)) (base: list (V * V)) (baseU: list V) (guards: list (Guard (V := V))).
Context (S: TypeSpace) `{SI: SSet scheme.(Interface)} (Cons: ConsistentTypeSpace S) (iota: V -> S.(SpaceType)).

Definition ShapeOK (s: Shape (V := V)) (t: S.(SpaceType)): SProp
:= match s with
   | shopaque => TrueS
   | shany => andS (S.(SubSpaceType) t S.(stany)) (S.(SubSpaceType) S.(stany) t)
   | shiface I0 zs => andS (S.(SubSpaceType) t (S.(stinterface) I0 (fun p => iota (zs p)))) (S.(SubSpaceType) (S.(stinterface) I0 (fun p => iota (zs p))) t)
   end.

Definition PayloadOK (g: Guard (V := V)): SProp
:= andS (forall a b, In (a, b) (gpairs g) -> S.(SubSpaceType) (iota a) (iota b))
        (forall x, In x (gunr g) -> S.(UnReachable) (iota x)).

Definition GuardOK (g: Guard (V := V)): SProp
:= match gkind g with
   | None => S.(SubSpaceType) S.(stany) (iota (gnode g)) -> PayloadOK g
   | Some J => forall b, S.(SubSpaceType) (S.(stinterface) J b) (iota (gnode g)) -> PayloadOK g
   end.

Context (Hsh: forall x, ShapeOK (sh x) (iota x))
        (Hbase: forall a b, In (a, b) base -> S.(SubSpaceType) (iota a) (iota b))
        (HbaseU: forall x, In x baseU -> S.(UnReachable) (iota x))
        (Hguard: forall g, In g guards -> GuardOK g).

Definition Inv (s: State (V := V)): SProp
:= andS (forall x y, fst s x y = true -> S.(SubSpaceType) (iota x) (iota y))
        (forall x, snd s x = true -> S.(UnReachable) (iota x)).

Let tr := S.(ssttrans).

Lemma active_payload R g: Inv (R, fun _ => false) -> In g guards -> active IF FV sh R (gnode g) (gkind g) = true -> PayloadOK g.
Proof.
  intros [HR _] Ig A. pose proof (Hguard g Ig) as G. unfold GuardOK in G.
  unfold active in A. apply existsb_exists in A. destruct A as [z [_ A]]. apply andb_true_iff in A. destruct A as [Rz K].
  pose proof (HR z _ Rz) as Sz. simpl in Sz. pose proof (Hsh z) as Shz.
  destruct (gkind g) as [J|]; simpl in K; destruct (sh z) as [| |I zs]; try discriminate.
  - apply (decI_true IF) in K. subst J. apply (G (fun p => iota (zs p))). destruct Shz as [_ Shz]. eapply tr; eauto.
  - apply G. destruct Shz as [_ Shz]. eapply tr; eauto.
Qed.

Lemma step_inv s: Inv s -> Inv (step IF PF FV sh base baseU guards s).
Proof.
  destruct s as [R U]. intros [HR HU]. constructor; simpl.
  - intros x y H. unfold stepR in H.
    repeat (apply orb_true_iff in H; destruct H as [H|H]).
    + exact (HR x y H).
    + apply (eqbV_true FV) in H. subst y. apply S.(sstrefl).
    + apply (memb_true FV) in H. apply Hbase, H.
    + apply existsb_exists in H. destruct H as [z [_ H]]. apply andb_true_iff in H. destruct H as [H1 H2].
      eapply tr; [apply HR, H1| apply HR, H2].
    + unfold decompb in H. apply existsb_exists in H. destruct H as [z [_ H]].
      apply existsb_exists in H. destruct H as [z' [_ H]]. apply andb_true_iff in H. destruct H as [Rz H].
      destruct (align IF PF (sh z) (sh z')) as [l|] eqn:Al; [|discriminate].
      apply (align_some IF PF) in Al. destruct Al as [I [zs [zs' [Ez [Ez' El]]]]]. subst l.
      apply existsb_exists in H. destruct H as [sab [Isab Hit]]. apply in_map_iff in Isab.
      destruct Isab as [p [ep _]]. subst sab.
      pose proof (Hsh z) as Shz. pose proof (Hsh z') as Shz'. rewrite Ez in Shz. rewrite Ez' in Shz'.
      destruct Shz as [_ Shz]. destruct Shz' as [Shz' _].
      pose proof (Cons.(ctsinterface) I _ I _ (tr _ _ _ Shz (tr _ _ _ (HR z z' Rz) Shz'))) as C.
      pose proof (C.(proj2_exSS) p) as Cp. rewrite (convert_refl (fdec IF)) in Cp.
      unfold hitb, varI in *. destruct (uisvariance (hinterface hierarchy I) p); apply andb_true_iff in Hit; destruct Hit as [h1 h2];
        apply (eqbV_true FV) in h1, h2; subst; exact Cp.
    + unfold compb in H. destruct (align IF PF (sh x) (sh y)) as [l|] eqn:Al; [|discriminate].
      apply (align_some IF PF) in Al. destruct Al as [I [zs [zs' [Ez [Ez' El]]]]]. subst l.
      pose proof (Hsh x) as Shx. pose proof (Hsh y) as Shy. rewrite Ez in Shx. rewrite Ez' in Shy.
      destruct Shx as [Shx _]. destruct Shy as [_ Shy].
      eapply tr; [exact Shx|]. eapply tr; [|exact Shy]. apply S.(sstvariance). intro p.
      rewrite forallb_forall in H. specialize (H (varI I p, zs p, zs' p)).
      assert (Ip: In (varI I p, zs p, zs' p) (map (fun p => (varI I p, zs p, zs' p)) (fenum (PF I))))
        by (apply in_map_iff; exists p; split; [reflexivity| apply fcomp]).
      specialize (H Ip). unfold signedb, varI in *. destruct (uisvariance (hinterface hierarchy I) p); apply HR; exact H.
    + apply andb_true_iff in H. destruct H as [Hx Hy]. pose proof (Hsh x) as Shx. pose proof (Hsh y) as Shy.
      destruct (sh y); try discriminate. destruct Shy as [_ Shy]. eapply tr; [|exact Shy].
      destruct (sh x) as [| |I zs]; try discriminate.
      * destruct Shx as [Shx _]. exact Shx.
      * destruct Shx as [Shx _]. eapply tr; [exact Shx| apply S.(sstinheritance)].
    + apply existsb_exists in H. destruct H as [g [Ig H]]. apply andb_true_iff in H. destruct H as [A M].
      apply (memb_true FV) in M. assert (P: PayloadOK g) by (apply (active_payload R); auto; constructor; auto; intros ? h; discriminate).
      destruct P as [P _]. apply P, M.
  - intros x H. unfold stepU in H.
    repeat (apply orb_true_iff in H; destruct H as [H|H]).
    + apply HU, H.
    + apply (membU_true FV) in H. apply HbaseU, H.
    + apply existsb_exists in H. destruct H as [y [_ H]]. apply andb_true_iff in H. destruct H as [H1 H2].
      eapply S.(sstur); [apply HR, H1| apply HU, H2].
    + apply existsb_exists in H. destruct H as [g [Ig H]]. apply andb_true_iff in H. destruct H as [A M].
      apply (membU_true FV) in M. assert (P: PayloadOK g) by (apply (active_payload R); auto; constructor; auto; intros ? h; discriminate).
      destruct P as [_ P]. apply P, M.
Qed.

Theorem engine_complete: consistentb IF FV sh (final IF PF FV sh base baseU guards) = false -> FalseS.
Proof.
  intro C.
  assert (I: Inv (final IF PF FV sh base baseU guards)).
  { apply search_iterS; [| apply step_inv]. constructor; simpl; intros; discriminate. }
  destruct (final IF PF FV sh base baseU guards) as [R U]. destruct I as [HR HU]. simpl in *.
  unfold consistentb in C; simpl in C. apply andb_false_iff in C. destruct C as [C|C].
  - apply forallb_false_iff in C. destruct C as [x [_ C]]. apply forallb_false_iff in C. destruct C as [y [_ C]].
    apply orb_false_iff in C. destruct C as [C1 C2]. apply negb_false_iff in C1. pose proof (HR x y C1) as Sxy.
    pose proof (Hsh x) as Shx. pose proof (Hsh y) as Shy.
    destruct (sh x) as [| |I zs]; destruct (sh y) as [| |J zs']; simpl in C2; try discriminate.
    + destruct Shx as [_ Shx]. destruct Shy as [Shy _].
      exact (Cons.(ctsanyinterface) J _ (tr _ _ _ Shx (tr _ _ _ Sxy Shy))).
    + destruct Shx as [_ Shx]. destruct Shy as [Shy _].
      pose proof (Cons.(ctsinterface) I _ J _ (tr _ _ _ Shx (tr _ _ _ Sxy Shy))) as E.
      pose proof (eqS_to_eq (fdec IF) E.(proj1_exSS)) as e. subst J. rewrite (decI_refl IF) in C2. discriminate.
  - apply forallb_false_iff in C. destruct C as [x [_ C]]. apply orb_false_iff in C. destruct C as [C1 C2].
    apply negb_false_iff in C1, C2. pose proof (HU x C1) as Ux. pose proof (Hsh x) as Shx.
    destruct (sh x) as [| |I zs]; try discriminate.
    + destruct Shx as [_ Shx]. exact (Cons.(ctsanyunreachable) (S.(sstur) _ _ Shx Ux)).
    + destruct Shx as [_ Shx]. exact (Cons.(ctsinterfaceunreachable) I _ (S.(sstur) _ _ Shx Ux)).
Qed.

End Complete.


Section Compile.

Context (IF: Fin scheme.(Interface)) (PF: forall I, Fin (scheme.(IParameter) I)) (MF: forall m, Fin (scheme.(MInput) m)).

(* ---- user type positions ---- *)

Fixpoint UPos {Var: Type} (u: UserType Var): Type
:= match u with
   | utvariable _ => Empty
   | utany => unit
   | utinterface I0 a => (unit + {p: scheme.(IParameter) I0 & UPos (a p)})%type
   end.

Fixpoint fin_UPos {Var: Type} (u: UserType Var): Fin (UPos u)
:= match u as u return Fin (UPos u) with
   | utvariable _ => fin_Empty
   | utany => fin_unit
   | utinterface I0 a => fin_sum fin_unit (fin_sigT (PF I0) (fun p => fin_UPos (a p)))
   end.

Section Flat.
Context {V: Type}.

Definition unode {Var: Type} (u: UserType Var) (vr: Var -> V): (UPos u -> V) -> V
:= match u as u return (UPos u -> V) -> V with
   | utvariable v => fun _ => vr v
   | utany => fun emb => emb tt
   | utinterface I0 a => fun emb => emb (inl tt)
   end.

Fixpoint ushape {Var: Type} (u: UserType Var) (vr: Var -> V): (UPos u -> V) -> UPos u -> Shape (V := V)
:= match u as u return (UPos u -> V) -> UPos u -> Shape with
   | utvariable v => fun _ pos => emptye pos
   | utany => fun _ _ => shany
   | utinterface I0 a => fun emb pos => match pos with
       | inl _ => shiface I0 (fun p => unode (a p) vr (fun q => emb (inr (existT _ p q))))
       | inr (existT _ p q) => ushape (a p) vr (fun q => emb (inr (existT _ p q))) q
       end
   end.
End Flat.

Fixpoint uval {Var: Type} {S: TypeSpace} (u: UserType Var) (f: Var -> S.(SpaceType)): UPos u -> S.(SpaceType)
:= match u as u return UPos u -> S.(SpaceType) with
   | utvariable v => fun pos => emptye pos
   | utany => fun _ => S.(stany)
   | utinterface I0 a => fun pos => match pos with
       | inl _ => tsubst f (utinterface I0 a)
       | inr (existT _ p q) => uval (a p) f q
       end
   end.

(* ---- method signature positions ---- *)

Definition imethods (I: scheme.(Interface)): SCSet scheme.(Method)
:= (hierarchy.(hinterface) I).(uisbody).(ubsmethods).

Definition ifsig (J: scheme.(Interface)) (m: scheme.(Method)) (c: SCSetContains (imethods J) m): UserMethodSignature (scheme.(IParameter) J) (scheme.(MInput) m)
:= (hierarchy.(hinterface) J).(uisbody).(ubsmethod) m c.

Definition SigPos (J: scheme.(Interface)) (m: scheme.(Method)) (c: SCSetContains (imethods J) m): Type
:= ({i: scheme.(MInput) m & UPos ((ifsig J m c).(umsinput) i)} + UPos (ifsig J m c).(umsresult))%type.

Definition fin_SigPos J m c: Fin (SigPos J m c)
:= fin_sum (fin_sigT (MF m) (fun i => fin_UPos _)) (fin_UPos _).

Definition CBox (J: scheme.(Interface)) (m: scheme.(Method)): Type := SigS (fun _: unit => SCSetContains (imethods J) m).

Definition fin_CBox J m: Fin (CBox J m) := fin_SigS fin_unit (fun _ => sccontains_dec (imethods J) m).

Definition JNode (J: scheme.(Interface)) (m: scheme.(Method)): Type
:= (unit + scheme.(IParameter) J + {c: CBox J m & SigPos J m (sprop c)})%type.

Definition fin_JNode J m: Fin (JNode J m)
:= fin_sum (fin_sum fin_unit (PF J)) (fin_sigT (fin_CBox J m) (fun c => fin_SigPos J m (sprop c))).

Section SigFlat.
Context {V: Type}.
Definition sigshape J m c (vr: scheme.(IParameter) J -> V) (embsp: SigPos J m c -> V) (sp: SigPos J m c): Shape (V := V)
:= match sp with
   | inl (existT _ i q) => ushape ((ifsig J m c).(umsinput) i) vr (fun q' => embsp (inl (existT _ i q'))) q
   | inr q => ushape (ifsig J m c).(umsresult) vr (fun q' => embsp (inr q')) q
   end.
Definition signode_in J m c (vr: scheme.(IParameter) J -> V) (embsp: SigPos J m c -> V) (i: scheme.(MInput) m): V
:= unode ((ifsig J m c).(umsinput) i) vr (fun q => embsp (inl (existT _ i q))).
Definition signode_res J m c (vr: scheme.(IParameter) J -> V) (embsp: SigPos J m c -> V): V
:= unode (ifsig J m c).(umsresult) vr (fun q => embsp (inr q)).
End SigFlat.

Definition sigval {S: TypeSpace} J m c (a: scheme.(IParameter) J -> S.(SpaceType)) (sp: SigPos J m c): S.(SpaceType)
:= match sp with
   | inl (existT _ i q) => uval ((ifsig J m c).(umsinput) i) a q
   | inr q => uval (ifsig J m c).(umsresult) a q
   end.

(* ---- expression nodes ---- *)

Fixpoint Node {Input: Sort} (e: Expression Input): Type
:= match e with
   | einput _ => unit
   | einvoke r m args => (unit + Node r + {i: scheme.(MInput) m & Node (args i)} + {J: scheme.(Interface) & JNode J m})%type
   | eobject I0 ms bodies => (unit + unit + scheme.(IParameter) I0
       + {mc: SigS (SCSetContains ms) & (Node (bodies (sval mc) (sprop mc)) + scheme.(MInput) (sval mc) + unit)%type}
       + {mc: SigS (SCSetContains (imethods I0)) & SigPos I0 (sval mc) (sprop mc)})%type
   end.

Fixpoint fin_node {Input: Sort} (e: Expression Input): Fin (Node e)
:= match e as e return Fin (Node e) with
   | einput _ => fin_unit
   | einvoke r m args => fin_sum (fin_sum (fin_sum fin_unit (fin_node r)) (fin_sigT (MF m) (fun i => fin_node (args i)))) (fin_sigT IF (fun J => fin_JNode J m))
   | eobject I0 ms bodies => fin_sum (fin_sum (fin_sum (fin_sum fin_unit fin_unit) (PF I0))
         (fin_sigT (fin_SCSet ms) (fun mc => fin_sum (fin_sum (fin_node (bodies (sval mc) (sprop mc))) (MF (sval mc))) fin_unit)))
         (fin_sigT (fin_SCSet (imethods I0)) (fun mc => fin_SigPos I0 (sval mc) (sprop mc)))
   end.

Definition nself {Input: Sort} (e: Expression Input): Node e
:= match e as e return Node e with
   | einput _ => tt
   | einvoke _ _ _ => inl (inl (inl tt))
   | eobject _ _ _ => inl (inl (inl (inl tt)))
   end.

Section Graphs.
Context {V: Type}.

Record Graph: Type := mkGraph { gb: list (V * V); gu: list V; gg: list (Guard (V := V)) }.

Definition gempty: Graph := mkGraph [] [] [].
Definition gapp (g g': Graph): Graph := mkGraph (gb g ++ gb g') (gu g ++ gu g') (gg g ++ gg g').
Definition gconcat (l: list Graph): Graph := fold_right gapp gempty l.


(* node shapes *)
Fixpoint shape_of {Input: Sort} (e: Expression Input): (Node e -> V) -> Node e -> Shape (V := V)
:= match e as e return (Node e -> V) -> Node e -> Shape with
   | einput _ => fun _ _ => shopaque
   | einvoke r m args => fun emb n => match n with
       | inl (inl (inl _)) => shopaque
       | inl (inl (inr n')) => shape_of r (fun x => emb (inl (inl (inr x)))) n'
       | inl (inr (existT _ i n')) => shape_of (args i) (fun x => emb (inl (inr (existT _ i x)))) n'
       | inr (existT _ J jn) => match jn with
           | inl (inl _) => shiface J (fun p => emb (inr (existT _ J (inl (inr p)))))
           | inl (inr _) => shopaque
           | inr (existT _ c sp) => sigshape J m (sprop c) (fun p => emb (inr (existT _ J (inl (inr p))))) (fun q => emb (inr (existT _ J (inr (existT _ c q))))) sp
           end
       end
   | eobject I0 ms bodies => fun emb n => match n with
       | inl (inl (inl (inl _))) => shopaque
       | inl (inl (inl (inr _))) => shiface I0 (fun p => emb (inl (inl (inr p))))
       | inl (inl (inr _)) => shopaque
       | inl (inr (existT _ mc (inl (inl n')))) => shape_of (bodies (sval mc) (sprop mc)) (fun x => emb (inl (inr (existT _ mc (inl (inl x)))))) n'
       | inl (inr (existT _ mc _)) => shopaque
       | inr (existT _ mc sp) => sigshape I0 (sval mc) (sprop mc) (fun p => emb (inl (inl (inr p)))) (fun q => emb (inr (existT _ mc q))) sp
       end
   end.

Fixpoint compile {Input: Sort} (e: Expression Input): (Node e -> V) -> (SumSort Input -> V) -> Graph
:= match e as e return (Node e -> V) -> (SumSort Input -> V) -> Graph with
   | einput i => fun emb ctx => mkGraph [(ctx i, emb tt)] [] []
   | einvoke r m args => fun emb ctx =>
       let g := emb (inl (inl (inr (nself r)))) in
       gapp (compile r (fun x => emb (inl (inl (inr x)))) ctx)
       (gapp (gconcat (map (fun i => compile (args i) (fun x => emb (inl (inr (existT _ i x)))) ctx) (fenum (MF m))))
       (mkGraph [] [] ((g, None, ([], [g]))
         :: map (fun J => (g, Some J,
              match sccontains_dec (imethods J) m with
              | sbleftS c =>
                  ((g, emb (inr (existT _ J (inl (inl tt)))))
                   :: map (fun i => (emb (inl (inr (existT _ i (nself (args i))))),
                                     signode_in J m c (fun p => emb (inr (existT _ J (inl (inr p))))) (fun q => emb (inr (existT _ J (inr (existT _ (sexist tt c) q))))) i)) (fenum (MF m))
                   ++ [(signode_res J m c (fun p => emb (inr (existT _ J (inl (inr p))))) (fun q => emb (inr (existT _ J (inr (existT _ (sexist tt c) q))))), emb (inl (inl (inl tt))))],
                   [])
              | sbrightS _ => ([], [g])
              end)) (fenum IF))))
   | eobject I0 ms bodies => fun emb ctx =>
       gapp (mkGraph [(emb (inl (inl (inl (inr tt)))), emb (inl (inl (inl (inl tt)))))] [] [])
       (gapp (gconcat (map (fun mc =>
           gapp (compile (bodies (sval mc) (sprop mc)) (fun x => emb (inl (inr (existT _ mc (inl (inl x))))))
                   (fun s => match s with inl k => emb (inl (inr (existT _ mc (inl (inr k))))) | inr i => ctx i end))
                (mkGraph [(emb (inl (inr (existT _ mc (inl (inl (nself (bodies (sval mc) (sprop mc)))))))), emb (inl (inr (existT _ mc (inr tt)))))] [] []))
           (fenum (fin_SCSet ms))))
       (gconcat (map (fun mc' =>
           match sccontains_dec ms (sval mc') with
           | sbleftS c =>
               mkGraph (map (fun k => (signode_in I0 (sval mc') (sprop mc') (fun p => emb (inl (inl (inr p)))) (fun q => emb (inr (existT _ mc' q))) k,
                                        emb (inl (inr (existT _ (sexist (sval mc') c) (inl (inr k))))))) (fenum (MF (sval mc')))
                        ++ [(emb (inl (inr (existT _ (sexist (sval mc') c) (inr tt)))),
                             signode_res I0 (sval mc') (sprop mc') (fun p => emb (inl (inl (inr p)))) (fun q => emb (inr (existT _ mc' q))))])
                       [] []
           | sbrightS _ => mkGraph [] [emb (inl (inl (inl (inr tt))))] []
           end) (fenum (fin_SCSet (imethods I0))))))
   end.

End Graphs.

End Compile.


Section Sound.

Context (IF: Fin scheme.(Interface)) (PF: forall I, Fin (scheme.(IParameter) I)) (MF: forall m, Fin (scheme.(MInput) m)).
Context {V: Type} (FV: Fin V) (sh: V -> Shape (V := V)) (B: list (V * V)) (BU: list V) (G: list (Guard (V := V))).
Context (R: Rel (V := V)) (U: V -> bool) (HC: Closed IF FV sh B BU G R U).

Definition belowb (g: V): bool := existsb (fun z => R z g && nonopaque (sh z)) (fenum FV).
Definition UX (x: V): bool := U x || existsb (fun g => R x g && negb (belowb g)) (map gnode G).

Lemma UX_down x y: R x y = true -> UX y = true -> UX x = true.
Proof.
  intros Rxy H. unfold UX in *. apply orb_true_iff in H. destruct H as [H|H].
  - rewrite (cl_down _ _ _ _ _ _ _ _ HC x y Rxy H). reflexivity.
  - apply orb_true_iff; right. apply existsb_exists in H. destruct H as [g [Ig H]].
    apply andb_true_iff in H. destruct H as [H1 H2]. apply existsb_exists. exists g. split; [exact Ig|].
    rewrite (cl_trans _ _ _ _ _ _ _ _ HC x y g Rxy H1). exact H2.
Qed.

Lemma UX_op z y: nonopaque (sh z) = true -> R z y = true -> UX y = true -> False.
Proof.
  intros N Rzy H. unfold UX in H. apply orb_true_iff in H. destruct H as [H|H].
  - pose proof (cl_unr _ _ _ _ _ _ _ _ HC z (cl_down _ _ _ _ _ _ _ _ HC z y Rzy H)). congruence.
  - apply existsb_exists in H. destruct H as [g [Ig H]].
    apply andb_true_iff in H. destruct H as [H1 H2]. apply negb_true_iff in H2.
    assert (E: belowb g = true).
    { unfold belowb. apply existsb_exists. exists z. split; [apply fcomp|].
      rewrite (cl_trans _ _ _ _ _ _ _ _ HC z y g Rzy H1), N. reflexivity. }
    congruence.
Qed.

Definition M: TypeSpace := model IF PF FV sh B BU G R U HC UX UX_down UX_op.

Notation Lm := (Le sh R).

Lemma msub (t t': Term (V := V)): Lm t t' -> M.(SubSpaceType) t t'.
Proof. intro H. exact (sqS H). Qed.

Lemma Lm_trans t1 t2 t3: Lm t1 t2 -> Lm t2 t3 -> Lm t1 t3.
Proof. intros; eapply (Le_trans IF FV sh B BU G R U HC); eauto. Qed.

Lemma Lm_refl t: Lm t t.
Proof. apply (Le_refl IF FV sh B BU G R U HC). Qed.

Lemma Lm_R x y: R x y = true -> Lm (tvar x) (tvar y).
Proof. intro H. constructor. exact H. Qed.

Lemma flat_sound {Var: Type} (u: UserType Var) (vr: Var -> V) (f: Var -> Term (V := V)):
  (forall v, Lm (tvar (vr v)) (f v) /\ Lm (f v) (tvar (vr v))) ->
  forall embq: UPos u -> V, (forall q, sh (embq q) = ushape u vr embq q) ->
  Lm (tvar (unode u vr embq)) (tsubst (space := M) f u) /\ Lm (tsubst (space := M) f u) (tvar (unode u vr embq)).
Proof.
  intro Hv. induction u as [v| |I0 a IH]; intros embq Hq; simpl.
  - apply Hv.
  - apply (Le_anyshaped IF FV sh B BU G R U HC). apply (Hq tt).
  - pose proof (Hq (inl tt)) as E. simpl in E.
    assert (Hp: forall p, Lm (tvar (unode (a p) vr (fun q => embq (inr (existT _ p q))))) (tsubst (space := M) f (a p))
                       /\ Lm (tsubst (space := M) f (a p)) (tvar (unode (a p) vr (fun q => embq (inr (existT _ p q)))))).
    { intro p. apply IH. intro q. apply (Hq (inr (existT _ p q))). }
    split.
    + apply (Lvi sh R _ _ I0 _ _ (cl_refl _ _ _ _ _ _ _ _ HC _) E). intro p.
      destruct (Hp p) as [H1 H2]. destruct (varI I0 p); simpl; [exact H2| exact H1].
    + apply (Liv sh R I0 _ _ _ _ E (cl_refl _ _ _ _ _ _ _ _ HC _)). intro p.
      destruct (Hp p) as [H1 H2]. destruct (varI I0 p); simpl; [exact H1| exact H2].
Qed.

Lemma incl_R l: incl l B -> forall x y, In (x, y) l -> R x y = true.
Proof. intros H x y I. apply (cl_base _ _ _ _ _ _ _ _ HC), H, I. Qed.

Definition GIn (g: Graph (V := V)): Prop := incl (gb g) B /\ incl (gu g) BU /\ incl (gg g) G.

Lemma GIn_app g g': GIn (gapp g g') -> GIn g /\ GIn g'.
Proof.
  intros [H1 [H2 H3]]; simpl in *. apply incl_app_inv in H1, H2, H3.
  unfold GIn; tauto.
Qed.

Lemma GIn_concat l: GIn (gconcat l) -> forall g, In g l -> GIn g.
Proof.
  induction l as [|g0 l IH]; simpl; intros H g Ig; [destruct Ig|].
  apply GIn_app in H. destruct H as [H0 H]. destruct Ig as [e|Ig]; [subst; exact H0| apply IH; auto].
Qed.

Lemma not_U_shaped z: nonopaque (sh z) = true -> U z = true -> False.
Proof. intros N H. pose proof (cl_unr _ _ _ _ _ _ _ _ HC z H). congruence. Qed.

Lemma active_U g k: active IF FV sh R g k = true -> U g = true -> False.
Proof.
  intros A H. unfold active in A. apply existsb_exists in A. destruct A as [z [_ A]].
  apply andb_true_iff in A. destruct A as [Rz K]. apply (not_U_shaped z).
  - destruct k as [J|]; destruct (sh z); simpl in K; try discriminate; reflexivity.
  - exact (cl_down _ _ _ _ _ _ _ _ HC z g Rz H).
Qed.

Lemma compile_sound: forall {Input: Sort} (e: Expression Input) (emb: Node e -> V) (ctx: SumSort Input -> V) (ctxe: SortElimination M.(SpaceType) Input),
  (forall i, apply_elimination ctxe i = tvar (ctx i)) ->
  (forall n, sh (emb n) = shape_of e emb n) ->
  GIn (compile IF MF e emb ctx) ->
  CheckExpression M ctxe e (tvar (emb (nself e))).
Proof.
  intros Input e. induction e as [Input i|Input r IHr m args IHargs|Input I0 ms bodies IHb]; intros emb ctx ctxe Hctx Hsh HG.
  - (* input *)
    apply (cesub (space := M) _ (apply_elimination ctxe i)); [apply ceinput|].
    rewrite Hctx. apply msub, Lm_R. destruct HG as [HB _]. apply (incl_R _ HB). simpl; auto.
  - (* invoke *)
    simpl in HG. apply GIn_app in HG. destruct HG as [HGr HG]. apply GIn_app in HG. destruct HG as [HGa HGg].
    pose proof (GIn_concat _ HGa) as HGa'. clear HGa.
    destruct HGg as [_ [_ HGg]]. simpl in HGg.
    set (g := emb (inl (inl (inr (nself r))))).
    pose proof (IHr (fun x => emb (inl (inl (inr x)))) ctx ctxe Hctx (fun n => Hsh (inl (inl (inr n)))) HGr) as Dr.
    assert (Da: forall i, CheckExpression M ctxe (args i) (tvar (emb (inl (inr (existT _ i (nself (args i)))))))).
    { intro i. apply (IHargs i (fun x => emb (inl (inr (existT _ i x)))) ctx ctxe Hctx (fun n => Hsh (inl (inr (existT _ i n))))).
      apply HGa'. apply in_map_iff. exists i. split; [reflexivity| apply fcomp]. }
    destruct (existsb (fun J => active IF FV sh R g (Some J)) (fenum IF)) eqn:EJ.
    + apply existsb_exists in EJ. destruct EJ as [J [_ A]].
      set (gd := (g, Some J,
              match sccontains_dec (imethods J) m with
              | sbleftS c =>
                  ((g, emb (inr (existT _ J (inl (inl tt)))))
                   :: map (fun i => (emb (inl (inr (existT _ i (nself (args i))))),
                                     signode_in J m c (fun p => emb (inr (existT _ J (inl (inr p))))) (fun q => emb (inr (existT _ J (inr (existT _ (sexist tt c) q))))) i)) (fenum (MF m))
                   ++ [(signode_res J m c (fun p => emb (inr (existT _ J (inl (inr p))))) (fun q => emb (inr (existT _ J (inr (existT _ (sexist tt c) q))))), emb (inl (inl (inl tt))))],
                   [])
              | sbrightS _ => ([], [g])
              end)).
      assert (Ig: In gd G).
      { apply HGg. right. apply in_map_iff. exists J. split; [reflexivity| apply fcomp]. }
      pose proof (cl_gpairs _ _ _ _ _ _ _ _ HC gd Ig A) as GP.
      pose proof (cl_gunr _ _ _ _ _ _ _ _ HC gd Ig A) as GU.
      unfold gd, gpairs, gunr in GP, GU; simpl in GP, GU.
      destruct (sccontains_dec (imethods J) m) as [c|nc].
      * set (a := fun p => tvar (V := V) (emb (inr (existT _ J (inl (inr p)))))).
        set (sig := mssubst (space := M) a (ifsig J m c)).
        assert (Hfl: forall u (embq: UPos u -> V), (forall q, sh (embq q) = ushape u (fun p => emb (inr (existT _ J (inl (inr p))))) embq q) ->
                  Lm (tvar (unode u (fun p => emb (inr (existT _ J (inl (inr p))))) embq)) (tsubst (space := M) a u)
               /\ Lm (tsubst (space := M) a u) (tvar (unode u (fun p => emb (inr (existT _ J (inl (inr p))))) embq))).
        { intros u embq Hq. apply flat_sound; [| exact Hq]. intro v. split; apply Lm_refl. }
        apply (cesub (space := M) _ (smsresult sig)).
        -- refine (ceinvoke (space := M) r m args (tiface J a) sig _ _ _).
           ++ exact (cminterface (space := M) J a c).
           ++ apply (cesub (space := M) _ (tvar g)); [exact Dr|]. apply msub.
              apply (Lm_trans _ (tvar (emb (inr (existT _ J (inl (inl tt))))))).
              ** apply Lm_R, GP. left; reflexivity.
              ** apply (Le_shaped IF FV sh B BU G R U HC). apply (Hsh (inr (existT _ J (inl (inl tt))))).
           ++ intro i. apply (cesub (space := M) _ _ _ (Da i)). apply msub.
              eapply Lm_trans; [apply Lm_R, GP; right; apply in_or_app; left; apply in_map_iff; exists i; split; [reflexivity| apply fcomp]|].
              apply Hfl. intro q. apply (Hsh (inr (existT _ J (inr (existT _ (sexist tt c) (inl (existT _ i q))))))).
        -- apply msub. eapply Lm_trans; [| apply Lm_R, GP; right; apply in_or_app; right; left; reflexivity].
           apply Hfl. intro q. apply (Hsh (inr (existT _ J (inr (existT _ (sexist tt c) (inr q)))))).
      * exfalso. apply (active_U g (Some J) A). apply GU. left; reflexivity.
    + destruct (active IF FV sh R g None) eqn:EA.
      * exfalso. apply (active_U g None EA).
        apply (cl_gunr _ _ _ _ _ _ _ _ HC (g, None, ([], [g]))); [apply HGg; left; reflexivity| exact EA| left; reflexivity].
      * assert (UXg: UX g = true).
        { unfold UX. apply orb_true_iff; right. apply existsb_exists. exists g. split.
          - apply in_map_iff. exists (g, None, ([], [g])). split; [reflexivity|]. apply HGg; left; reflexivity.
          - rewrite (cl_refl _ _ _ _ _ _ _ _ HC). simpl. apply negb_true_iff.
            destruct (belowb g) eqn:Eb; [|reflexivity]. exfalso.
            unfold belowb in Eb. apply existsb_exists in Eb. destruct Eb as [z [_ Eb]].
            apply andb_true_iff in Eb. destruct Eb as [Rz N].
            destruct (sh z) as [| |J zs] eqn:Ez; try discriminate.
            + assert (active IF FV sh R g None = true).
              { unfold active. apply existsb_exists. exists z. split; [apply fcomp|]. rewrite Rz, Ez. reflexivity. }
              congruence.
            + assert (existsb (fun J => active IF FV sh R g (Some J)) (fenum IF) = true).
              { apply existsb_exists. exists J. split; [apply fcomp|]. unfold active. apply existsb_exists. exists z.
                split; [apply fcomp|]. rewrite Rz, Ez. simpl. rewrite (decI_refl IF). reflexivity. }
              congruence. }
        set (sig := Build_SpaceMethodSignature M (scheme.(MInput) m) (fun i => tvar (V := V) (emb (inl (inr (existT _ i (nself (args i))))))) (tvar (V := V) (emb (inl (inl (inl tt)))))).
        refine (ceinvoke (space := M) r m args (tvar g) sig _ _ _).
        -- apply cmunreachable. simpl. rewrite UXg. exact trueS.
        -- exact Dr.
        -- exact Da.
  - (* object *)
    simpl in HG. apply GIn_app in HG. destruct HG as [HGo HG]. apply GIn_app in HG. destruct HG as [HGb HGi].
    pose proof (GIn_concat _ HGb) as HGb'. pose proof (GIn_concat _ HGi) as HGi'. clear HGb HGi.
    set (O := emb (inl (inl (inl (inr tt))))).
    set (a := fun p => tvar (V := V) (emb (inl (inl (inr p))))).
    set (sigs := fun m (c: SCSetContains ms m) => Build_SpaceMethodSignature M (scheme.(MInput) m) (fun k => tvar (V := V) (emb (inl (inr (existT _ (sexist m c) (inl (inr k))))))) (tvar (V := V) (emb (inl (inr (existT _ (sexist m c) (inr tt))))))).
    assert (Hc: forall m, SCSetContains (imethods I0) m -> SCSetContains ms m).
    { intros m c'. pose proof (HGi' _ (in_map _ _ (sexist m c') (fcomp (fin_SCSet (imethods I0)) (sexist m c')))) as H.
      simpl in H. destruct (sccontains_dec ms m) as [c|nc]; [exact c|].
      exfalso. destruct H as [_ [H _]]. simpl in H. apply (not_U_shaped O).
      - unfold O. rewrite (Hsh (inl (inl (inl (inr tt))))). reflexivity.
      - apply (cl_baseU _ _ _ _ _ _ _ _ HC). apply H. left; reflexivity. }
    assert (Hfl: forall u (embq: UPos u -> V), (forall q, sh (embq q) = ushape u (fun p => emb (inl (inl (inr p)))) embq q) ->
              Lm (tvar (unode u (fun p => emb (inl (inl (inr p)))) embq)) (tsubst (space := M) a u)
           /\ Lm (tsubst (space := M) a u) (tvar (unode u (fun p => emb (inl (inl (inr p)))) embq))).
    { intros u embq Hq. apply flat_sound; [| exact Hq]. intro v. split; apply Lm_refl. }
    apply (cesub (space := M) _ (tiface I0 a)).
    + refine (ceobject (space := M) I0 ms bodies a sigs _ _).
      * refine (Build_SubSpaceBodySignature M (Build_SpaceBodySignature M ms sigs) (bssubst (space := M) a (uisbody (hinterface hierarchy I0))) Hc _). intros m c'. simpl.
        pose proof (HGi' _ (in_map _ _ (sexist m c') (fcomp (fin_SCSet (imethods I0)) (sexist m c')))) as H.
        simpl in H. destruct (sccontains_dec ms m) as [c|nc].
        -- destruct H as [H _]. pose proof (incl_R _ H) as H0. clear H. rename H0 into H. simpl in H. constructor.
           ++ intro k. apply msub. eapply Lm_trans; [| apply Lm_R, H; apply in_or_app; left; apply in_map_iff; exists k; split; [reflexivity| apply fcomp]].
              apply Hfl. intro q. apply (Hsh (inr (existT _ (sexist m c') (inl (existT _ k q))))).
           ++ apply msub. eapply Lm_trans; [apply Lm_R, H; apply in_or_app; right; left; reflexivity|].
              apply Hfl. intro q. apply (Hsh (inr (existT _ (sexist m c') (inr q)))).
        -- destruct (nc (Hc m c')).
      * intros m c. pose proof (HGb' _ (in_map _ _ (sexist m c) (fcomp (fin_SCSet ms) (sexist m c)))) as H.
        simpl in H. apply GIn_app in H. destruct H as [H1 H2].
        apply (cesub (space := M) _ (tvar (emb (inl (inr (existT _ (sexist m c) (inl (inl (nself (bodies m c)))))))))).
        -- apply (IHb m c (fun x => emb (inl (inr (existT _ (sexist m c) (inl (inl x))))))
                     (fun s => match s with inl k => emb (inl (inr (existT _ (sexist m c) (inl (inr k))))) | inr i => ctx i end)).
           ++ intros [k|i]; simpl; [reflexivity| apply Hctx].
           ++ intro n. apply (Hsh (inl (inr (existT _ (sexist m c) (inl (inl n)))))).
           ++ exact H1.
        -- apply msub, Lm_R. destruct H2 as [H2 _]. apply (incl_R _ H2). left; reflexivity.
    + apply msub. apply (Lm_trans _ (tvar O)).
      * apply (Le_shaped IF FV sh B BU G R U HC). apply (Hsh (inl (inl (inl (inr tt))))).
      * apply Lm_R. destruct HGo as [H _]. apply (incl_R _ H). left; reflexivity.
Qed.

End Sound.


Section CompleteC.

Context (IF: Fin scheme.(Interface)) (PF: forall I, Fin (scheme.(IParameter) I)) (MF: forall m, Fin (scheme.(MInput) m)).
Context {V: Type} (S: TypeSpace) `{SI: SSet scheme.(Interface)} (Cons: ConsistentTypeSpace S).

Notation ST := S.(SpaceType).
Notation Sub := S.(SubSpaceType).

Definition GraphOK (iota: V -> ST) (g: Graph (V := V)): SProp
:= andS (forall a b, In (a, b) (gb g) -> Sub (iota a) (iota b))
        (andS (forall x, In x (gu g) -> S.(UnReachable) (iota x))
              (forall gd, In gd (gg g) -> GuardOK S iota gd)).

Lemma GraphOK_app iota g g': GraphOK iota g -> GraphOK iota g' -> GraphOK iota (gapp g g').
Proof.
  intros [H1 [H2 H3]] [H1' [H2' H3']]. constructor; [|constructor]; simpl.
  - intros a b I. apply in_app_or in I. destruct I; auto.
  - intros x I. apply in_app_or in I. destruct I; auto.
  - intros x I. apply in_app_or in I. destruct I; auto.
Qed.

Lemma GraphOK_concat iota l: (forall g, In g l -> GraphOK iota g) -> GraphOK iota (gconcat l).
Proof.
  induction l as [|g l IH]; intro H.
  - constructor; [|constructor]; simpl; intros; contradiction.
  - simpl. apply GraphOK_app; [apply H; left; reflexivity| apply IH; intros; apply H; right; auto].
Qed.

Lemma tr a b c: Sub a b -> Sub b c -> Sub a c.
Proof. apply S.(ssttrans). Qed.

Lemma eq_sub (x y: ST): x = y -> Sub x y.
Proof. intro e. rewrite e. apply S.(sstrefl). Qed.

Lemma sub_l (x x' y: ST): x = x' -> Sub x' y -> Sub x y.
Proof. intro e. rewrite e. auto. Qed.
Lemma sub_r (x y y': ST): y = y' -> Sub x y' -> Sub x y.
Proof. intro e. rewrite e. auto. Qed.
Lemma sub_r_inv (x y y': ST): y = y' -> Sub x y -> Sub x y'.
Proof. intro e. rewrite e. auto. Qed.
Lemma unr_l (x x': ST): x = x' -> S.(UnReachable) x' -> S.(UnReachable) x.
Proof. intro e. rewrite e. auto. Qed.

Lemma iface_eq I (g h: scheme.(IParameter) I -> ST): (forall p, g p = h p) -> Sub (S.(stinterface) I g) (S.(stinterface) I h).
Proof.
  intro E. apply S.(sstvariance). intro p. rewrite (E p). destruct (uisvariance (hinterface hierarchy I) p); apply S.(sstrefl).
Qed.

Lemma uval_node {Var: Type} (u: UserType Var) (vr: Var -> V) (embq: UPos u -> V) (iota: V -> ST) (f: Var -> ST):
  (forall q, iota (embq q) = uval u f q) -> (forall v, iota (vr v) = f v) -> iota (unode u vr embq) = tsubst f u.
Proof. intros H1 H2. destruct u as [v| |I0 a]; simpl; [apply H2| apply (H1 tt)| apply (H1 (inl tt))]. Qed.

Lemma ushape_ok {Var: Type} (u: UserType Var) (vr: Var -> V) (iota: V -> ST) (f: Var -> ST):
  (forall v, iota (vr v) = f v) ->
  forall embq: UPos u -> V, (forall q, iota (embq q) = uval u f q) -> forall q, ShapeOK S iota (ushape u vr embq q) (iota (embq q)).
Proof.
  intro Hv. induction u as [v| |I0 a IH]; intros embq Hq q.
  - destruct q.
  - destruct q. simpl. rewrite (Hq tt). simpl. constructor; apply S.(sstrefl).
  - destruct q as [[]|[p q]].
    + simpl. assert (E: forall p, tsubst f (a p) = iota (unode (a p) vr (fun q => embq (inr (existT _ p q))))).
      { intro p. symmetry. apply uval_node; [| exact Hv]. intro q. apply (Hq (inr (existT _ p q))). }
      constructor.
      * eapply tr; [apply eq_sub, (Hq (inl tt))|]. simpl. apply iface_eq. intro p. apply E.
      * eapply tr; [|apply eq_sub; symmetry; apply (Hq (inl tt))]. simpl. apply iface_eq. intro p. symmetry. apply E.
    + apply (IH p (fun q => embq (inr (existT _ p q)))). intro q'. apply (Hq (inr (existT _ p q'))).
Qed.

Definition jsel (J0: scheme.(Interface)) (a: scheme.(IParameter) J0 -> ST) (J: scheme.(Interface)): scheme.(IParameter) J -> ST
:= match fdec IF J0 J with
   | left e => eq_rect J0 (fun J => scheme.(IParameter) J -> ST) a J e
   | right _ => fun _ => S.(stany)
   end.

Lemma jsel_self J0 a: jsel J0 a J0 = a.
Proof. unfold jsel. destruct (fdec IF J0 J0) as [e|n]; [|congruence]. rewrite (UIP_dec (fdec IF) e eq_refl). reflexivity. Qed.

Definition inv_val {Input: Sort} (r: Expression Input) m (args: scheme.(MInput) m -> Expression Input)
  (ir: Node r -> ST) (f: forall i, Node (args i) -> ST) (selfv: ST) (jv: forall J, scheme.(IParameter) J -> ST)
  : Node (einvoke r m args) -> ST
:= fun n => match n with
   | inl (inl (inl _)) => selfv
   | inl (inl (inr n')) => ir n'
   | inl (inr (existT _ i n')) => f i n'
   | inr (existT _ J jn) => match jn with
       | inl (inl _) => S.(stinterface) J (jv J)
       | inl (inr p) => jv J p
       | inr (existT _ c sp) => sigval J m (sprop c) (jv J) sp
       end
   end.

Definition obj_val {Input: Sort} I0 ms (bodies: forall m, SCSetContains ms m -> Expression (cons (scheme.(MInput) m) Input))
  (a: scheme.(IParameter) I0 -> ST) (sigs: forall m, SCSetContains ms m -> SpaceMethodSignature S (scheme.(MInput) m))
  (f: forall mc: SigS (SCSetContains ms), Node (bodies (sval mc) (sprop mc)) -> ST)
  : Node (eobject I0 ms bodies) -> ST
:= fun n => match n with
   | inl (inl (inl (inl _))) => S.(stinterface) I0 a
   | inl (inl (inl (inr _))) => S.(stinterface) I0 a
   | inl (inl (inr p)) => a p
   | inl (inr (existT _ mc (inl (inl n')))) => f mc n'
   | inl (inr (existT _ mc (inl (inr k)))) => (sigs (sval mc) (sprop mc)).(smsinput) k
   | inl (inr (existT _ mc (inr _))) => (sigs (sval mc) (sprop mc)).(smsresult)
   | inr (existT _ mc sp) => sigval I0 (sval mc) (sprop mc) a sp
   end.

Definition CompOK {Input: Sort} (dctx: SortElimination ST Input) (e: Expression Input) (t: ST) (ie: Node e -> ST): SProp
:= andS (Sub (ie (nself e)) t)
        (forall (emb: Node e -> V) (ctx: SumSort Input -> V) (iota: V -> ST),
           (forall n, iota (emb n) = ie n) ->
           (forall i, Sub (iota (ctx i)) (apply_elimination dctx i)) ->
           andS (forall n, ShapeOK S iota (shape_of e emb n) (iota (emb n)))
                (GraphOK iota (compile IF MF e emb ctx))).

Lemma compile_complete {Input: Sort} (dctx: SortElimination ST Input) (e: Expression Input) (t: ST):
  CheckExpression S dctx e t -> exS (CompOK dctx e t).
Proof.
  intro H. induction H as [Input dctx e t t' H IH Hs
                         | Input dctx i
                         | Input dctx r m args tr0 sig HM Hr IHr Hargs IHargs
                         | Input dctx I0 ms bodies a sigs Hsub Hb IHb].
  - destruct IH as [ie [H1 H2]]. apply (exS_intro _ ie). constructor; [eapply tr; eauto| exact H2].
  - apply (exS_intro _ (fun _ => apply_elimination dctx i)). constructor; [apply S.(sstrefl)|].
    intros emb ctx iota Hag Hctx. constructor.
    + intro n. exact trueS.
    + constructor; [|constructor]; simpl.
      * intros x y [E|[]]. inversion E; subst. apply (sub_r _ _ _ (Hag tt)). apply Hctx.
      * intros x [].
      * intros x [].
  - (* invoke *)
    destruct IHr as [ir [Hr1 Hr2]].
    pose proof (fchoice (MF m) (B := fun i => Node (args i) -> ST) (fun _ _ => S.(stany))
                 (fun i ia => CompOK dctx (args i) (smsinput sig i) ia) IHargs) as Hf.
    destruct Hf as [f Hf].
    assert (Gen: forall (selfv: ST) (jv: forall J, scheme.(IParameter) J -> ST),
      Sub selfv (smsresult sig) ->
      (forall emb: Node (einvoke r m args) -> V, forall iota: V -> ST,
        (forall n, iota (emb n) = inv_val r m args ir f selfv jv n) ->
        forall gd, In gd (gg (mkGraph [] [] ((emb (inl (inl (inr (nself r)))), None, ([], [emb (inl (inl (inr (nself r))))]))
         :: map (fun J => (emb (inl (inl (inr (nself r)))), Some J,
              match sccontains_dec (imethods J) m with
              | sbleftS c =>
                  ((emb (inl (inl (inr (nself r)))), emb (inr (existT _ J (inl (inl tt)))))
                   :: map (fun i => (emb (inl (inr (existT _ i (nself (args i))))),
                                     signode_in J m c (fun p => emb (inr (existT _ J (inl (inr p))))) (fun q => emb (inr (existT _ J (inr (existT _ (sexist tt c) q))))) i)) (fenum (MF m))
                   ++ [(signode_res J m c (fun p => emb (inr (existT _ J (inl (inr p))))) (fun q => emb (inr (existT _ J (inr (existT _ (sexist tt c) q))))), emb (inl (inl (inl tt))))],
                   [])
              | sbrightS _ => ([], [emb (inl (inl (inr (nself r))))])
              end)) (fenum IF)))) -> GuardOK S iota gd) ->
      exS (CompOK dctx (einvoke r m args) (smsresult sig))).
    { intros selfv jv Hself Hguards. apply (exS_intro _ (inv_val r m args ir f selfv jv)).
      constructor; [exact Hself|]. intros emb ctx iota Hag Hctx. constructor.
      - intro n. destruct n as [[[[]|n]|[i n]]|[J [[[]|p]|[c sp]]]]; simpl.
        + exact trueS.
        + destruct (Hr2 (fun x => emb (inl (inl (inr x)))) ctx iota (fun n => Hag (inl (inl (inr n)))) Hctx) as [Hs _]. apply Hs.
        + destruct (Hf i) as [_ Hfi]. destruct (Hfi (fun x => emb (inl (inr (existT _ i x)))) ctx iota (fun n => Hag (inl (inr (existT _ i n)))) Hctx) as [Hs _]. apply Hs.
        + constructor; [apply (sub_l _ _ _ (Hag (inr (existT _ J (inl (inl tt))))))| apply (sub_r _ _ _ (Hag (inr (existT _ J (inl (inl tt))))))]; simpl; apply iface_eq; intro p; [symmetry|]; apply (Hag (inr (existT _ J (inl (inr p))))).
        + exact trueS.
        + destruct sp as [[i q]|q]; simpl.
          * refine (ushape_ok _ _ iota (jv J) _ (fun q' => emb (inr (existT _ J (inr (existT _ c (inl (existT _ i q'))))))) _ q).
            -- intro p. apply (Hag (inr (existT _ J (inl (inr p))))).
            -- intro q'. apply (Hag (inr (existT _ J (inr (existT _ c (inl (existT _ i q'))))))).
          * refine (ushape_ok _ _ iota (jv J) _ (fun q' => emb (inr (existT _ J (inr (existT _ c (inr q')))))) _ q).
            -- intro p. apply (Hag (inr (existT _ J (inl (inr p))))).
            -- intro q'. apply (Hag (inr (existT _ J (inr (existT _ c (inr q')))))).
      - simpl. apply GraphOK_app; [|apply GraphOK_app].
        + destruct (Hr2 (fun x => emb (inl (inl (inr x)))) ctx iota (fun n => Hag (inl (inl (inr n)))) Hctx) as [_ Hg]. exact Hg.
        + apply GraphOK_concat. intros g Ig. apply in_map_iff in Ig. destruct Ig as [i [Ei _]]. subst g.
          destruct (Hf i) as [_ Hfi]. destruct (Hfi (fun x => emb (inl (inr (existT _ i x)))) ctx iota (fun n => Hag (inl (inr (existT _ i n)))) Hctx) as [_ Hg]. exact Hg.
        + constructor; [|constructor].
          * intros ? ? [].
          * intros ? [].
          * apply Hguards; auto. }
    destruct HM as [tr0 sig Hu| J0 a c].
    + apply (Gen (smsresult sig) (fun _ _ => S.(stany)) (S.(sstrefl) _)).
      intros emb iota Hag gd Igd. simpl in Igd. destruct Igd as [Egd|Igd].
      * subst gd. unfold GuardOK; simpl. intro Ha. constructor; simpl.
        -- intros ? ? [].
        -- intros x [Ex|[]]. subst x. apply (unr_l _ _ (Hag (inl (inl (inr (nself r)))))). simpl.
           exact (S.(sstur) _ _ Hr1 Hu).
      * apply in_map_iff in Igd. destruct Igd as [J [Egd _]]. subst gd. unfold GuardOK; simpl. intros b Hb.
        apply (sub_r_inv _ _ _ (Hag (inl (inl (inr (nself r)))))) in Hb. simpl in Hb.
        destruct (Cons.(ctsinterfaceunreachable) J b (S.(sstur) _ _ (tr _ _ _ Hb Hr1) Hu)).
    + pose proof (Gen (smsresult (mssubst a (ifsig J0 m c))) (jsel J0 a) (S.(sstrefl) _)) as G. apply G. clear G.
      intros emb iota Hag gd Igd. simpl in Igd. destruct Igd as [Egd|Igd].
      * subst gd. unfold GuardOK; simpl. intro Ha.
        apply (sub_r_inv _ _ _ (Hag (inl (inl (inr (nself r)))))) in Ha. simpl in Ha.
        destruct (Cons.(ctsanyinterface) J0 a (tr _ _ _ Ha Hr1)).
      * apply in_map_iff in Igd. destruct Igd as [J [Egd _]]. subst gd. unfold GuardOK; simpl. intros b Hb.
        apply (sub_r_inv _ _ _ (Hag (inl (inl (inr (nself r)))))) in Hb. simpl in Hb.
        pose proof (eqS_to_eq (fdec IF) (Cons.(ctsinterface) J b J0 a (tr _ _ _ Hb Hr1)).(proj1_exSS)) as e.
        subst J. clear b Hb.
        assert (Hj: forall p, iota (emb (inr (existT _ J0 (inl (inr p))))) = a p).
        { intro p. etransitivity; [apply (Hag (inr (existT _ J0 (inl (inr p)))))|]. simpl. rewrite jsel_self. reflexivity. }
        destruct (sccontains_dec (imethods J0) m) as [c'|nc]; [|destruct (nc c)].
        constructor; simpl.
        -- intros x y Ixy. destruct Ixy as [Exy|Ixy].
           ++ inversion Exy; subst x y. apply (sub_l _ _ _ (Hag (inl (inl (inr (nself r)))))). apply (sub_r _ _ _ (Hag (inr (existT _ J0 (inl (inl tt)))))). simpl.
              rewrite jsel_self. exact Hr1.
           ++ apply in_app_or in Ixy. destruct Ixy as [Ixy|[Exy|[]]].
              ** apply in_map_iff in Ixy. destruct Ixy as [i [Exy _]]. inversion Exy; subst x y.
                 apply (sub_l _ _ _ (Hag (inl (inr (existT _ i (nself (args i))))))). simpl.
                 unfold signode_in. rewrite (uval_node _ _ _ iota a).
                 --- destruct (Hf i) as [Hfi _]. exact Hfi.
                 --- intro q. etransitivity; [apply (Hag (inr (existT _ J0 (inr (existT _ (sexist tt c') (inl (existT _ i q)))))))|]. simpl.
                     rewrite jsel_self. reflexivity.
                 --- exact Hj.
              ** inversion Exy; subst x y. apply (sub_r _ _ _ (Hag (inl (inl (inl tt))))). simpl.
                 unfold signode_res. rewrite (uval_node _ _ _ iota a).
                 --- apply S.(sstrefl).
                 --- intro q. etransitivity; [apply (Hag (inr (existT _ J0 (inr (existT _ (sexist tt c') (inr q))))))|]. simpl.
                     rewrite jsel_self. reflexivity.
                 --- exact Hj.
        -- intros x [].
  - (* object *)
    pose proof (fchoice (fin_SCSet ms) (B := fun mc => Node (bodies (sval mc) (sprop mc)) -> ST) (fun _ _ => S.(stany))
                 (fun mc ib => CompOK (pair_elimination (smsinput (sigs (sval mc) (sprop mc))) dctx) (bodies (sval mc) (sprop mc)) (smsresult (sigs (sval mc) (sprop mc))) ib)
                 (fun mc => IHb (sval mc) (sprop mc))) as Hf.
    destruct Hf as [f Hf].
    apply (exS_intro _ (obj_val I0 ms bodies a sigs f)). constructor; [apply S.(sstrefl)|].
    intros emb ctx iota Hag Hctx.
    assert (Hbody: forall mc: SigS (SCSetContains ms),
      andS (forall n, ShapeOK S iota (shape_of (bodies (sval mc) (sprop mc)) (fun x => emb (inl (inr (existT _ mc (inl (inl x)))))) n) (iota (emb (inl (inr (existT _ mc (inl (inl n))))))))
           (GraphOK iota (compile IF MF (bodies (sval mc) (sprop mc)) (fun x => emb (inl (inr (existT _ mc (inl (inl x))))))
                   (fun s => match s with inl k => emb (inl (inr (existT _ mc (inl (inr k))))) | inr i => ctx i end)))).
    { intro mc. destruct (Hf mc) as [_ Hfm]. apply Hfm.
      - intro n. apply (Hag (inl (inr (existT _ mc (inl (inl n)))))).
      - intros [k|i]; simpl.
        + apply eq_sub, (Hag (inl (inr (existT _ mc (inl (inr k)))))).
        + apply Hctx. }
    assert (Ha: forall p, iota (emb (inl (inl (inr p)))) = a p) by (intro p; apply (Hag (inl (inl (inr p))))).
    constructor.
    + intro n. destruct n as [[[[[]|[]]|p]|[mc [[n|k]|[]]]]|[mc sp]]; simpl.
      * exact trueS.
      * constructor; [apply (sub_l _ _ _ (Hag (inl (inl (inl (inr tt))))))| apply (sub_r _ _ _ (Hag (inl (inl (inl (inr tt))))))]; simpl; apply iface_eq; intro p; [symmetry|]; apply Ha.
      * exact trueS.
      * destruct (Hbody mc) as [Hs _]. apply Hs.
      * exact trueS.
      * exact trueS.
      * destruct sp as [[i q]|q]; simpl.
        -- refine (ushape_ok _ _ iota a Ha (fun q' => emb (inr (existT _ mc (inl (existT _ i q'))))) _ q). intro q'. apply (Hag (inr (existT _ mc (inl (existT _ i q'))))).
        -- refine (ushape_ok _ _ iota a Ha (fun q' => emb (inr (existT _ mc (inr q')))) _ q). intro q'. apply (Hag (inr (existT _ mc (inr q')))).
    + simpl. apply GraphOK_app; [|apply GraphOK_app].
      * constructor; [|constructor]; simpl.
        -- intros x y [E|[]]. inversion E; subst x y.
           apply (sub_l _ _ _ (Hag (inl (inl (inl (inr tt)))))). apply (sub_r _ _ _ (Hag (inl (inl (inl (inl tt)))))). apply S.(sstrefl).
        -- intros ? [].
        -- intros ? [].
      * apply GraphOK_concat. intros g Ig. apply in_map_iff in Ig. destruct Ig as [mc [Eg _]]. subst g.
        destruct (Hbody mc) as [_ Hg]. apply GraphOK_app; [exact Hg|].
        constructor; [|constructor]; simpl.
        -- intros x y [E|[]]. inversion E; subst x y.
           apply (sub_l _ _ _ (Hag (inl (inr (existT _ mc (inl (inl (nself (bodies (sval mc) (sprop mc)))))))))). apply (sub_r _ _ _ (Hag (inl (inr (existT _ mc (inr tt)))))).
           simpl. destruct (Hf mc) as [Hfm _]. exact Hfm.
        -- intros ? [].
        -- intros ? [].
      * apply GraphOK_concat. intros g Ig. apply in_map_iff in Ig. destruct Ig as [mc' [Eg _]]. subst g.
        destruct mc' as [m c']. simpl.
        pose proof (Hsub.(ssbsmethod) m c') as Hm.
        destruct (sccontains_dec ms m) as [c|nc]; [| destruct (nc (Hsub.(ssbsmethods) m c'))].
        constructor; [|constructor]; simpl.
        -- intros x y Ixy. apply in_app_or in Ixy. destruct Ixy as [Ixy|[Exy|[]]].
           ++ apply in_map_iff in Ixy. destruct Ixy as [k [Exy _]]. inversion Exy; subst x y.
              apply (sub_r _ _ _ (Hag (inl (inr (existT _ (sexist m c) (inl (inr k))))))). simpl.
              unfold signode_in. rewrite (uval_node _ _ _ iota a).
              ** exact (Hm.(ssmsinput) k).
              ** intro q. apply (Hag (inr (existT _ (sexist m c') (inl (existT _ k q))))).
              ** exact Ha.
           ++ inversion Exy; subst x y.
              apply (sub_l _ _ _ (Hag (inl (inr (existT _ (sexist m c) (inr tt)))))). simpl.
              unfold signode_res. rewrite (uval_node _ _ _ iota a).
              ** exact (Hm.(ssmsresult)).
              ** intro q. apply (Hag (inr (existT _ (sexist m c') (inr q)))).
              ** exact Ha.
        -- intros ? [].
        -- intros ? [].
Qed.

End CompleteC.


Definition sign_dec (s s': Sign): {s = s'} + {s <> s'}.
Proof. decide equality. Defined.

Definition uv_inv {Var: Type} {var: Var -> Sign} {u: UserType Var} {s: Sign} (H: UserVariance var u s)
  : match u with
    | utvariable v => eqS (var v) s
    | utany => TrueS
    | utinterface I0 a => forall p, UserVariance var (a p) (multiply s ((hierarchy.(hinterface) I0).(uisvariance) p))
    end
:= match H in UserVariance _ u s return
     match u with
     | utvariable v => eqS (var v) s
     | utany => TrueS
     | utinterface I0 a => forall p, UserVariance var (a p) (multiply s ((hierarchy.(hinterface) I0).(uisvariance) p))
     end
   with
   | uvvariable v => eqS_refl _
   | uvany _ => trueS
   | uvinterface I0 a s Hs => Hs
   end.

Section HV.
Context (IF: Fin scheme.(Interface)) (PF: forall I, Fin (scheme.(IParameter) I)) (MF: forall m, Fin (scheme.(MInput) m)).

Fixpoint uv_dec {Var: Type} (var: Var -> Sign) (u: UserType Var) (s: Sign) {struct u}: DeciderS (UserVariance var u s)
:= match u as u return DeciderS (UserVariance var u s) with
   | utvariable v =>
       match sign_dec (var v) s with
       | left e => sbleftS (match e in _ = s' return UserVariance var (utvariable v) s' with eq_refl => uvvariable v end)
       | right ne => sbrightS (fun H: UserVariance var (utvariable v) s => false_falseS (ne (eqS_to_eq sign_dec (uv_inv H))))
       end
   | utany => sbleftS (uvany s)
   | utinterface I0 a =>
       match dec_forall (PF I0) (fun p => UserVariance var (a p) (multiply s ((hierarchy.(hinterface) I0).(uisvariance) p)))
                        (fun p => uv_dec var (a p) _) with
       | sbleftS H => sbleftS (uvinterface I0 a s H)
       | sbrightS n => sbrightS (fun H: UserVariance var (utinterface I0 a) s => n (uv_inv H))
       end
   end.

Definition hv_dec: DeciderS HierarchyV.
Proof.
  assert (D: forall I, DeciderS (UserInterfaceSignatureV (hierarchy.(hinterface) I))).
  { intro I. set (sig := hierarchy.(hinterface) I).
    assert (DM: forall mc: SigS (SCSetContains sig.(uisbody).(ubsmethods)),
               DeciderS (UserMethodSignatureV (sig.(uisbody).(ubsmethod) (sval mc) (sprop mc)) sig.(uisvariance))).
    { intro mc. set (ms := sig.(uisbody).(ubsmethod) (sval mc) (sprop mc)).
      destruct (dec_forall (MF (sval mc)) (fun i => UserVariance sig.(uisvariance) (ms.(umsinput) i) negative)
                  (fun i => uv_dec _ _ _)) as [Hi|Hi].
      - destruct (uv_dec sig.(uisvariance) ms.(umsresult) positive) as [Hr|Hr].
        + left. exact {| umsinputv := Hi; umsresultv := Hr |}.
        + right. intro H. exact (Hr H.(umsresultv)).
      - right. intro H. exact (Hi H.(umsinputv)). }
    destruct (dec_forall (fin_SCSet sig.(uisbody).(ubsmethods)) _ DM) as [H|H].
    - left. constructor. constructor. intros m c. exact (H (sexist m c)).
    - right. intro H'. apply H. intro mc. exact (H'.(uisbodyv).(ubsmethodv) (sval mc) (sprop mc)). }
  destruct (dec_forall IF _ D) as [H|H].
  - left. constructor. exact H.
  - right. intro H'. exact (H H'.(hinterfacev)).
Defined.

End HV.

Theorem programv_decider
      {Interface_Finite: Finite scheme.(Interface)}
      {IParameter_Finite: forall interface: scheme.(Interface), Finite (scheme.(IParameter) interface)}
      {MInput_Finite: forall method: scheme.(Method), Finite (scheme.(MInput) method)}
      (program: Program)
    : DeciderS (ProgramV program).
Proof.
  pose (IF := fin_Finite scheme.(Interface)).
  pose (PF := fun I => fin_Finite (scheme.(IParameter) I)).
  pose (MF := fun m => fin_Finite (scheme.(MInput) m)).
  pose (pe := program.(pexpression)). pose (pt := program.(ptype)).
  pose (FV := fin_sum (fin_node IF PF MF pe) (fin_UPos PF pt)).
  pose (sh := fun x: (Node pe + UPos pt)%type => match x with inl n => shape_of pe inl n | inr q => ushape pt emptye inr q end).
  pose (GG := gapp (compile IF MF pe inl emptye) (mkGraph [(inl (nself pe), unode pt emptye inr)] [] [])).
  destruct (hv_dec IF PF MF) as [hv|nhv]; [| right; intro P; exact (nhv P.(phierarchyv))].
  destruct (consistentb IF FV sh (final IF PF FV sh (gb GG) (gu GG) (gg GG))) eqn:EC.
  - left. pose proof (final_closed IF PF FV sh (gb GG) (gu GG) (gg GG) EC) as HC.
    set (R := fst (final IF PF FV sh (gb GG) (gu GG) (gg GG))) in HC.
    set (U := snd (final IF PF FV sh (gb GG) (gu GG) (gg GG))) in HC.
    constructor; [exact hv|].
    refine (ex_introSSS (M IF PF FV sh (gb GG) (gu GG) (gg GG) R U HC) _ _).
    + apply model_consistent.
    + assert (Hin: incl (gb (compile IF MF pe inl emptye)) (gb GG) /\ incl (gu (compile IF MF pe inl emptye)) (gu GG) /\ incl (gg (compile IF MF pe inl emptye)) (gg GG)).
      { unfold GG; simpl. split; [|split]; apply incl_appl, incl_refl. }
      pose proof (compile_sound IF PF MF FV sh (gb GG) (gu GG) (gg GG) R U HC pe inl emptye nil_elimination
                    (fun i => match i with end) (fun n => eq_refl) Hin) as D.
      apply (cesub _ _ _ D). apply sqS.
      apply (Le_trans IF FV sh (gb GG) (gu GG) (gg GG) R U HC (tvar (V := (Node pe + UPos pt)%type) (unode pt emptye inr))).
      * constructor. apply (cl_base _ _ _ _ _ _ _ _ HC). unfold GG; simpl. apply in_or_app. right. left. reflexivity.
      * refine (proj1 (flat_sound IF PF FV sh (gb GG) (gu GG) (gg GG) R U HC pt emptye emptye _ inr _)).
        -- intros [].
        -- intro q. reflexivity.
  - right. intro P. destruct P as [_ [S Cons Chk]].
    destruct (compile_complete IF MF (V := (Node pe + UPos pt)%type) S Cons nil_elimination pe _ Chk) as [ie [H1 H2]].
    pose (iota := fun x: (Node pe + UPos pt)%type => match x with inl n => ie n | inr q => uval pt emptye q end).
    destruct (H2 inl emptye iota (fun n => eq_refl) (fun i => match i with end)) as [Hs [Hb [Hu Hg]]].
    refine (engine_complete IF PF FV sh (gb GG) (gu GG) (gg GG) S Cons iota _ _ _ _ EC).
    + intros [n|q].
      * apply Hs.
      * refine (ushape_ok S pt emptye iota emptye _ inr _ q).
        -- intros [].
        -- intro q'. reflexivity.
    + intros a b I. unfold GG in I; simpl in I. apply in_app_or in I. destruct I as [I|[E|[]]].
      * apply Hb, I.
      * inversion E; subst a b. simpl.
        apply (sub_r S _ _ _ (uval_node S pt emptye inr iota emptye (fun q => eq_refl) (fun v => match v with end))).
        exact H1.
    + intros x I. unfold GG in I; simpl in I. rewrite app_nil_r in I. apply Hu, I.
    + intros g I. unfold GG in I; simpl in I. rewrite app_nil_r in I. apply Hg, I.
Qed.
