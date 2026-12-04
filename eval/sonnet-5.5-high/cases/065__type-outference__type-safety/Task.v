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

Inductive exTS {T: Type} {P: T -> SProp}: SProp
:= ex_introTS (t: T) (p: P t).

Arguments exTS [_] _.

Notation "'existsTS' x .. y , p" := (exTS (fun x => .. (exTS (fun y => p)) ..))
  (at level 200, x binder, right associativity,
   format "'[' 'existsTS' '/ ' x .. y , '/ ' p ']'")
  : type_scope.

Record exSS {P: SProp} {P': P -> SProp}: SProp := ex_introSS
{ proj1_exSS: P;
  proj2_exSS: P' proj1_exSS;
}.

Arguments exSS [_] _.

Notation "'existsSS' x .. y , p" := (exSS (fun x => .. (exSS (fun y => p)) ..))
  (at level 200, x binder, right associativity,
   format "'[' 'existsSS' '/ ' x .. y , '/ ' p ']'")
  : type_scope.

Inductive FalseS: SProp
:=.

Inductive TrueS: SProp
:= trueS.

Record AndS {F S: SProp}: SProp := conjS
{ proj1_AndS: F;
  proj2_AndS: S;
}.

Arguments AndS : clear implicits.

Inductive OrS {L R: SProp}: SProp
:= oleftS (l: L)
 | orightS (r: R).

Arguments OrS : clear implicits.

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

Definition sume {L R: Type} {K: Type} (kl: L -> K) (kr: R -> K) (s: sum L R): K
:= match s with
   | inl l => kl l
   | inr r => kr r
   end.

Definition sum_mapr {L R R': Type} (rmap: R -> R') (s: sum L R): sum L R'
:= match s with
   | inl l => inl l
   | inr r => inr (rmap r)
   end.

Require Import List.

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

Inductive BPath: Type
:= bend
 | bfirst (path: BPath)
 | bsecond (path: BPath).

Class SubCountable (T: Type) :=
{ scpath: T -> BPath;
  scpath_inj: forall [t t': T], scpath t = scpath t' -> eq t t'
}.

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

Definition sortl {T : Type} {s: Sort}: T -> SumSort (cons T s)
:= inl.

Definition sortr {T : Type} {s: Sort}: SumSort s -> SumSort (cons T s)
:= inr.

Definition sorte {T: Type} {s: Sort} {K: Type}: (T -> K) -> (SumSort s -> K) -> SumSort (cons T s) -> K
:= sume.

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

Definition AExpression (Input: Sort): Type
:= forall Input': Sort, (SumSort Input -> SumSort Input') -> Expression Input'.

Definition econcretize {Input: Sort} (expression: AExpression Input): Expression Input
:= expression Input (fun input => input).

Definition eabstract: forall {Input: Sort}, Expression Input -> AExpression Input
:= fix eabstract {Input: Sort} (expression: Expression Input): AExpression Input
:= match expression with
   | einput input => fun Input' naming => einput (naming input)
   | einvoke receiver method arguments => fun Input' naming => einvoke (eabstract receiver Input' naming) method (fun input => eabstract (arguments input) Input' naming)
   | eobject interface methods bodies => fun Input' naming => eobject interface methods (fun method contains => eabstract (bodies method contains) (cons (scheme.(MInput) method) Input') (sum_mapr naming))
   end.

Definition aesubstitute: forall {Input: Sort}, Expression Input -> forall {Input': Sort}, (SumSort Input -> AExpression Input') -> Expression Input'
:= fix aesubstitute {Input: Sort} (expression: Expression Input): forall Input': Sort, (SumSort Input -> AExpression Input') -> Expression Input'
:= match expression with
   | einput input => fun Input' substitution => econcretize (substitution input)
   | einvoke receiver method arguments => fun Input' substitution => einvoke (aesubstitute receiver Input' substitution) method (fun input => aesubstitute (arguments input) Input' substitution)
   | eobject interface methods bodies => fun Input' substitution => eobject interface methods (fun method contains => aesubstitute (bodies method contains) (cons (scheme.(MInput) method) Input') (sorte (fun input => eabstract (einput (sortl input))) (fun input => fun Input' naming => substitution input Input' (fun input => naming (sortr input)))))
   end.

Definition esubstitute {Input: Sort} (expression: Expression Input) {Input': Sort} (substitution: SumSort Input -> Expression Input'): Expression Input'
:= aesubstitute expression (fun input => eabstract (substitution input)).

Inductive Value {Input: Sort}: Expression Input -> SProp
:= vobject (interface: scheme.(Interface)) (methods: SCSet scheme.(Method)) (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (cons (scheme.(MInput) method) Input)): Value (eobject interface methods bodies).

Inductive StepsTo {Input: Sort}: Expression Input -> Expression Input -> SProp
:= step_receiver
     (receiver receiver': Expression Input)
     (method: scheme.(Method))
     (arguments: scheme.(MInput) method -> Expression Input)
      : StepsTo receiver receiver'
     -> StepsTo (einvoke receiver method arguments) (einvoke receiver' method arguments)
 | step_invoke
     (interface: scheme.(Interface))
     (methods: SCSet scheme.(Method))
     (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (cons (scheme.(MInput) method) Input))
     (method: scheme.(Method))
     (contains: SCSetContains methods method)
     (arguments: scheme.(MInput) method -> Expression Input)
      : StepsTo (einvoke (eobject interface methods bodies) method arguments)
                (esubstitute (bodies method contains) (sorte arguments einput)).

Arguments StepsTo {_} _ _.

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

Lemma safety_eqS_transport {A: Type} (a b: A) (P: A -> SProp): eqS a b -> P a -> P b.
Proof.
  intros e. exact (match e in eqS _ y return P a -> P y with eqS_refl _ => fun x => x end).
Qed.

Lemma safety_eqS_sym {A: Type} (a b: A): eqS a b -> eqS b a.
Proof.
  intros e. exact (match e in eqS _ y return eqS y a with eqS_refl _ => eqS_refl _ end).
Qed.

Section SafetyHelpers.

Variable space: TypeSpace.

Definition ObjInv {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t: space.(SpaceType)): SProp
:= match e with
   | eobject interface methods bodies =>
       existsTS (arguments: scheme.(IParameter) interface -> space.(SpaceType)),
       existsTS (signatures: forall method: scheme.(Method), SCSetContains methods method -> SpaceMethodSignature space (scheme.(MInput) method)),
       AndS (SubSpaceBodySignature (Build_SpaceBodySignature space methods signatures) (bssubst arguments (hierarchy.(hinterface) interface).(uisbody)))
            (AndS (forall method: scheme.(Method), forall contains: SCSetContains methods method, @CheckExpression space _ (pair_elimination (signatures method contains).(smsinput) ctx) (bodies method contains) (signatures method contains).(smsresult))
                  (space.(SubSpaceType) (space.(stinterface) interface arguments) t))
   | _ => TrueS
   end.

Definition InvInv {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t: space.(SpaceType)): SProp
:= match e with
   | einvoke receiver method arguments =>
       existsTS (treceiver: space.(SpaceType)),
       existsTS (signature: SpaceMethodSignature space (scheme.(MInput) method)),
       AndS (CheckMethod method treceiver signature)
            (AndS (@CheckExpression space _ ctx receiver treceiver)
                  (AndS (forall input: scheme.(MInput) method, @CheckExpression space _ ctx (arguments input) (signature.(smsinput) input))
                        (space.(SubSpaceType) signature.(smsresult) t)))
   | _ => TrueS
   end.

Lemma ObjInv_sub {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t t': space.(SpaceType))
  : ObjInv ctx e t -> space.(SubSpaceType) t t' -> ObjInv ctx e t'.
Proof.
  intros H s.
  destruct e as [input | receiver method arguments | interface methods bodies].
  - exact trueS.
  - exact trueS.
  - destruct H as [arguments [signatures [a [b c]]]].
    exact (ex_introTS arguments (ex_introTS signatures (conjS _ _ a (conjS _ _ b (space.(ssttrans) _ _ _ c s))))).
Qed.

Lemma InvInv_sub {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t t': space.(SpaceType))
  : InvInv ctx e t -> space.(SubSpaceType) t t' -> InvInv ctx e t'.
Proof.
  intros H s.
  destruct e as [input | receiver method arguments | interface methods bodies].
  - exact trueS.
  - destruct H as [tr [sg [a [b [c d]]]]].
    exact (ex_introTS tr (ex_introTS sg (conjS _ _ a (conjS _ _ b (conjS _ _ c (space.(ssttrans) _ _ _ d s)))))).
  - exact trueS.
Qed.

Lemma object_inv {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t: space.(SpaceType))
  : @CheckExpression space I ctx e t -> ObjInv ctx e t.
Proof.
  intros H. induction H as [I0 c0 e t t' H IH s | I0 c0 input | I0 c0 ereceiver method einputs treceiver signature cm cr IHr ci IHi | I0 c0 interface methods bodies arguments signatures sb bd IHb].
  - exact (ObjInv_sub _ _ _ _ IH s).
  - exact trueS.
  - exact trueS.
  - exact (ex_introTS arguments (ex_introTS signatures (conjS _ _ sb (conjS _ _ bd (space.(sstrefl) _))))).
Qed.

Lemma invoke_inv {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t: space.(SpaceType))
  : @CheckExpression space I ctx e t -> InvInv ctx e t.
Proof.
  intros H. induction H as [I0 c0 e t t' H IH s | I0 c0 input | I0 c0 ereceiver method einputs treceiver signature cm cr IHr ci IHi | I0 c0 interface methods bodies arguments signatures sb bd IHb].
  - exact (InvInv_sub _ _ _ _ IH s).
  - exact trueS.
  - exact (ex_introTS treceiver (ex_introTS signature (conjS _ _ cm (conjS _ _ cr (conjS _ _ ci (space.(sstrefl) _)))))).
  - exact trueS.
Qed.

Lemma signed_mult_negative (s: Sign) (X Y: space.(SpaceType))
  : Signed space.(SubSpaceType) (multiply negative s) X Y -> Signed space.(SubSpaceType) s Y X.
Proof.
  destruct s; exact (fun h => h).
Qed.

Lemma tsubst_variance {Var: Type} (variance: Var -> Sign) (T: UserType Var) (sign: Sign)
  : UserVariance variance T sign
 -> forall (a a': Var -> space.(SpaceType)), (forall v, Signed space.(SubSpaceType) (variance v) (a v) (a' v))
 -> Signed space.(SubSpaceType) sign (tsubst a T) (tsubst a' T).
Proof.
  intros H. induction H as [v | sign | interface arguments sign Hs IH]; intros a a' hv.
  - exact (hv v).
  - destruct sign; exact (space.(sstrefl) _).
  - destruct sign.
    + exact (space.(sstvariance) interface (fun p => tsubst a' (arguments p)) (fun p => tsubst a (arguments p))
               (fun p => signed_mult_negative _ _ _ (IH p a a' hv))).
    + exact (space.(sstvariance) interface (fun p => tsubst a (arguments p)) (fun p => tsubst a' (arguments p))
               (fun p => IH p a a' hv)).
Qed.

Lemma lookup_aux (hv: HierarchyV) (method: scheme.(Method)) (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> space.(SpaceType))
  (interface2: scheme.(Interface)) (E: interface = interface2)
  : forall (arguments2: scheme.(IParameter) interface2 -> space.(SpaceType)),
    (forall parameter: scheme.(IParameter) interface, Signed space.(SubSpaceType) ((hierarchy.(hinterface) interface).(uisvariance) parameter) (arguments parameter) (arguments2 (match E in _ = a return scheme.(IParameter) a with eq_refl => parameter end)))
 -> forall (contains2: SCSetContains (hierarchy.(hinterface) interface2).(uisbody).(ubsmethods) method),
    existsSS (contains: SCSetContains (hierarchy.(hinterface) interface).(uisbody).(ubsmethods) method),
    SubSpaceMethodSignature (mssubst arguments ((hierarchy.(hinterface) interface).(uisbody).(ubsmethod) method contains))
                            (mssubst arguments2 ((hierarchy.(hinterface) interface2).(uisbody).(ubsmethod) method contains2)).
Proof.
  destruct E.
  intros arguments2 hvar contains2.
  refine (ex_introSS _ _ contains2 _).
  refine {| ssmsinput := _; ssmsresult := _ |}.
  + intros x.
    exact (tsubst_variance _ _ _ (((hv.(hinterfacev) interface).(uisbodyv).(ubsmethodv) method contains2).(umsinputv) x) arguments arguments2 hvar).
  + exact (tsubst_variance _ _ _ ((hv.(hinterfacev) interface).(uisbodyv).(ubsmethodv) method contains2).(umsresultv) arguments arguments2 hvar).
Qed.
Lemma method_lookup {Interface_SSet: SSet scheme.(Interface)}
  (cts: ConsistentTypeSpace space) (hv: HierarchyV) (method: scheme.(Method))
  (treceiver: space.(SpaceType)) (signature: SpaceMethodSignature space (scheme.(MInput) method))
  : CheckMethod method treceiver signature
 -> forall (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> space.(SpaceType)),
    space.(SubSpaceType) (space.(stinterface) interface arguments) treceiver
 -> existsSS (contains: SCSetContains (hierarchy.(hinterface) interface).(uisbody).(ubsmethods) method),
    SubSpaceMethodSignature (mssubst arguments ((hierarchy.(hinterface) interface).(uisbody).(ubsmethod) method contains)) signature.
Proof.
  intros H. induction H as [treceiver signature U | interface2 arguments2 contains2]; intros interface arguments Hs.
  - destruct (cts.(ctsinterfaceunreachable) interface arguments (space.(sstur) _ _ Hs U)).
  - destruct (cts.(ctsinterface) interface arguments interface2 arguments2 Hs) as [e hvar].
    exact (lookup_aux hv method interface arguments interface2 (eqS_eq e) arguments2 hvar contains2).
Qed.

Lemma rename_check {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t: space.(SpaceType))
  : @CheckExpression space I ctx e t
 -> forall (I': Sort) (ctx': SortElimination space.(SpaceType) I') (naming: SumSort I -> SumSort I'),
    (forall j, space.(SubSpaceType) (apply_elimination ctx' (naming j)) (apply_elimination ctx j))
 -> @CheckExpression space I' ctx' (eabstract e I' naming) t.
Proof.
  intros H. induction H as [I0 c0 e t t' H IH s | I0 c0 input | I0 c0 ereceiver method einputs treceiver signature cm cr IHr ci IHi | I0 c0 interface methods bodies arguments signatures sb bd IHb]; intros I' ctx' naming hn.
  - exact (cesub _ _ _ (IH I' ctx' naming hn) s).
  - exact (cesub _ _ _ (ceinput (naming input)) (hn input)).
  - exact (ceinvoke _ _ _ _ _ cm (IHr I' ctx' naming hn) (fun input => IHi input I' ctx' naming hn)).
  - refine (ceobject _ _ _ arguments signatures sb _).
    intros method contains.
    refine (IHb method contains (cons (scheme.(MInput) method) I') (pair_elimination (signatures method contains).(smsinput) ctx') (sum_mapr naming) _).
    intros j. destruct j as [a | j].
    + exact (space.(sstrefl) _).
    + exact (hn j).
Qed.

Lemma subst_check {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t: space.(SpaceType))
  : @CheckExpression space I ctx e t
 -> forall (I': Sort) (ctx': SortElimination space.(SpaceType) I') (substitution: SumSort I -> AExpression I'),
    (forall i (I'': Sort) (ctx'': SortElimination space.(SpaceType) I'') (naming: SumSort I' -> SumSort I''),
       (forall j, space.(SubSpaceType) (apply_elimination ctx'' (naming j)) (apply_elimination ctx' j))
       -> @CheckExpression space I'' ctx'' (substitution i I'' naming) (apply_elimination ctx i))
 -> @CheckExpression space I' ctx' (@aesubstitute I e I' substitution) t.
Proof.
  intros H. induction H as [I0 c0 e t t' H IH s | I0 c0 input | I0 c0 ereceiver method einputs treceiver signature cm cr IHr ci IHi | I0 c0 interface methods bodies arguments signatures sb bd IHb]; intros I' ctx' substitution hs.
  - exact (cesub _ _ _ (IH I' ctx' substitution hs) s).
  - exact (hs input I' ctx' (fun j => j) (fun j => space.(sstrefl) _)).
  - exact (ceinvoke _ _ _ _ _ cm (IHr I' ctx' substitution hs) (fun input => IHi input I' ctx' substitution hs)).
  - refine (ceobject _ _ _ arguments signatures sb _).
    intros method contains.
    refine (IHb method contains (cons (scheme.(MInput) method) I') (pair_elimination (signatures method contains).(smsinput) ctx') _ _).
    intros i I'' ctx'' naming hn.
    destruct i as [a | j].
    + exact (cesub _ _ _ (ceinput (naming (inl a))) (hn (inl a))).
    + exact (hs j I'' ctx'' (fun x => naming (inr x)) (fun x => hn (inr x))).
Qed.

Lemma esubstitute_check {I I': Sort} (ctx: SortElimination space.(SpaceType) I) (ctx': SortElimination space.(SpaceType) I') (e: Expression I) (t: space.(SpaceType))
  (substitution: SumSort I -> Expression I')
  : @CheckExpression space I ctx e t
 -> (forall i, @CheckExpression space I' ctx' (substitution i) (apply_elimination ctx i))
 -> @CheckExpression space I' ctx' (esubstitute e substitution) t.
Proof.
  intros H hs.
  refine (subst_check ctx e t H I' ctx' (fun i => eabstract (substitution i)) _).
  intros i I'' ctx'' naming hn.
  exact (rename_check ctx' (substitution i) _ (hs i) I'' ctx'' naming hn).
Qed.

Lemma preservation {Interface_SSet: SSet scheme.(Interface)}
  (cts: ConsistentTypeSpace space) (hv: HierarchyV) {I: Sort} (e e': Expression I)
  : StepsTo e e' -> forall (ctx: SortElimination space.(SpaceType) I) (t: space.(SpaceType)),
    @CheckExpression space I ctx e t -> @CheckExpression space I ctx e' t.
Proof.
  intros st. induction st as [receiver receiver' method arguments st IH | interface methods bodies method contains arguments]; intros ctx t H.
  - destruct (invoke_inv ctx _ t H) as [tr [sg [cm [cr [ca s]]]]].
    exact (cesub _ _ _ (ceinvoke _ _ _ _ _ cm (IH ctx tr cr) ca) s).
  - destruct (invoke_inv ctx _ t H) as [tr [sg [cm [cr [ca s]]]]].
    destruct (object_inv ctx _ tr cr) as [args0 [sigs [sb [bd sub0]]]].
    destruct (method_lookup cts hv method tr sg cm interface args0 sub0) as [contains0 sm].
    pose proof (sb.(ssbsmethod) method contains0) as sbm.
    refine (cesub _ _ _ (esubstitute_check _ ctx _ _ (sorte arguments einput) (bd method (sb.(ssbsmethods) method contains0)) _) _).
    + intros i. destruct i as [a | j].
      * exact (cesub _ _ _ (ca a) (space.(ssttrans) _ _ _ (sm.(ssmsinput) a) (sbm.(ssmsinput) a))).
      * exact (ceinput j).
    + exact (space.(ssttrans) _ _ _ sbm.(ssmsresult) (space.(ssttrans) _ _ _ sm.(ssmsresult) s)).
Qed.

Lemma value_obj {I: Sort} (e: Expression I) (v: Value e)
  : existsTS (interface: scheme.(Interface)) (methods: SCSet scheme.(Method)) (bodies: forall method: scheme.(Method), SCSetContains methods method -> Expression (cons (scheme.(MInput) method) I)),
    eqS e (eobject interface methods bodies).
Proof.
  destruct v.
  exact (ex_introTS _ (ex_introTS _ (ex_introTS _ (eqS_refl _)))).
Qed.

Lemma progress {Interface_SSet: SSet scheme.(Interface)}
  (cts: ConsistentTypeSpace space) (hv: HierarchyV) {I: Sort} (ctx: SortElimination space.(SpaceType) I) (e: Expression I) (t: space.(SpaceType))
  : @CheckExpression space I ctx e t -> eq I nil
 -> OrS (Value e) (existsTS e': Expression I, StepsTo e e').
Proof.
  intros H. induction H as [I0 c0 e t t' H IH s | I0 c0 input | I0 c0 ereceiver method einputs treceiver signature cm cr IHr ci IHi | I0 c0 interface methods bodies arguments signatures sb bd IHb]; intros E.
  - exact (IH E).
  - subst I0. destruct input.
  - subst I0.
    destruct (IHr eq_refl) as [v | [e' st]].
    + destruct (value_obj _ v) as [i [ms [bs E']]].
      destruct (object_inv _ _ _ (safety_eqS_transport _ _ (fun x => @CheckExpression space nil c0 x treceiver) E' cr)) as [args0 [sigs [sb [bd sub0]]]].
      destruct (method_lookup cts hv method treceiver signature cm i args0 sub0) as [contains0 sm].
      exact (orightS (safety_eqS_transport _ _ (fun x => existsTS e': Expression nil, StepsTo (einvoke x method einputs) e') (safety_eqS_sym _ _ E') (ex_introTS _ (step_invoke i ms bs method (sb.(ssbsmethods) method contains0) einputs)))).
    + exact (orightS (ex_introTS _ (step_receiver ereceiver e' method einputs st))).
  - exact (oleftS (vobject interface methods bodies)).
Qed.

End SafetyHelpers.

Theorem safety {Interface_SSet: SSet scheme.(Interface)}
               (space: TypeSpace)
               (expression: Expression nil)
               (type: space.(SpaceType))
             : HierarchyV
            -> ConsistentTypeSpace space
            -> CheckExpression space nil_elimination expression type
            -> AndS (OrS (Value expression) (existsTS expression': Expression nil, StepsTo expression expression'))
                    (forall expression': Expression nil, StepsTo expression expression' -> CheckExpression space nil_elimination expression' type).

Proof.
  intros hv cts H.
  exact (conjS _ _ (progress space cts hv nil_elimination expression type H eq_refl)
                   (fun expression' st => preservation space cts hv expression expression' st nil_elimination type H)).
Qed.
