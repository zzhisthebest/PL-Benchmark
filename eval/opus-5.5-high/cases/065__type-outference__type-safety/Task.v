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


Lemma signed_negate {A: Type} (R: A -> A -> SProp) (s: Sign) (x y: A)
  : Signed R (negate s) x y -> Signed R s y x.
Proof. destruct s; exact (fun h => h). Qed.

Lemma tsubst_variance (space: TypeSpace) {Var: Type} (variance: Var -> Sign) (a b: Var -> space.(SpaceType))
  : (forall v, Signed space.(SubSpaceType) (variance v) (a v) (b v))
 -> forall (ut: UserType Var) (sign: Sign), UserVariance variance ut sign
 -> Signed space.(SubSpaceType) sign (tsubst a ut) (tsubst b ut).
Proof.
  intros Hab ut sign Hv. induction Hv as [v | sign | interface arguments sign _ IH].
  - apply Hab.
  - destruct sign; apply sstrefl.
  - destruct sign; cbn [Signed tsubst utfold]; apply sstvariance; intro p; specialize (IH p).
    + apply signed_negate. exact IH.
    + exact IH.
Qed.

Lemma rename_check (space: TypeSpace)
  : forall Input (ctx: SortElimination space.(SpaceType) Input) e t,
    CheckExpression space ctx e t
 -> forall Input' (ctx': SortElimination space.(SpaceType) Input') (naming: SumSort Input -> SumSort Input'),
    (forall i, space.(SubSpaceType) (apply_elimination ctx' (naming i)) (apply_elimination ctx i))
 -> CheckExpression space ctx' (eabstract e Input' naming) t.
Proof.
  intros Input ctx e t H. induction H as [Input ctx e t t' _ IH Hsub | Input ctx input | Input ctx er m ei tr sig Hm _ IHr _ IHi | Input ctx interface methods bodies arguments signatures Hsig _ IH];
    intros Input' ctx' naming Hn; cbn [eabstract].
  - eapply cesub; [ apply IH; exact Hn | exact Hsub ].
  - eapply cesub; [ apply ceinput | apply Hn ].
  - eapply ceinvoke; [ exact Hm | apply IHr; exact Hn | intro x; apply IHi; exact Hn ].
  - eapply ceobject; [ exact Hsig | ].
    intros m c. apply IH. intros [x | i]; cbn.
    + apply sstrefl.
    + apply Hn.
Qed.

Definition WellSubst (space: TypeSpace) {Input: Sort} (ctx: SortElimination space.(SpaceType) Input) {Input': Sort} (ctx': SortElimination space.(SpaceType) Input') (substitution: SumSort Input -> AExpression Input'): SProp
:= forall (i: SumSort Input) (Input'': Sort) (ctx'': SortElimination space.(SpaceType) Input'') (naming: SumSort Input' -> SumSort Input''),
   (forall j, space.(SubSpaceType) (apply_elimination ctx'' (naming j)) (apply_elimination ctx' j))
-> CheckExpression space ctx'' (substitution i Input'' naming) (apply_elimination ctx i).

Lemma subst_check (space: TypeSpace)
  : forall Input (ctx: SortElimination space.(SpaceType) Input) e t,
    CheckExpression space ctx e t
 -> forall Input' (ctx': SortElimination space.(SpaceType) Input') (substitution: SumSort Input -> AExpression Input'),
    WellSubst space ctx ctx' substitution
 -> CheckExpression space ctx' (aesubstitute e substitution) t.
Proof.
  intros Input ctx e t H. induction H as [Input ctx e t t' _ IH Hsub | Input ctx input | Input ctx er m ei tr sig Hm _ IHr _ IHi | Input ctx interface methods bodies arguments signatures Hsig _ IH];
    intros Input' ctx' substitution Hs; cbn [aesubstitute].
  - eapply cesub; [ apply IH; exact Hs | exact Hsub ].
  - apply Hs. intro j. apply sstrefl.
  - eapply ceinvoke; [ exact Hm | apply IHr; exact Hs | intro x; apply IHi; exact Hs ].
  - eapply ceobject; [ exact Hsig | ].
    intros m c. apply IH. intros [x | i] Input'' ctx'' naming Hn; cbn.
    + eapply cesub; [ apply ceinput | apply Hn ].
    + apply Hs. intro j. apply (Hn (inr j)).
Qed.

Definition ObjectInversion (space: TypeSpace) {Input: Sort} (ctx: SortElimination space.(SpaceType) Input) (e: Expression Input) (t: space.(SpaceType)): SProp
:= match e with
   | eobject interface methods bodies =>
       existsTS (arguments: scheme.(IParameter) interface -> space.(SpaceType))
                (signatures: forall method: scheme.(Method), SCSetContains methods method -> SpaceMethodSignature space (scheme.(MInput) method)),
       AndS (SubSpaceBodySignature {| sbsmethods := methods; sbsmethod := signatures |} (bssubst arguments (hierarchy.(hinterface) interface).(uisbody)))
            (AndS (forall method: scheme.(Method), forall contains: SCSetContains methods method, CheckExpression space (pair_elimination (signatures method contains).(smsinput) ctx) (bodies method contains) (signatures method contains).(smsresult))
                  (space.(SubSpaceType) (space.(stinterface) interface arguments) t))
   | _ => TrueS
   end.

Lemma object_inversion (space: TypeSpace)
  : forall Input (ctx: SortElimination space.(SpaceType) Input) e t,
    CheckExpression space ctx e t -> ObjectInversion space ctx e t.
Proof.
  intros Input ctx e t H. induction H as [Input ctx e t t' _ IH Hsub | Input ctx input | Input ctx er m ei tr sig Hm _ IHr _ IHi | Input ctx interface methods bodies arguments signatures Hsig Hb _];
    cbn [ObjectInversion].
  - destruct e; cbn [ObjectInversion] in *; try exact trueS.
    destruct IH as [args [sigs [H1 [H2 H3]]]].
    exact (ex_introTS args (ex_introTS sigs (conjS _ _ H1 (conjS _ _ H2 (ssttrans _ _ _ _ H3 Hsub))))).
  - exact trueS.
  - exact trueS.
  - exact (ex_introTS arguments (ex_introTS signatures (conjS _ _ Hsig (conjS _ _ Hb (sstrefl _ _))))).
Qed.

Definition InvokeInversion (space: TypeSpace) {Input: Sort} (ctx: SortElimination space.(SpaceType) Input) (e: Expression Input) (t: space.(SpaceType)): SProp
:= match e with
   | einvoke receiver method arguments =>
       existsTS (treceiver: space.(SpaceType)) (signature: SpaceMethodSignature space (scheme.(MInput) method)),
       AndS (CheckMethod method treceiver signature)
            (AndS (CheckExpression space ctx receiver treceiver)
                  (AndS (forall input: scheme.(MInput) method, CheckExpression space ctx (arguments input) (signature.(smsinput) input))
                        (space.(SubSpaceType) signature.(smsresult) t)))
   | _ => TrueS
   end.

Lemma invoke_inversion (space: TypeSpace)
  : forall Input (ctx: SortElimination space.(SpaceType) Input) e t,
    CheckExpression space ctx e t -> InvokeInversion space ctx e t.
Proof.
  intros Input ctx e t H. induction H as [Input ctx e t t' _ IH Hsub | Input ctx input | Input ctx er m ei tr sig Hm Hr _ Hi _ | Input ctx interface methods bodies arguments signatures Hsig Hb _];
    cbn [InvokeInversion].
  - destruct e; cbn [InvokeInversion] in *; try exact trueS.
    destruct IH as [tr [sig [H1 [H2 [H3 H4]]]]].
    exact (ex_introTS tr (ex_introTS sig (conjS _ _ H1 (conjS _ _ H2 (conjS _ _ H3 (ssttrans _ _ _ _ H4 Hsub)))))).
  - exact trueS.
  - exact (ex_introTS tr (ex_introTS sig (conjS _ _ Hm (conjS _ _ Hr (conjS _ _ Hi (sstrefl _ _)))))).
  - exact trueS.
Qed.

Lemma method_lookup {Interface_SSet: SSet scheme.(Interface)} (space: TypeSpace)
  (hierarchyv: HierarchyV) (consistent: ConsistentTypeSpace space)
  (interface: scheme.(Interface)) (arguments: scheme.(IParameter) interface -> space.(SpaceType))
  (methods: SCSet scheme.(Method))
  (signatures: forall method: scheme.(Method), SCSetContains methods method -> SpaceMethodSignature space (scheme.(MInput) method))
  (method: scheme.(Method)) (treceiver: space.(SpaceType)) (signature: SpaceMethodSignature space (scheme.(MInput) method))
  : SubSpaceBodySignature {| sbsmethods := methods; sbsmethod := signatures |} (bssubst arguments (hierarchy.(hinterface) interface).(uisbody))
 -> space.(SubSpaceType) (space.(stinterface) interface arguments) treceiver
 -> CheckMethod method treceiver signature
 -> existsSS contains: SCSetContains methods method,
    AndS (forall input, space.(SubSpaceType) (signature.(smsinput) input) ((signatures method contains).(smsinput) input))
         (space.(SubSpaceType) (signatures method contains).(smsresult) signature.(smsresult)).
Proof.
  intros Hbody Hsub Hm. destruct Hm as [treceiver signature Hur | interface' arguments' contains'].
  - destruct (consistent.(ctsinterfaceunreachable) interface arguments (space.(sstur) _ _ Hsub Hur)).
  - destruct (consistent.(ctsinterface) interface arguments interface' arguments' Hsub) as [e Hvar].
    unfold convert in Hvar. revert arguments' contains' Hsub Hvar. generalize (eqS_eq e). intro E. destruct E.
    intros arguments' contains' Hsub Hvar.
    pose proof (hierarchyv.(hinterfacev) interface).(uisbodyv).(ubsmethodv) method contains' as Hv.
    exists (Hbody.(ssbsmethods) method contains').
    pose proof (Hbody.(ssbsmethod) method contains') as Hms.
    apply conjS.
    + intro input. eapply ssttrans; [ | exact (Hms.(ssmsinput) input) ].
      exact (tsubst_variance space _ arguments arguments' Hvar _ _ (Hv.(umsinputv) input)).
    + eapply ssttrans; [ exact Hms.(ssmsresult) | ].
      exact (tsubst_variance space _ arguments arguments' Hvar _ _ Hv.(umsresultv)).
Qed.

Lemma preservation {Interface_SSet: SSet scheme.(Interface)} (space: TypeSpace)
  (hierarchyv: HierarchyV) (consistent: ConsistentTypeSpace space)
  {Input: Sort} (ctx: SortElimination space.(SpaceType) Input)
  : forall e e': Expression Input, StepsTo e e'
 -> forall t, CheckExpression space ctx e t -> CheckExpression space ctx e' t.
Proof.
  intros e e' Hstep. induction Hstep as [receiver receiver' method arguments _ IH | interface methods bodies method contains arguments];
    intros t H; pose proof (invoke_inversion space _ ctx _ t H) as Hinv; cbn [InvokeInversion] in Hinv;
    destruct Hinv as [tr [sig [Hm [Hr [Hi Hsub]]]]].
  - eapply cesub; [ | exact Hsub ]. eapply ceinvoke; [ exact Hm | apply IH; exact Hr | exact Hi ].
  - pose proof (object_inversion space _ ctx _ tr Hr) as Hobj; cbn [ObjectInversion] in Hobj.
    destruct Hobj as [args [sigs [Hbody [Hbodies Hsubr]]]].
    destruct (method_lookup space hierarchyv consistent interface args methods sigs method tr sig Hbody Hsubr Hm) as [contains' [Hin Hout]].
    eapply cesub; [ | exact Hsub ]. eapply cesub; [ | exact Hout ].
    unfold esubstitute. eapply subst_check; [ exact (Hbodies method contains) | ].
    intros [x | i] Input'' ctx'' naming Hn; cbn.
    + apply (rename_check space _ ctx).
      * eapply cesub; [ exact (Hi x) | exact (Hin x) ].
      * exact Hn.
    + eapply cesub; [ apply ceinput | apply Hn ].
Qed.
Lemma progress {Interface_SSet: SSet scheme.(Interface)} (space: TypeSpace)
  (hierarchyv: HierarchyV) (consistent: ConsistentTypeSpace space)
  : forall {Input: Sort} (e: Expression Input), (SumSort Input -> FalseS)
 -> forall (ctx: SortElimination space.(SpaceType) Input) (t: space.(SpaceType)), CheckExpression space ctx e t
 -> OrS (Value e) (existsTS e': Expression Input, StepsTo e e').
Proof.
  intros Input e. induction e as [Input input | Input receiver IH method arguments _ | Input interface methods bodies _]; intros Hempty ctx t H.
  - destruct (Hempty input).
  - pose proof (invoke_inversion space _ ctx _ t H) as Hinv; cbn [InvokeInversion] in Hinv.
    destruct Hinv as [tr [sig [Hm [Hr [Hi Hsub]]]]].
    apply orightS. destruct (IH Hempty ctx tr Hr) as [Hv | [receiver' Hstep]].
    + destruct Hv as [interface methods bodies].
      pose proof (object_inversion space _ ctx _ tr Hr) as Hobj; cbn [ObjectInversion] in Hobj.
      destruct Hobj as [args [sigs [Hbody [Hbodies Hsubr]]]].
      destruct (method_lookup space hierarchyv consistent interface args methods sigs method tr sig Hbody Hsubr Hm) as [contains _].
      exact (ex_introTS _ (step_invoke interface methods bodies method contains arguments)).
    + exact (ex_introTS _ (step_receiver receiver receiver' method arguments Hstep)).
  - apply oleftS. apply vobject.
Qed.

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
  intros hierarchyv consistent H. apply conjS.
  - exact (progress space hierarchyv consistent expression (fun input => match input with end) nil_elimination type H).
  - intros expression' Hstep. exact (preservation space hierarchyv consistent nil_elimination expression expression' Hstep type H).
Qed.
