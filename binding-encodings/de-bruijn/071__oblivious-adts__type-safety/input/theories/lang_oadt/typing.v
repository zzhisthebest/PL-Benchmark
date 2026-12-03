From oadt Require Import lang_oadt.base.

From oadt Require Import lang_oadt.syntax.

From oadt Require Import lang_oadt.semantics.

Import syntax.notations.

Import semantics.notations.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Variant kind :=
| KAny
| KPublic
| KObliv
| KMixed
.

Instance kind_join : Join kind :=
  fun κ1 κ2 =>
    match κ1, κ2 with
    | KAny, κ | κ, KAny => κ
    | KPublic, KObliv | KObliv, KPublic => KMixed
    | KMixed, _ | _, KMixed => KMixed
    | κ, _ => κ
    end.

Instance kind_le : SqSubsetEq kind :=
  fun κ1 κ2 => κ2 = (κ1 ⊔ κ2).

Notation tctx := (list lexpr).
Fixpoint lookup_local (Γ:tctx) (i:nat) : option lexpr :=
 match Γ with
 | nil => None
 | a :: rest => option_map (fun t : lexpr => (fst t, ren S (snd t)))
                            (match i with 0 => Some a | S j => lookup_local rest j end)
 end.
Definition case_motive (b:bool) (a c motive:expr) :=
 replace_ix (fun i => match i with
   | 0 => EInj false b (ESum false (ren S a) (ren S c)) (EBVar 0)
   | S j => EBVar (S j)
 end) motive.

Module kind_notations.

Notation "*@A" := (KAny) (in custom oadt at level 0).

Notation "*@P" := (KPublic) (in custom oadt at level 0).

Notation "*@O" := (KObliv) (in custom oadt at level 0).

Notation "*@M" := (KMixed) (in custom oadt at level 0).

Infix "⊔" := (⊔) (in custom oadt at level 50).

End kind_notations.

Section typing.

Import kind_notations.



Section fix_gctx.

Context (Σ : gctx).

Reserved Notation "e '⇛[' d ']' e'" (at level 40,
                                 d constr at level 0, e' constr at level 0).

Inductive pared : nat -> expr -> expr -> Prop :=
| RApp d l τ e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    (e2 ⇛[(S d)] e2') ->
    lc d τ ->
    <{ (\:{l}τ => e2) e1 }> ⇛[d] <{ e2'^e1' }>
| RFun d x T e :
    Σ !! x = Some (DFun T e) ->
    <{ gvar x }> ⇛[d] <{ e }>
| ROADT d X τ' τ e e' :
    Σ !! X = Some (DOADT τ' τ) ->
    e ⇛[d] e' ->
    <{ (gvar X) e }> ⇛[d] <{ τ^e' }>
| RLet d e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    (e2 ⇛[(S d)] e2') ->
    <{ let e1 in e2 }> ⇛[d] <{ e2'^e1' }>
| RProj d b e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ π@b (e1, e2) }> ⇛[d] <{ ite b e1' e2' }>
| RFold d X X' e e' :
    e ⇛[d] e' ->
    <{ unfold<X> (fold<X'> e) }> ⇛[d] e'
| RIf d b e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ if b then e1 else e2 }> ⇛[d] <{ ite b e1' e2' }>
| RCase d b τ e0 e1 e2 e0' e1' e2' :
    e0 ⇛[d] e0' ->
    (e1 ⇛[(S d)] e1') ->
    (e2 ⇛[(S d)] e2') ->
    lc d τ ->
    <{ case inj@b<τ> e0 of e1 | e2 }> ⇛[d] <{ ite b (e1'^e0') (e2'^e0') }>

| RMux d b e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ mux [b] e1 e2 }> ⇛[d] <{ ite b e1' e2' }>
| RSec d b :
    <{ s𝔹 b }> ⇛[d] <{ [b] }>
| ROInj d b ω v :
    otval ω -> oval v ->
    <{ ~inj@b<ω> v }> ⇛[d] <{ [inj@b<ω> v] }>

| ROIf d b e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ ~if [b] then e1 else e2 }> ⇛[d] <{ ite b e1' e2' }>
| ROCase d b ω1 ω2 v v1 v2 e1 e2 e1' e2' :
    oval v ->
    ovalty v1 ω1 -> ovalty v2 ω2 ->
    (e1 ⇛[(S d)] e1') ->
    (e2 ⇛[(S d)] e2') ->
    <{ ~case [inj@b<ω1 ~+ ω2> v] of e1 | e2 }> ⇛[d]
      <{ ~if [b] then (ite b (e1'^v) (e1'^v1)) else (ite b (e2'^v2) (e2'^v)) }>

| ROIfApp d b e1 e2 e e1' e2' e' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    e ⇛[d] e' ->
    <{ (~if [b] then e1 else e2) e }> ⇛[d] <{ ~if [b] then e1' e' else e2' e' }>
| ROIfSec d b e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ s𝔹 (~if [b] then e1 else e2) }> ⇛[d] <{ ~if [b] then s𝔹 e1' else s𝔹 e2' }>
| ROIfIf d b e1 e2 e3 e4 e1' e2' e3' e4' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    e3 ⇛[d] e3' ->
    e4 ⇛[d] e4' ->
    <{ if (~if [b] then e1 else e2) then e3 else e4 }> ⇛[d]
      <{ ~if [b] then (if e1' then e3' else e4') else (if e2' then e3' else e4') }>
| ROIfProj d b b' e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ π@b' (~if [b] then e1 else e2) }> ⇛[d]
      <{ ~if [b] then π@b' e1' else π@b' e2' }>
| ROIfCase d b e1 e2 e3 e4 e1' e2' e3' e4' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    (e3 ⇛[(S d)] e3') ->
    (e4 ⇛[(S d)] e4') ->
    <{ case (~if [b] then e1 else e2) of e3 | e4 }> ⇛[d]
      <{ ~if [b] then (case e1' of e3' | e4') else (case e2' of e3' | e4') }>
| ROIfUnfold d X b e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ unfold<X> (~if [b] then e1 else e2) }> ⇛[d]
      <{ ~if [b] then unfold<X> e1' else unfold<X> e2' }>
| RTapeOIf d b e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ tape (~if [b] then e1 else e2) }> ⇛[d] <{ mux [b] (tape e1') (tape e2') }>
| RTapePair d e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    woval e1 -> woval e2 ->
    <{ tape (e1, e2) }> ⇛[d] <{ (tape e1', tape e2') }>
| RTapeUnitV d :
    <{ tape () }> ⇛[d] <{ () }>
| RTapeBoxedLit d b :
    <{ tape [b] }> ⇛[d] <{ [b] }>
| RTapeBoxedInj d b ω v :
    otval ω -> oval v ->
    <{ tape [inj@b<ω> v] }> ⇛[d] <{ [inj@b<ω> v] }>

| RCgrPi d l τ1 τ2 τ1' τ2' :
    τ1 ⇛[d] τ1' ->
    (τ2 ⇛[(S d)] τ2') ->
    <{ Π:{l}τ1, τ2 }> ⇛[d] <{ Π:{l}τ1', τ2' }>
| RCgrAbs d l τ e τ' e' :
    τ ⇛[d] τ' ->
    (e ⇛[(S d)] e') ->
    <{ \:{l}τ => e }> ⇛[d] <{ \:{l}τ' => e' }>
| RCgrApp d e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ e1 e2 }> ⇛[d] <{ e1' e2' }>
| RCgrLet d e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    (e2 ⇛[(S d)] e2') ->
    <{ let e1 in e2 }> ⇛[d] <{ let e1' in e2' }>
| RCgrSec d e e' :
    e ⇛[d] e' ->
    <{ s𝔹 e }> ⇛[d] <{ s𝔹 e' }>
| RCgrIf d l e0 e1 e2 e0' e1' e2' :
    e0 ⇛[d] e0' ->
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ if{l} e0 then e1 else e2 }> ⇛[d] <{ if{l} e0' then e1' else e2' }>
| RCgrProd d τ1 τ2 τ1' τ2' :
    τ1 ⇛[d] τ1' ->
    τ2 ⇛[d] τ2' ->
    <{ τ1 * τ2 }> ⇛[d] <{ τ1' * τ2' }>
| RCgrPair d e1 e2 e1' e2' :
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ (e1, e2) }> ⇛[d] <{ (e1', e2') }>
| RCgrProj d b e e' :
    e ⇛[d] e' ->
    <{ π@b e }> ⇛[d] <{ π@b e' }>
| RCgrSum d l τ1 τ2 τ1' τ2' :
    τ1 ⇛[d] τ1' ->
    τ2 ⇛[d] τ2' ->
    <{ τ1 +{l} τ2 }> ⇛[d] <{ τ1' +{l} τ2' }>
| RCgrInj d l b τ e τ' e' :
    e ⇛[d] e' ->
    τ ⇛[d] τ' ->
    <{ inj{l}@b<τ> e }> ⇛[d] <{ inj{l}@b<τ'> e' }>
| RCgrCase d l e0 e1 e2 e0' e1' e2' :
    e0 ⇛[d] e0' ->
    (e1 ⇛[(S d)] e1') ->
    (e2 ⇛[(S d)] e2') ->
    <{ case{l} e0 of e1 | e2 }> ⇛[d] <{ case{l} e0' of e1' | e2' }>
| RCgrFold d X e e' :
    e ⇛[d] e' ->
    <{ fold<X> e }> ⇛[d] <{ fold<X> e' }>
| RCgrUnfold d X e e' :
    e ⇛[d] e' ->
    <{ unfold<X> e }> ⇛[d] <{ unfold<X> e' }>
| RCgrMux d e0 e1 e2 e0' e1' e2' :
    e0 ⇛[d] e0' ->
    e1 ⇛[d] e1' ->
    e2 ⇛[d] e2' ->
    <{ mux e0 e1 e2 }> ⇛[d] <{ mux e0' e1' e2' }>
| RCgrTape d e e' :
    e ⇛[d] e' ->
    <{ tape e }> ⇛[d] <{ tape e' }>

| RRefl d e :
    lc d e ->
    e ⇛[d] e

where "e1 '⇛[' d ']' e2" := (pared d e1 e2)
.


Inductive pared_equiv (d:nat) : expr -> expr -> Prop :=
| QRRefl e : pared_equiv d e e
| QRRedL e1 e1' e2 :
    e1 ⇛[d] e1' -> pared_equiv d e1' e2 -> pared_equiv d e1 e2
| QRRedR e1 e2 e2' :
    e2 ⇛[d] e2' -> pared_equiv d e1 e2' -> pared_equiv d e1 e2
.

Reserved Notation "Γ '⊢' e ':{' l '}' τ" (at level 40,
                                          e custom oadt at level 99,
                                          l constr at level 99,
                                          τ custom oadt at level 99).

Reserved Notation "Γ '⊢' τ '::' κ" (at level 40,
                                    τ custom oadt at level 99,
                                    κ custom oadt at level 99).

Inductive typing : tctx -> expr -> bool -> expr -> Prop :=
| TVar Γ i l τ κ :
    lookup_local Γ i = Some (l, τ) ->
    Γ ⊢ τ :: κ ->
    Γ ⊢ bvar i :{l} τ
| TUnit Γ : Γ ⊢ () :{⊥} 𝟙
| TLit Γ b : Γ ⊢ lit b :{⊥} 𝔹
| TFun Γ x l τ e :
    Σ !! x = Some (DFun (l, τ) e) ->
    Γ ⊢ gvar x :{l} τ
| TAbs Γ l1 l2 e τ1 τ2 κ :
    (cons (l2, τ2) Γ) ⊢ e :{l1} τ1 ->
    Γ ⊢ τ2 :: κ ->
    Γ ⊢ \:{l2}τ2 => e :{l1} (Π:{l2}τ2, τ1)
| TLet Γ l1 l2 l e1 e2 τ1 τ2 :
    Γ ⊢ e1 :{l1} τ1 ->
    (cons (l1, τ1) Γ) ⊢ e2 :{l2} τ2 ->
    l = l1 ⊔ l2 ->
    Γ ⊢ let e1 in e2 :{l} τ2^e1
| TApp Γ l1 l2 e1 e2 τ1 τ2 :
    Γ ⊢ e1 :{l1} (Π:{l2}τ2, τ1) ->
    Γ ⊢ e2 :{l2} τ2 ->
    Γ ⊢ e1 e2 :{l1} τ1^e2
| TPair Γ l1 l2 l e1 e2 τ1 τ2 :
    Γ ⊢ e1 :{l1} τ1 ->
    Γ ⊢ e2 :{l2} τ2 ->
    l = l1 ⊔ l2 ->
    Γ ⊢ (e1, e2) :{l} τ1 * τ2
| TProj Γ l b e τ1 τ2 :
    Γ ⊢ e :{l} τ1 * τ2 ->
    Γ ⊢ π@b e :{l} ite b τ1 τ2
| TInj Γ l b e τ1 τ2 κ :
    Γ ⊢ e :{l} ite b τ1 τ2 ->
    Γ ⊢ τ1 + τ2 :: κ ->
    Γ ⊢ inj@b<τ1 + τ2> e :{l} τ1 + τ2
| TIf Γ l1 l2 l e0 e1 e2 τ κ :
    Γ ⊢ e0 :{⊥} 𝔹 ->
    Γ ⊢ e1 :{l1} τ^(lit true) ->
    Γ ⊢ e2 :{l2} τ^(lit false) ->
    Γ ⊢ τ^e0 :: κ ->
    l = l1 ⊔ l2 ->
    Γ ⊢ if e0 then e1 else e2 :{l} τ^e0
| TIfNoDep Γ l0 l1 l2 l e0 e1 e2 τ :
    Γ ⊢ e0 :{l0} 𝔹 ->
    Γ ⊢ e1 :{l1} τ ->
    Γ ⊢ e2 :{l2} τ ->
    l = l0 ⊔ l1 ⊔ l2 ->
    Γ ⊢ if e0 then e1 else e2 :{l} τ
| TCase Γ l1 l2 l e0 e1 e2 τ1 τ2 τ κ :
    Γ ⊢ e0 :{⊥} τ1 + τ2 ->
    (cons (⊥, τ1) Γ) ⊢ e1 :{l1} ,(case_motive true τ1 τ2 τ) ->
    (cons (⊥, τ2) Γ) ⊢ e2 :{l2} ,(case_motive false τ1 τ2 τ) ->
    Γ ⊢ τ^e0 :: κ ->
    l = l1 ⊔ l2 ->
    Γ ⊢ case e0 of e1 | e2 :{l} τ^e0
| TCaseNoDep Γ l0 l1 l2 l e0 e1 e2 τ1 τ2 τ κ :
    Γ ⊢ e0 :{l0} τ1 + τ2 ->
    (cons (l0, τ1) Γ) ⊢ e1 :{l1} ,(ren S τ) ->
    (cons (l0, τ2) Γ) ⊢ e2 :{l2} ,(ren S τ) ->
    Γ ⊢ τ :: κ ->
    l = l0 ⊔ l1 ⊔ l2 ->
    Γ ⊢ case e0 of e1 | e2 :{l} τ
| TFold Γ l X e τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊢ e :{l} τ ->
    Γ ⊢ fold<X> e :{l} gvar X
| TUnfold Γ l X e τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊢ e :{l} gvar X ->
    Γ ⊢ unfold<X> e :{l} τ
| TSec Γ l e :
    Γ ⊢ e :{l} 𝔹 ->
    Γ ⊢ s𝔹 e :{l} ~𝔹
| TMux Γ e0 e1 e2 τ :
    Γ ⊢ e0 :{⊥} ~𝔹 ->
    Γ ⊢ e1 :{⊥} τ ->
    Γ ⊢ e2 :{⊥} τ ->
    Γ ⊢ τ :: *@O ->
    Γ ⊢ mux e0 e1 e2 :{⊥} τ
| TOInj Γ b e τ1 τ2 :
    Γ ⊢ e :{⊥} ite b τ1 τ2 ->
    Γ ⊢ τ1 ~+ τ2 :: *@O ->
    Γ ⊢ ~inj@b<τ1 ~+ τ2> e :{⊥} τ1 ~+ τ2
| TOIf Γ l1 l2 e0 e1 e2 τ κ :
    Γ ⊢ e0 :{⊥} ~𝔹 ->
    Γ ⊢ e1 :{l1} τ ->
    Γ ⊢ e2 :{l2} τ ->
    Γ ⊢ τ :: κ ->
    Γ ⊢ ~if e0 then e1 else e2 :{⊤} τ
| TOCase Γ l1 l2 e0 e1 e2 τ1 τ2 τ κ :
    Γ ⊢ e0 :{⊥} τ1 ~+ τ2 ->
    (cons (⊥, τ1) Γ) ⊢ e1 :{l1} ,(ren S τ) ->
    (cons (⊥, τ2) Γ) ⊢ e2 :{l2} ,(ren S τ) ->
    Γ ⊢ τ :: κ ->
    Γ ⊢ ~case e0 of e1 | e2 :{⊤} τ
| TTape Γ l e τ :
    Γ ⊢ e :{l} τ ->
    Γ ⊢ τ :: *@O ->
    Γ ⊢ tape e :{⊥} τ

| TBoxedLit Γ b : Γ ⊢ [b] :{⊥} ~𝔹
| TBoxedInj Γ b v ω :
    ovalty <{ [inj@b<ω> v] }> ω ->
    Γ ⊢ [inj@b<ω> v] :{⊥} ω

| TConv Γ l l' e τ τ' κ :
    Γ ⊢ e :{l'} τ' ->
    pared_equiv (length Γ) τ' τ ->
    Γ ⊢ τ :: κ ->
    l' ⊑ l ->
    Γ ⊢ e :{l} τ

with kinding : tctx -> expr -> kind -> Prop :=
| KADT Γ X τ :
    Σ !! X = Some (DADT τ) ->
    Γ ⊢ gvar X :: *@P
| KUnit Γ : Γ ⊢ 𝟙 :: *@A
| KBool Γ l : Γ ⊢ 𝔹{l} :: ite l *@O *@P
| KPi Γ l τ1 τ2 κ1 κ2 :
    (cons (l, τ1) Γ) ⊢ τ2 :: κ2 ->
    Γ ⊢ τ1 :: κ1 ->
    Γ ⊢ (Π:{l}τ1, τ2) :: *@M
| KProd Γ τ1 τ2 κ :
    Γ ⊢ τ1 :: κ ->
    Γ ⊢ τ2 :: κ ->
    Γ ⊢ τ1 * τ2 :: κ
| KSum Γ τ1 τ2 κ :
    Γ ⊢ τ1 :: κ ->
    Γ ⊢ τ2 :: κ ->
    Γ ⊢ τ1 + τ2 :: (κ ⊔ *@P)
| KOSum Γ τ1 τ2 :
    Γ ⊢ τ1 :: *@O ->
    Γ ⊢ τ2 :: *@O ->
    Γ ⊢ τ1 ~+ τ2 :: *@O
| KOADT Γ e' e τ X :
    Σ !! X = Some (DOADT τ e') ->
    Γ ⊢ e :{⊥} τ ->
    Γ ⊢ (gvar X) e :: *@O
| KIf Γ e0 τ1 τ2 :
    Γ ⊢ e0 :{⊥} 𝔹 ->
    Γ ⊢ τ1 :: *@O ->
    Γ ⊢ τ2 :: *@O ->
    Γ ⊢ if e0 then τ1 else τ2 :: *@O
| KCase Γ e0 τ1 τ2 τ1' τ2' :
    Γ ⊢ e0 :{⊥} τ1' + τ2' ->
    (cons (⊥, τ1') Γ) ⊢ τ1 :: *@O ->
    (cons (⊥, τ2') Γ) ⊢ τ2 :: *@O ->
    Γ ⊢ case e0 of τ1 | τ2 :: *@O
| KLet Γ e τ τ' :
    Γ ⊢ e :{⊥} τ' ->
    (cons (⊥, τ') Γ) ⊢ τ :: *@O ->
    Γ ⊢ let e in τ :: *@O
| KSub Γ τ κ κ' :
    Γ ⊢ τ :: κ' ->
    κ' ⊑ κ ->
    Γ ⊢ τ :: κ

where "Γ '⊢' e ':{' l '}' τ" := (typing Γ e l τ)
  and "Γ '⊢' τ '::' κ" := (kinding Γ τ κ)
.

End fix_gctx.

Notation "Σ '⊢' e '≡' e'" := (pared_equiv Σ 0 e e')
                               (at level 40,
                                e custom oadt at level 99,
                                e' custom oadt at level 99).

Notation "Σ ; Γ '⊢' e ':{' l '}' τ" := (typing Σ Γ e l τ)
                                         (at level 40,
                                          Γ constr at level 0,
                                          e custom oadt at level 99,
                                          τ custom oadt at level 99,
                                          format "Σ ;  Γ  '⊢'  e  ':{' l '}'  τ").

Notation "Σ ; Γ '⊢' τ '::' κ" := (kinding Σ Γ τ κ)
                                   (at level 40,
                                    Γ constr at level 0,
                                    τ custom oadt at level 99,
                                    κ custom oadt at level 99).

Reserved Notation "Σ '⊢₁' D" (at level 40,
                               D constr at level 0).

Inductive gdef_typing : gctx -> gdef -> Prop :=
| DTADT Σ τ :
    Σ; nil ⊢ τ :: *@P ->
    Σ ⊢₁ (DADT τ)
| DTOADT Σ τ e :
    Σ; nil ⊢ τ :: *@P ->
    Σ; (cons (⊥, τ) nil) ⊢ e :: *@O ->
    Σ ⊢₁ (DOADT τ e)
| DTFun Σ l τ e κ :
    Σ; nil ⊢ τ :: κ ->
    Σ; nil ⊢ e :{l} τ ->
    Σ ⊢₁ (DFun (l, τ) e)

where "Σ '⊢₁' D" := (gdef_typing Σ D)
.

Definition gctx_typing (Σ : gctx) : Prop :=
  map_Forall (fun _ D => Σ ⊢₁ D) Σ.

Definition program_typing (Σ : gctx) (e : expr) (τ : expr) :=
  gctx_typing Σ /\ Σ; nil ⊢ e :{⊥} τ.

End typing.

Module notations.

Export kind_notations.

Notation "Σ '⊢' e '⇛' e'" := (pared Σ 0 e e')
                                  (at level 40,
                                   e custom oadt at level 99,
                                   e' custom oadt at level 99).

Notation "Σ '⊢' e '⇛*' e'" := (rtc (pared Σ 0) e e')
                                  (at level 40,
                                   e custom oadt at level 99,
                                   e' custom oadt at level 99).

Notation "Σ '⊢' e '≡' e'" := (pared_equiv Σ 0 e e')
                               (at level 40,
                                e custom oadt at level 99,
                                e' custom oadt at level 99).

Notation "Σ ; Γ '⊢' e ':{' l '}' τ" := (typing Σ Γ e l τ)
                                         (at level 40,
                                          Γ constr at level 0,
                                          e custom oadt at level 99,
                                          l constr at level 99,
                                          τ custom oadt at level 99,
                                          format "Σ ;  Γ  '⊢'  e  ':{' l '}'  τ").

Notation "Σ ; Γ '⊢' e ':' τ" := (typing Σ Γ e _ τ)
                                         (at level 40,
                                          Γ constr at level 0,
                                          e custom oadt at level 99,
                                          τ custom oadt at level 99,
                                          only parsing).

Notation "Σ ; Γ '⊢' τ '::' κ" := (kinding Σ Γ τ κ)
                                   (at level 40,
                                    Γ constr at level 0,
                                    τ custom oadt at level 99,
                                    κ custom oadt at level 99).

Notation "Σ '⊢₁' D" := (gdef_typing Σ D) (at level 40,
                                          D constr at level 0).

Notation "Σ ; e '▷' τ" := (program_typing Σ e τ)
                            (at level 40,
                             e constr at level 0,
                             τ constr at level 0).

End notations.
