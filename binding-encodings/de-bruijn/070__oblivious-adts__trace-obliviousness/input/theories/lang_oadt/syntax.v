From oadt Require Import lang_oadt.base.

Implicit Types (b : bool) (x X y Y : atom) (L : aset).

Open Scope type_scope.

Notation olabel := bool (only parsing).

Notation LObliv := true (only parsing).

Notation LPub := false (only parsing).

Notation llabel := bool (only parsing).

Notation LLeak := true (only parsing).

Notation LSafe := false (only parsing).

Inductive expr :=

| EBVar (k : nat)


| EGVar (x : atom)

| EUnitT

| EBool (l : olabel)
| EProd (τ1 τ2 : expr)

| ESum (l : olabel) (τ1 τ2 : expr)

| EPi (l : llabel) (τ1 τ2: expr)

| EUnitV
| ELit (b : bool)

| EAbs (l : llabel) (τ e : expr)

| EApp (e1 e2 : expr)

| ELet (e1 e2 : expr)

| EIte (l : olabel) (e0 e1 e2 : expr)

| EPair (e1 e2 : expr)
| EProj (b : bool) (e : expr)

| EInj (l : olabel) (b : bool) (τ e : expr)

| ECase (l : olabel) (e0 : expr) (e1 : expr) (e2 : expr)

| EFold (X : atom) (e : expr)
| EUnfold (X : atom) (e : expr)

| ESec (e : expr)

| ETape (e : expr)

| EMux (e0 e1 e2 : expr)

| EBoxedLit (b : bool)
| EBoxedInj (b : bool) (τ e : expr)
.

Definition lexpr := (llabel * expr).

Variant gdef :=
| DADT (e : expr)
| DFun (T : lexpr) (e : expr)
| DOADT (τ e : expr)
.

Notation gctx := (amap gdef).

Module expr_notations.

Coercion ELit : bool >-> expr.

Notation "<{ e }>" := e (e custom oadt at level 99).

Notation "',(' e ')'" := e (in custom oadt at level 0,
                               e constr at level 0).

Notation "( x )" := x (in custom oadt, x at level 99).

Notation "x" := x (in custom oadt at level 0, x constr at level 0).

Notation "'bvar' x" := (EBVar x) (in custom oadt at level 0, x constr at level 0).


Notation "'gvar' x" := (EGVar x) (in custom oadt at level 0, x constr at level 0).

Notation "'lit' b" := (ELit b) (in custom oadt at level 0, b constr at level 0,
                                   only parsing).

Notation "'𝟙'" := EUnitT (in custom oadt at level 0).

Notation "'Unit'" := EUnitT (in custom oadt at level 0, only parsing).

Notation "'𝔹{' l '}'" := (EBool l) (in custom oadt at level 0,
                                       l constr at level 0,
                                       format "'𝔹{' l '}'").

Notation "'𝔹'" := (EBool LPub) (in custom oadt at level 0).

Notation "'Bool'" := (EBool LPub) (in custom oadt at level 0, only parsing).

Notation "'~𝔹'" := (EBool LObliv) (in custom oadt at level 0).

Notation "'~Bool'" := (EBool LObliv) (in custom oadt at level 0, only parsing).

Notation "τ1 * τ2" := (EProd τ1 τ2) (in custom oadt at level 3,
                                        τ1 custom oadt,
                                        τ2 custom oadt at level 0).

Notation "τ1 '+{' l '}' τ2" := (ESum l τ1 τ2) (in custom oadt at level 4,
                                                  l constr at level 0,
                                                  left associativity,
                                                  format "τ1  '+{' l '}'  τ2").

Notation "τ1 + τ2" := (ESum LPub τ1 τ2) (in custom oadt at level 4,
                                            left associativity).

Notation "τ1 ~+ τ2" := (ESum LObliv τ1 τ2) (in custom oadt at level 4,
                                               left associativity).

Notation "'Π' :{ l } τ1 , τ2" := (EPi l τ1 τ2)
                                   (in custom oadt at level 50,
                                       right associativity,
                                       format "Π :{ l } τ1 ,  τ2").

Notation "'Π' : τ1 , τ2" := (EPi LSafe τ1 τ2)
                              (in custom oadt at level 50,
                                  right associativity,
                                  format "Π : τ1 ,  τ2").

Notation "'Π' ~: τ1 , τ2" := (EPi LLeak τ1 τ2)
                               (in custom oadt at level 50,
                                   right associativity,
                                   format "Π ~: τ1 ,  τ2").

Notation "\ :{ l } τ '=>' e" := (EAbs l τ e)
                                  (in custom oadt at level 90,
                                      τ custom oadt at level 99,
                                      e custom oadt at level 99,
                                      left associativity,
                                      format "\ :{ l } τ  =>  e").

Notation "\ : τ '=>' e" := (EAbs LSafe τ e)
                             (in custom oadt at level 90,
                                 τ custom oadt at level 99,
                                 e custom oadt at level 99,
                                 left associativity,
                                 format "\ : τ  =>  e").

Notation "\ ~: τ '=>' e" := (EAbs LLeak τ e)
                              (in custom oadt at level 90,
                                  τ custom oadt at level 99,
                                  e custom oadt at level 99,
                                  left associativity,
                                  format "\ ~: τ  =>  e").

Notation "e1 e2" := (EApp e1 e2) (in custom oadt at level 2, left associativity).

Notation "()" := EUnitV (in custom oadt at level 0).

Notation "( x , y , .. , z )" := (EPair .. (EPair x y) .. z)
                                   (in custom oadt at level 0,
                                       x custom oadt at level 99,
                                       y custom oadt at level 99,
                                       z custom oadt at level 99).

Notation "'π@' b e" := (EProj b e) (in custom oadt at level 2,
                                       b constr at level 0,
                                       format "π@ b  e").

Notation "'π1' e" := (EProj true e) (in custom oadt at level 2).

Notation "'π2' e" := (EProj false e) (in custom oadt at level 2).

Notation "'s𝔹' e" := (ESec e) (in custom oadt at level 2).

Notation "'if{' l '}' e0 'then' e1 'else' e2" := (EIte l e0 e1 e2)
                                                   (in custom oadt at level 89,
                                                       l constr at level 0,
                                                       e0 custom oadt at level 99,
                                                       e1 custom oadt at level 99,
                                                       e2 custom oadt at level 99,
                                                       left associativity,
                                                       format "'if{' l '}'  e0  'then'  e1  'else'  e2").

Notation "'if' e0 'then' e1 'else' e2" := (EIte LPub e0 e1 e2)
                                            (in custom oadt at level 89,
                                                e0 custom oadt at level 99,
                                                e1 custom oadt at level 99,
                                                e2 custom oadt at level 99,
                                                left associativity).

Notation "'~if' e0 'then' e1 'else' e2" := (EIte LObliv e0 e1 e2)
                                             (in custom oadt at level 89,
                                                 e0 custom oadt at level 99,
                                                 e1 custom oadt at level 99,
                                                 e2 custom oadt at level 99).

Notation "'let' e1 'in' e2" := (ELet e1 e2)
                                 (in custom oadt at level 0,
                                     e1 custom oadt at level 99,
                                     e2 custom oadt at level 99).

Notation "'inj{' l '}@' b < τ > e" := (EInj l b τ e) (in custom oadt at level 2,
                                                         l constr at level 0,
                                                         b constr at level 0,
                                                         τ custom oadt at level 0,
                                                         format "'inj{' l '}@' b < τ >  e").

Notation "'inl{' l '}' < τ > e" := (EInj l true τ e) (in custom oadt at level 2,
                                                         τ custom oadt at level 0,
                                                         format "inl{ l } < τ >  e").

Notation "'inr{' l '}' < τ > e" := (EInj l false τ e) (in custom oadt at level 2,
                                                          τ custom oadt at level 0,
                                                          format "inr{ l } < τ >  e").

Notation "'inj@' b < τ > e" := (EInj LPub b τ e) (in custom oadt at level 2,
                                                     b constr at level 0,
                                                     τ custom oadt at level 0,
                                                     format "inj@ b < τ >  e").

Notation "'inl' < τ > e" := (EInj LPub true τ e) (in custom oadt at level 2,
                                                     τ custom oadt at level 0,
                                                     format "inl < τ >  e").

Notation "'inr' < τ > e" := (EInj LPub false τ e) (in custom oadt at level 2,
                                                      τ custom oadt at level 0,
                                                      format "inr < τ >  e").

Notation "'~inj@' b < τ > e" := (EInj LObliv b τ e) (in custom oadt at level 2,
                                                        b constr at level 0,
                                                        τ custom oadt at level 0,
                                                        format "~inj@ b < τ >  e").

Notation "'~inl' < τ > e" := (EInj LObliv true τ e) (in custom oadt at level 2,
                                                        τ custom oadt at level 0,
                                                        format "~inl < τ >  e").

Notation "'~inr' < τ > e" := (EInj LObliv false τ e) (in custom oadt at level 2,
                                                         τ custom oadt at level 0,
                                                         format "~inr < τ >  e").

Notation "'case{' l '}' e0 'of' e1 '|' e2" :=
  (ECase l e0 e1 e2) (in custom oadt at level 89,
                         l constr at level 0,
                         e0 custom oadt at level 99,
                         e1 custom oadt at level 99,
                         e2 custom oadt at level 99,
                         left associativity,
                         format "'case{' l '}'  e0  'of'  e1  '|'  e2").

Notation "'case' e0 'of' e1 '|' e2" :=
  (ECase LPub e0 e1 e2) (in custom oadt at level 89,
                            e0 custom oadt at level 99,
                            e1 custom oadt at level 99,
                            e2 custom oadt at level 99,
                            left associativity).

Notation "'~case' e0 'of' e1 '|' e2" :=
  (ECase LObliv e0 e1 e2) (in custom oadt at level 89,
                              e0 custom oadt at level 99,
                              e1 custom oadt at level 99,
                              e2 custom oadt at level 99,
                              left associativity).

Notation "'fold' < X > e" := (EFold X e) (in custom oadt at level 2,
                                             X custom oadt at level 0,
                                             format "fold < X >  e").

Notation "'unfold' < X > e" := (EUnfold X e) (in custom oadt at level 2,
                                                 X custom oadt at level 0,
                                                 format "unfold < X >  e").

Notation "'tape' e" := (ETape e) (in custom oadt at level 2).

Notation "'mux' e0 e1 e2" := (EMux e0 e1 e2) (in custom oadt at level 2,
                                                 e0 custom oadt at level 0,
                                                 e1 custom oadt at level 0,
                                                 e2 custom oadt at level 0).

Notation "[ b ]" := (EBoxedLit b) (in custom oadt at level 0,
                                      b constr at level 0).

Notation "[ 'inj@' b < τ > e ]" := (EBoxedInj b τ e)
                                     (in custom oadt at level 0,
                                         b constr at level 0,
                                         τ custom oadt at level 0,
                                         e custom oadt at level 0,
                                         format "[ inj@ b < τ >  e ]").

Notation "[ 'inl' < τ > e ]" := (EBoxedInj true τ e)
                                  (in custom oadt at level 0,
                                      τ custom oadt at level 0,
                                      e custom oadt at level 0,
                                      format "[ inl < τ >  e ]").

Notation "[ 'inr' < τ > e ]" := (EBoxedInj false τ e)
                                  (in custom oadt at level 0,
                                      τ custom oadt at level 0,
                                      e custom oadt at level 0,
                                      format "[ inr < τ >  e ]").

Notation "'ite' e0 e1 e2" := (if e0 then e1 else e2)
                               (in custom oadt at level 2,
                                   e0 constr at level 0,
                                   e1 custom oadt at level 0,
                                   e2 custom oadt at level 0).

Notation "'r𝔹' e" := <{ ~if e then true else false }> (in custom oadt at level 2).

End expr_notations.

Section definitions.

Import expr_notations.



Reserved Notation "e '≈' e'" (at level 40).

Inductive indistinguishable : expr -> expr -> Prop :=
| IBVar k : <{ bvar k }> ≈ <{ bvar k }>
| IGVar x : <{ gvar x }> ≈ <{ gvar x }>
| IPi l τ1 τ1' τ2 τ2' :
    τ1 ≈ τ1' ->
    τ2 ≈ τ2' ->
    <{ Π:{l}τ1, τ2 }> ≈ <{ Π:{l}τ1', τ2' }>
| IAbs l τ τ' e e' :
    τ ≈ τ' ->
    e ≈ e' ->
    <{ \:{l}τ => e }> ≈ <{ \:{l}τ' => e' }>
| IApp e1 e1' e2 e2' :
    e1 ≈ e1' ->
    e2 ≈ e2' ->
    <{ e1 e2 }> ≈ <{ e1' e2' }>
| ILet e1 e1' e2 e2' :
    e1 ≈ e1' ->
    e2 ≈ e2' ->
    <{ let e1 in e2 }> ≈ <{ let e1' in e2' }>
| IUnitT : <{ 𝟙 }> ≈ <{ 𝟙 }>
| IUnitV : <{ () }> ≈ <{ () }>
| IBool l : <{ 𝔹{l} }> ≈ <{ 𝔹{l} }>
| ILit b : <{ lit b }> ≈ <{ lit b }>
| ISec e e' :
    e ≈ e' ->
    <{ s𝔹 e }> ≈ <{ s𝔹 e' }>
| IIte l e0 e0' e1 e1' e2 e2' :
    e0 ≈ e0' ->
    e1 ≈ e1' ->
    e2 ≈ e2' ->
    <{ if{l} e0 then e1 else e2 }> ≈ <{ if{l} e0' then e1' else e2' }>
| IProd τ1 τ1' τ2 τ2' :
    τ1 ≈ τ1' ->
    τ2 ≈ τ2' ->
    <{ τ1 * τ2 }> ≈ <{ τ1' * τ2' }>
| IPair e1 e1' e2 e2' :
    e1 ≈ e1' ->
    e2 ≈ e2' ->
    <{ (e1, e2) }> ≈ <{ (e1', e2') }>
| IProj b e e' :
    e ≈ e' ->
    <{ π@b e }> ≈ <{ π@b e' }>
| ISum l τ1 τ1' τ2 τ2' :
    τ1 ≈ τ1' ->
    τ2 ≈ τ2' ->
    <{ τ1 +{l} τ2 }> ≈ <{ τ1' +{l} τ2' }>
| IInj l b τ τ' e e' :
    τ ≈ τ' ->
    e ≈ e' ->
    <{ inj{l}@b<τ> e }> ≈ <{ inj{l}@b<τ'> e' }>
| ICase l e0 e0' e1 e1' e2 e2' :
    e0 ≈ e0' ->
    e1 ≈ e1' ->
    e2 ≈ e2' ->
    <{ case{l} e0 of e1 | e2 }> ≈ <{ case{l} e0' of e1' | e2' }>
| IFold X e e' :
    e ≈ e' ->
    <{ fold<X> e }> ≈ <{ fold<X> e' }>
| IUnfold X e e' :
    e ≈ e' ->
    <{ unfold<X> e }> ≈ <{ unfold<X> e' }>
| ITape e e' :
    e ≈ e' ->
    <{ tape e }> ≈ <{ tape e' }>
| IMux e0 e0' e1 e1' e2 e2' :
    e0 ≈ e0' ->
    e1 ≈ e1' ->
    e2 ≈ e2' ->
    <{ mux e0 e1 e2 }> ≈ <{ mux e0' e1' e2' }>

| IBoxedLit b b' :

    <{ [b] }> ≈ <{ [b'] }>
| IBoxedInj b b' τ e e' :

    <{ [inj@b<τ> e] }> ≈ <{ [inj@b'<τ> e'] }>

where "e '≈' e'" := (indistinguishable e e').

Definition up_ren (f:nat -> nat) i := match i with 0 => 0 | S j => S (f j) end.
Fixpoint ren (f:nat -> nat) (e:expr) : expr := match e with
 | EBVar i => EBVar (f i)
 | EGVar x => EGVar x
 | EUnitT => EUnitT
 | EBool l => EBool l
 | EProd a b => EProd (ren f a) (ren f b)
 | ESum l a b => ESum l (ren f a) (ren f b)
 | EPi l a b => EPi l (ren f a) (ren (up_ren f) b)
 | EUnitV => EUnitV
 | ELit b => ELit b
 | EAbs l a b => EAbs l (ren f a) (ren (up_ren f) b)
 | EApp a b => EApp (ren f a) (ren f b)
 | ELet a b => ELet (ren f a) (ren (up_ren f) b)
 | EIte l a b c => EIte l (ren f a) (ren f b) (ren f c)
 | EPair a b => EPair (ren f a) (ren f b)
 | EProj l a => EProj l (ren f a)
 | EInj l tag a b => EInj l tag (ren f a) (ren f b)
 | ECase l a b c => ECase l (ren f a) (ren (up_ren f) b) (ren (up_ren f) c)
 | EFold x a => EFold x (ren f a)
 | EUnfold x a => EUnfold x (ren f a)
 | ESec a => ESec (ren f a)
 | ETape a => ETape (ren f a)
 | EMux a b c => EMux (ren f a) (ren f b) (ren f c)
 | EBoxedLit b => EBoxedLit b
 | EBoxedInj b a v => EBoxedInj b a v
 end.
Definition up_sub (f:nat -> expr) i := match i with 0 => EBVar 0 | S j => ren S (f j) end.
Fixpoint replace_ix (f:nat -> expr) (e:expr) : expr := match e with
 | EBVar i => f i
 | EGVar x => EGVar x
 | EUnitT => EUnitT
 | EBool l => EBool l
 | EProd a b => EProd (replace_ix f a) (replace_ix f b)
 | ESum l a b => ESum l (replace_ix f a) (replace_ix f b)
 | EPi l a b => EPi l (replace_ix f a) (replace_ix (up_sub f) b)
 | EUnitV => EUnitV
 | ELit b => ELit b
 | EAbs l a b => EAbs l (replace_ix f a) (replace_ix (up_sub f) b)
 | EApp a b => EApp (replace_ix f a) (replace_ix f b)
 | ELet a b => ELet (replace_ix f a) (replace_ix (up_sub f) b)
 | EIte l a b c => EIte l (replace_ix f a) (replace_ix f b) (replace_ix f c)
 | EPair a b => EPair (replace_ix f a) (replace_ix f b)
 | EProj l a => EProj l (replace_ix f a)
 | EInj l tag a b => EInj l tag (replace_ix f a) (replace_ix f b)
 | ECase l a b c => ECase l (replace_ix f a) (replace_ix (up_sub f) b) (replace_ix (up_sub f) c)
 | EFold x a => EFold x (replace_ix f a)
 | EUnfold x a => EUnfold x (replace_ix f a)
 | ESec a => ESec (replace_ix f a)
 | ETape a => ETape (replace_ix f a)
 | EMux a b c => EMux (replace_ix f a) (replace_ix f b) (replace_ix f c)
 | EBoxedLit b => EBoxedLit b
 | EBoxedInj b a v => EBoxedInj b a v
 end.
Definition open s := replace_ix (fun i => match i with 0 => s | S j => EBVar j end).

Notation "e ^ s" := (open s e) (in custom oadt at level 20).

Reserved Notation "'{' x '↦' s '}' e" (in custom oadt at level 20, x constr).

Inductive otval : expr -> Prop :=
| OVUnitT : otval <{ 𝟙 }>
| OVOBool : otval <{ ~𝔹 }>
| OVProd ω1 ω2 : otval ω1 -> otval ω2 -> otval <{ ω1 * ω2 }>
| OVOSum ω1 ω2 : otval ω1 -> otval ω2 -> otval <{ ω1 ~+ ω2 }>
.

Inductive oval : expr -> Prop :=
| OVUnitV : oval <{ () }>
| OVBoxedLit b : oval <{ [b] }>
| OVPair v1 v2 : oval v1 -> oval v2 -> oval <{ (v1, v2) }>
| OVBoxedInj b ω v : otval ω -> oval v -> oval <{ [inj@b<ω> v] }>
.

Inductive lc : nat -> expr -> Prop :=
| LCVar d i : i < d -> lc d <{ bvar i }>
| LCGVar d x : lc d <{ gvar x }>
| LCPi d l τ1 τ2 :
    lc (S d) τ2 ->
    lc d τ1 -> lc d <{ Π:{l}τ1, τ2 }>
| LCAbs d l τ e :
    lc (S d) e ->
    lc d τ -> lc d <{ \:{l}τ => e }>
| LCLet d e1 e2 :
    lc (S d) e2 ->
    lc d e1 -> lc d <{ let e1 in e2 }>
| LCCase d l e0 e1 e2 :
    lc (S d) e1 ->
    lc (S d) e2 ->
    lc d e0 -> lc d <{ case{l} e0 of e1 | e2 }>

| LCUnitT d : lc d <{ 𝟙 }>
| LCUnitV d : lc d <{ () }>
| LCBool d l : lc d <{ 𝔹{l} }>
| LCApp d e1 e2 : lc d e1 -> lc d e2 -> lc d <{ e1 e2 }>
| LCLit d b : lc d <{ lit b }>
| LCSec d e : lc d e -> lc d <{ s𝔹 e }>
| LCIte d l e0 e1 e2 : lc d e0 -> lc d e1 -> lc d e2 -> lc d <{ if{l} e0 then e1 else e2 }>
| LCProd d τ1 τ2 : lc d τ1 -> lc d τ2 -> lc d <{ τ1 * τ2 }>
| LCPair d e1 e2 : lc d e1 -> lc d e2 -> lc d <{ (e1, e2) }>
| LCProj d b e : lc d e -> lc d <{ π@b e }>
| LCSum d l τ1 τ2 : lc d τ1 -> lc d τ2 -> lc d <{ τ1 +{l} τ2 }>
| LCInj d l b τ e : lc d τ -> lc d e -> lc d <{ inj{l}@b<τ> e }>
| LCFold d X e : lc d e -> lc d <{ fold<X> e }>
| LCUnfold d X e : lc d e -> lc d <{ unfold<X> e }>
| LCTape d e : lc d e -> lc d <{ tape e }>
| LCMux d e0 e1 e2 : lc d e0 -> lc d e1 -> lc d e2 -> lc d <{ mux e0 e1 e2 }>
| LCBoxedLit d b : lc d <{ [b] }>

| LCBoxedInj d b ω v : otval ω -> oval v -> lc d <{ [inj@b<ω> v] }>
.

End definitions.

Module notations.

Export expr_notations.

Notation "e '≈' e'" := (indistinguishable e e') (at level 40).



Notation "e ^ s" := (open s e) (in custom oadt at level 20).

End notations.
