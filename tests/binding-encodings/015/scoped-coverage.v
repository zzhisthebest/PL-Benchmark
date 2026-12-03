From Ref Require Syntax.
Require Subject.
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
Module O := Ref.Syntax.
Module D := Subject.
Definition extend {n} (x:nat) (f:Ref.fintype.fin n -> nat) := @Ref.fintype.scons nat n x f.
Fixpoint quoteV {n} (p:O.value n) : (Ref.fintype.fin n -> nat) -> nat -> D.value :=
 match p with
 | @O.var_value _ a0 => fun f next => D.var_value (f a0)
 | @O.u _  => fun f next => D.u 
 | @O.pair _ a0 a1 => fun f next => D.pair (quoteV a0 f next) (quoteV a1 f next)
 | @O.inj _ a0 a1 => fun f next => D.inj a0 (quoteV a1 f next)
 | @O.thunk _ a0 => fun f next => D.thunk (quoteC a0 f next)
 end
with quoteC {n} (p:O.comp n) : (Ref.fintype.fin n -> nat) -> nat -> D.comp :=
 match p with
 | @O.cu _  => fun f next => D.cu 
 | @O.force _ a0 => fun f next => D.force (quoteV a0 f next)
 | @O.lambda _ a0 => fun f next => D.lambda next (quoteC a0 (extend next f) (S next))
 | @O.app _ a0 a1 => fun f next => D.app (quoteC a0 f next) (quoteV a1 f next)
 | @O.tuple _ a0 a1 => fun f next => D.tuple (quoteC a0 f next) (quoteC a1 f next)
 | @O.ret _ a0 => fun f next => D.ret (quoteV a0 f next)
 | @O.letin _ a0 a1 => fun f next => D.letin (quoteC a0 f next) next (quoteC a1 (extend next f) (S next))
 | @O.proj _ a0 a1 => fun f next => D.proj a0 (quoteC a1 f next)
 | @O.caseZ _ a0 => fun f next => D.caseZ (quoteV a0 f next)
 | @O.caseS _ a0 a1 a2 => fun f next => D.caseS (quoteV a0 f next) next (quoteC a1 (extend next f) (S next)) next (quoteC a2 (extend next f) (S next))
 | @O.caseP _ a0 a1 => fun f next => D.caseP (quoteV a0 f next) next (S next) (quoteC a1 (extend (S next) (extend next f)) (S (S next)))
 end.
Fixpoint faithfulV {n} (p:O.value n) : (Ref.fintype.fin n -> nat) -> D.value -> Prop :=
 match p with
 | @O.var_value _ a0 => fun f q => match q with D.var_value d0 => f a0=d0 | _=>False end
 | @O.u _  => fun f q => match q with D.u  => True | _=>False end
 | @O.pair _ a0 a1 => fun f q => match q with D.pair d0 d1 => faithfulV a0 f d0 /\ faithfulV a1 f d1 | _=>False end
 | @O.inj _ a0 a1 => fun f q => match q with D.inj d0 d1 => a0=d0 /\ faithfulV a1 f d1 | _=>False end
 | @O.thunk _ a0 => fun f q => match q with D.thunk d0 => faithfulC a0 f d0 | _=>False end
 end
with faithfulC {n} (p:O.comp n) : (Ref.fintype.fin n -> nat) -> D.comp -> Prop :=
 match p with
 | @O.cu _  => fun f q => match q with D.cu  => True | _=>False end
 | @O.force _ a0 => fun f q => match q with D.force d0 => faithfulV a0 f d0 | _=>False end
 | @O.lambda _ a0 => fun f q => match q with D.lambda x0 d0 => faithfulC a0 (extend x0 f) d0 | _=>False end
 | @O.app _ a0 a1 => fun f q => match q with D.app d0 d1 => faithfulC a0 f d0 /\ faithfulV a1 f d1 | _=>False end
 | @O.tuple _ a0 a1 => fun f q => match q with D.tuple d0 d1 => faithfulC a0 f d0 /\ faithfulC a1 f d1 | _=>False end
 | @O.ret _ a0 => fun f q => match q with D.ret d0 => faithfulV a0 f d0 | _=>False end
 | @O.letin _ a0 a1 => fun f q => match q with D.letin d0 x1 d1 => faithfulC a0 f d0 /\ faithfulC a1 (extend x1 f) d1 | _=>False end
 | @O.proj _ a0 a1 => fun f q => match q with D.proj d0 d1 => a0=d0 /\ faithfulC a1 f d1 | _=>False end
 | @O.caseZ _ a0 => fun f q => match q with D.caseZ d0 => faithfulV a0 f d0 | _=>False end
 | @O.caseS _ a0 a1 a2 => fun f q => match q with D.caseS d0 x1 d1 x2 d2 => faithfulV a0 f d0 /\ faithfulC a1 (extend x1 f) d1 /\ faithfulC a2 (extend x2 f) d2 | _=>False end
 | @O.caseP _ a0 a1 => fun f q => match q with D.caseP d0 x1 y1 d1 => faithfulV a0 f d0 /\ faithfulC a1 (extend y1 (extend x1 f)) d1 | _=>False end
 end.
Scheme refV := Induction for O.value Sort Prop with refC := Induction for O.comp Sort Prop.
Combined Scheme refs from refV,refC.
Lemma scope_extend n s (f:Ref.fintype.fin n -> nat) x :
 (forall i, existsb (Nat.eqb (f i)) s = true) ->
 forall i, existsb (Nat.eqb (extend x f i)) (x::s) = true.
Proof. intros H [i|]; cbn; [rewrite H, Bool.orb_true_r|rewrite Nat.eqb_refl]; reflexivity. Qed.
Lemma quote_scoped n :
 (forall (p:O.value n) s f next, (forall i, existsb (Nat.eqb (f i)) s = true) ->
 D.scoped_value s (quoteV p f next) = true) /\
 (forall (p:O.comp n) s f next, (forall i, existsb (Nat.eqb (f i)) s = true) ->
 D.scoped_comp s (quoteC p f next) = true).
Proof.
 apply (refs
   (fun n p => forall s f next, (forall i, existsb (Nat.eqb (f i)) s = true) ->
     D.scoped_value s (@quoteV n p f next) = true)
   (fun n p => forall s f next, (forall i, existsb (Nat.eqb (f i)) s = true) ->
     D.scoped_comp s (@quoteC n p f next) = true));
 intros; cbn; repeat rewrite Bool.andb_true_iff; intuition eauto using scope_extend.
Qed.

Lemma quote_faithful n :
 (forall (p:O.value n) f next, faithfulV p f (quoteV p f next)) /\
 (forall (p:O.comp n) f next, faithfulC p f (quoteC p f next)).
Proof. apply (refs (fun n p => forall f next, faithfulV p f (@quoteV n p f next))
                   (fun n p => forall f next, faithfulC p f (@quoteC n p f next)));
 intros; cbn; intuition. Qed.

Definition separated {n} (f:Ref.fintype.fin n -> nat) next :=
 (forall i j, f i=f j -> i=j) /\ (forall i, f i < next).
Lemma distinct_under_binder n (f:Ref.fintype.fin n -> nat) next :
 separated f next -> separated (extend next f) (S next).
Proof.
 intros [U B]; split.
 - intros [i|] [j|]; cbn; intro E; try reflexivity; try (f_equal; auto).
   all: exfalso; first [specialize (B i) | specialize (B j)]; lia.
 - intros [i|]; cbn; [specialize (B i)|]; lia.
Qed.
Print Assumptions quote_scoped.
Print Assumptions quote_faithful.
Print Assumptions distinct_under_binder.
Definition slots n := nat -> option (Ref.fintype.fin n).
Definition add_slot {n} (x:nat) (g:slots n) : slots (S n) :=
 fun z => if Nat.eqb z x then Some None else option_map (@Some _) (g z).
Definition opt_join {A B} (i:option A) (f:A -> option B) :=
 match i with None=>None | Some x=>f x end.
Fixpoint readV (p:D.value) : forall n, slots n -> option (O.value n) :=
 match p with
 | D.var_value d0 => fun n g => opt_join (g d0) (fun z0 => Some (@O.var_value n z0))
 | D.u  => fun n g => Some (@O.u n )
 | D.pair d0 d1 => fun n g => opt_join (readV d0 n g) (fun z0 => opt_join (readV d1 n g) (fun z1 => Some (@O.pair n z0 z1)))
 | D.inj d0 d1 => fun n g => opt_join (readV d1 n g) (fun z1 => Some (@O.inj n d0 z1))
 | D.thunk d0 => fun n g => opt_join (readC d0 n g) (fun z0 => Some (@O.thunk n z0))
 end
with readC (p:D.comp) : forall n, slots n -> option (O.comp n) :=
 match p with
 | D.cu  => fun n g => Some (@O.cu n )
 | D.force d0 => fun n g => opt_join (readV d0 n g) (fun z0 => Some (@O.force n z0))
 | D.lambda x0 d0 => fun n g => opt_join (readC d0 (S n) (add_slot x0 g)) (fun z0 => Some (@O.lambda n z0))
 | D.app d0 d1 => fun n g => opt_join (readC d0 n g) (fun z0 => opt_join (readV d1 n g) (fun z1 => Some (@O.app n z0 z1)))
 | D.tuple d0 d1 => fun n g => opt_join (readC d0 n g) (fun z0 => opt_join (readC d1 n g) (fun z1 => Some (@O.tuple n z0 z1)))
 | D.ret d0 => fun n g => opt_join (readV d0 n g) (fun z0 => Some (@O.ret n z0))
 | D.letin d0 x1 d1 => fun n g => opt_join (readC d0 n g) (fun z0 => opt_join (readC d1 (S n) (add_slot x1 g)) (fun z1 => Some (@O.letin n z0 z1)))
 | D.proj d0 d1 => fun n g => opt_join (readC d1 n g) (fun z1 => Some (@O.proj n d0 z1))
 | D.caseZ d0 => fun n g => opt_join (readV d0 n g) (fun z0 => Some (@O.caseZ n z0))
 | D.caseS d0 x1 d1 x2 d2 => fun n g => opt_join (readV d0 n g) (fun z0 => opt_join (readC d1 (S n) (add_slot x1 g)) (fun z1 => opt_join (readC d2 (S n) (add_slot x2 g)) (fun z2 => Some (@O.caseS n z0 z1 z2))))
 | D.caseP d0 x1 y1 d1 => fun n g => opt_join (readV d0 n g) (fun z0 => opt_join (readC d1 (S (S n)) (add_slot y1 (add_slot x1 g))) (fun z1 => Some (@O.caseP n z0 z1)))
 end.
Definition inverses {n} (f:Ref.fintype.fin n -> nat) (g:slots n) next :=
 forall i, g (f i)=Some i /\ f i < next.
Lemma inverse_at_binder n (f:Ref.fintype.fin n -> nat) (g:slots n) next :
 inverses f g next -> inverses (extend next f) (add_slot next g) (S next).
Proof. intro H; intros [i|]; unfold add_slot; cbn.
 - destruct (H i) as [E L]. assert (N:Nat.eqb (f i) next=false) by (apply Nat.eqb_neq; lia).
   rewrite N,E; cbn; auto with arith.
 - rewrite Nat.eqb_refl; auto with arith.
Qed.
Lemma roundtrip n :
 (forall (p:O.value n) f g next, inverses f g next -> readV (quoteV p f next) n g = Some p) /\
 (forall (p:O.comp n) f g next, inverses f g next -> readC (quoteC p f next) n g = Some p).
Proof.
 apply (refs
   (fun n p => forall f g next, inverses f g next -> readV (quoteV p f next) n g=Some p)
   (fun n p => forall f g next, inverses f g next -> readC (quoteC p f next) n g=Some p));
 intros; cbn; repeat match goal with
 | IH : forall _ _ _, _ -> _ = Some _ |- context [readV (quoteV ?a ?f ?k) ?n ?g] =>
     rewrite (IH f g k) by (eauto using inverse_at_binder)
 | IH : forall _ _ _, _ -> _ = Some _ |- context [readC (quoteC ?a ?f ?k) ?n ?g] =>
     rewrite (IH f g k) by (eauto using inverse_at_binder)
 end; try reflexivity.
 match goal with I : inverses ?f ?g ?next |- context [?g (?f ?i)] => rewrite (proj1 (I i)); reflexivity end.
Qed.
Print Assumptions roundtrip.

(* Supply a concrete context for every original size n. *)
Fixpoint slot_name n : Ref.fintype.fin n -> nat :=
 match n with 0=>fun i=>False_rect _ i | S k=>extend k (slot_name k) end.
Fixpoint slot_index n : slots n :=
 match n with 0=>fun _=>None | S k=>add_slot k (slot_index k) end.
Lemma canonical_inverse n : inverses (slot_name n) (slot_index n) n.
Proof. induction n; [intros []| apply inverse_at_binder; exact IHn]. Qed.
Lemma every_original_computation_roundtrips n (p:O.comp n) :
 readC (quoteC p (slot_name n) n) n (slot_index n) = Some p.
Proof. apply (proj2 (roundtrip n)); apply canonical_inverse. Qed.
Print Assumptions every_original_computation_roundtrips.
