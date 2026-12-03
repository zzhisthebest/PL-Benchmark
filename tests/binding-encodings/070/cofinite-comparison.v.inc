(* Checking a binder at all fresh locals must compare its stored body,
   neither ignoring the bound occurrence nor confusing it with a free one. *)
From Stdlib Require Import Strings.String Lia.

Lemma close_preserves_observation : forall a b,O.indistinguishable a b ->
 forall k x,O.indistinguishable (decode (H.close k x (encode a)))
                               (decode (H.close k x (encode b))).
Proof.
 intros a b D; induction D; intros depth z; cbn;
 try solve [econstructor; eauto].
 destruct (String.eqb z x); cbn; constructor.
Qed.

Lemma open_preserves_observation : forall a b,O.indistinguishable a b ->
 forall k z,O.indistinguishable (O.open_ k (O.EFVar z) a)
                               (O.open_ k (O.EFVar z) b).
Proof.
 intros a b D; induction D; intros depth z; cbn;
 try solve [econstructor; eauto].
 case_decide; constructor.
Qed.

Fixpoint longest (xs:list atom) := match xs with
 | nil=>0 | cons x tail=> Nat.max (String.length x) (longest tail) end.
Lemma member_length x xs : x ∈ xs -> String.length x <= longest xs.
Proof. intro E; induction E; cbn; lia. Qed.

Lemma cofinite_observes_exactly_original a b k :
 O.indistinguishable a b <->
 exists L:aset,forall x:atom, x ∉ L ->
   O.indistinguishable (O.open_ k (O.EFVar x) a) (O.open_ k (O.EFVar x) b).
Proof.
 split.
 - intros D. exists ∅; intros; apply open_preserves_observation; exact D.
 - intros [L Q].
   set (z:=H.fresh_name (S (Nat.max (longest (elements L))
           (Nat.max (H.ceiling (encode a)) (H.ceiling (encode b)))))).
   assert (Z : z ∉ L).
   { intro M. pose proof (member_length z (elements L) (proj2 (elem_of_elements L z) M)) as N.
     unfold z in N; rewrite H.fresh_length in N; lia. }
   pose proof (close_preserves_observation _ _ (Q z Z) k z) as D.
   rewrite <- !opening_exactly_original in D.
   rewrite !H.cancel in D by (unfold z; rewrite H.fresh_length; lia).
   now rewrite !no_lost_inputs in D.
Qed.
Print Assumptions cofinite_observes_exactly_original.
