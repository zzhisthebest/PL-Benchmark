(* The audit copy exposes the stored syntax. Original is independently
   compiled from the same-numbered formal Rocq task, not from a variant. *)
From oadt Require Import lang_oadt.binding_witness lang_oadt.reference lang_oadt.base.
From Stdlib Require Import PeanoNat.
Module O := reference.
Module H := binding_witness.Syntax.
Fixpoint encode (e:O.expr) : H.raw := match e with
 | O.EBVar i => H.r_EBVar i
 | O.EFVar x => H.r_EFVar x
 | O.EGVar x => H.r_EGVar x
 | O.EUnitT => H.r_EUnitT
 | O.EBool l => H.r_EBool l
 | O.EProd a b => H.r_EProd (encode a) (encode b)
 | O.ESum l a b => H.r_ESum l (encode a) (encode b)
 | O.EPi l a b => H.r_EPi l (encode a) (encode b)
 | O.EUnitV => H.r_EUnitV
 | O.ELit l => H.r_ELit l
 | O.EAbs l a b => H.r_EAbs l (encode a) (encode b)
 | O.EApp a b => H.r_EApp (encode a) (encode b)
 | O.ELet a b => H.r_ELet (encode a) (encode b)
 | O.EIte l a b c => H.r_EIte l (encode a) (encode b) (encode c)
 | O.EPair a b => H.r_EPair (encode a) (encode b)
 | O.EProj l a => H.r_EProj l (encode a)
 | O.EInj l h a b => H.r_EInj l h (encode a) (encode b)
 | O.ECase l a b c => H.r_ECase l (encode a) (encode b) (encode c)
 | O.EFold x a => H.r_EFold x (encode a)
 | O.EUnfold x a => H.r_EUnfold x (encode a)
 | O.ESec a => H.r_ESec (encode a)
 | O.ETape a => H.r_ETape (encode a)
 | O.EMux a b c => H.r_EMux (encode a) (encode b) (encode c)
 | O.EBoxedLit l => H.r_EBoxedLit l
 | O.EBoxedInj l a b => H.r_EBoxedInj l (encode a) (encode b)
 end.
Fixpoint decode (e:H.raw) : O.expr := match e with
 | H.r_EBVar i => O.EBVar i
 | H.r_EFVar x => O.EFVar x
 | H.r_EGVar x => O.EGVar x
 | H.r_EUnitT => O.EUnitT
 | H.r_EBool l => O.EBool l
 | H.r_EProd a b => O.EProd (decode a) (decode b)
 | H.r_ESum l a b => O.ESum l (decode a) (decode b)
 | H.r_EPi l a b => O.EPi l (decode a) (decode b)
 | H.r_EUnitV => O.EUnitV
 | H.r_ELit l => O.ELit l
 | H.r_EAbs l a b => O.EAbs l (decode a) (decode b)
 | H.r_EApp a b => O.EApp (decode a) (decode b)
 | H.r_ELet a b => O.ELet (decode a) (decode b)
 | H.r_EIte l a b c => O.EIte l (decode a) (decode b) (decode c)
 | H.r_EPair a b => O.EPair (decode a) (decode b)
 | H.r_EProj l a => O.EProj l (decode a)
 | H.r_EInj l h a b => O.EInj l h (decode a) (decode b)
 | H.r_ECase l a b c => O.ECase l (decode a) (decode b) (decode c)
 | H.r_EFold x a => O.EFold x (decode a)
 | H.r_EUnfold x a => O.EUnfold x (decode a)
 | H.r_ESec a => O.ESec (decode a)
 | H.r_ETape a => O.ETape (decode a)
 | H.r_EMux a b c => O.EMux (decode a) (decode b) (decode c)
 | H.r_EBoxedLit l => O.EBoxedLit l
 | H.r_EBoxedInj l a b => O.EBoxedInj l (decode a) (decode b)
 end.
Lemma no_lost_inputs e : decode (encode e)=e.
Proof. induction e; cbn; congruence. Qed.
Lemma no_extra_syntax e : encode (decode e)=e.
Proof. induction e; cbn; congruence. Qed.
Lemma opening_exactly_original e : forall k u,
 H.at_depth k (encode u) (encode e) = encode (O.open_ k u e).
Proof. induction e; intros; cbn; try reflexivity;
 try solve [repeat match goal with IH : forall k u, _ = _ |- _ => progress rewrite IH end; reflexivity].
 destruct (Nat.eqb k0 k) eqn:E; case_decide; try reflexivity;
 [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E]; congruence.
Qed.
Print Assumptions opening_exactly_original.
