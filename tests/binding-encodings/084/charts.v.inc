Fixpoint along (xs ys:list atom) z := match xs,ys with
 | x::xt,y::yt=>if Atom.eq_dec z x then y else along xt yt z
 | _,_=>z end.
Lemma round_name xs ys z : length xs=length ys ->
 write_typ ys empty (read_name xs z)=N.typ_var_f (along xs ys z).
Proof.
 revert ys; induction xs as [|x xs IH]; intros [|y ys] H; cbn in *; try discriminate; try reflexivity.
 unfold read_name in *; cbn. destruct (Atom.eq_dec z x); cbn; [reflexivity|].
 specialize (IH ys ltac:(lia)). destruct (whereis z xs) as [i|] eqn:P; cbn in *; [|exact IH].
 unfold write_slot in *; cbn; destruct (nth_error ys i); [exact IH| discriminate].
Qed.
Lemma at_root_slot (xs ys:list atom) i : length xs=length ys ->
 write_slot ys (length xs+i)= N.typ_exterior i.
Proof. intro L; unfold write_slot. rewrite (proj2 (nth_error_None ys (length xs+i)) ltac:(lia)).
 f_equal; lia. Qed.
Definition charts (xs ys: list atom) (a f:atoms) (rho:atom->atom) :=
 length xs=length ys /\ (forall z, z \in f -> rho z=along xs ys z /\ rho z \in a).
Lemma charts_sub xs ys a f h rho : f [<=] h -> charts xs ys a h rho -> charts xs ys a f rho.
Proof. intros S [E K]; split; [assumption|intros; apply K; fsetdec]. Qed.
Lemma chart_variable xs ys avoid support rho z :
 charts xs ys avoid support rho -> z \in support ->
 N.typ_var_f (rho z)=write_typ ys avoid (read_name xs z).
Proof. intros [E H] I; destruct (H _ I) as [-> _].
 unfold read_name; destruct (whereis z xs) eqn:P; cbn;
 pose proof (round_name xs ys z E) as K; unfold read_name in K; rewrite P in K; cbn in K; symmetry; exact K.
Qed.
