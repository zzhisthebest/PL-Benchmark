Definition next_map b z (rho:atom->atom) c := N.exchange (rho b) z (rho c).
Definition usable (rho:atom->atom) := forall a b, rho a=rho b -> a=b.
Lemma next_same b z rho : next_map b z rho b=z.
Proof. unfold next_map,N.exchange; destruct (Atom.eq_dec (rho b) (rho b)); congruence. Qed.
Lemma next_other b z rho c : usable rho -> c<>b -> rho c<>z -> next_map b z rho c=rho c.
Proof. unfold next_map,N.exchange,usable; intros U N F; destruct (Atom.eq_dec (rho b) (rho c));
 [apply U in e; congruence| destruct (Atom.eq_dec z (rho c)); congruence]. Qed.
Lemma exchange_twice x y z : N.exchange x y (N.exchange x y z)=z.
Proof. unfold N.exchange; repeat destruct Atom.eq_dec; congruence. Qed.
Lemma next_usable b z rho : usable rho -> usable (next_map b z rho).
Proof. intros U p q E. apply U. apply (f_equal (N.exchange (rho b) z)) in E.
 unfold next_map in E; repeat rewrite exchange_twice in E; assumption. Qed.
Lemma chart_binder xs ys a f rho b :
 usable rho -> charts xs ys a (add b f) rho ->
 let z:=proj1_sig (atom_fresh a) in
 charts (b::xs) (z::ys) (add z a) f (next_map b z rho).
Proof.
 intros U [E H]. destruct (atom_fresh a) as [z F]; cbn. split; [cbn; lia|].
 intros c C. destruct (H c ltac:(fsetdec)) as [Ec Ic].
 destruct (Atom.eq_dec c b) as [->|N]; cbn.
 - rewrite next_same; destruct (Atom.eq_dec b b); [split; [reflexivity|fsetdec]|contradiction].
 - rewrite next_other by (first [exact U|assumption|intro Q; rewrite Q in Ic; contradiction]).
   destruct (Atom.eq_dec c b); [contradiction|split; [assumption|fsetdec]].
Qed.
