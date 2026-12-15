Set Implicit Arguments.

From Stdlib Require Import List.

Require Import Main_ott Main_Infra.

Implicit Types x : var.

Implicit Types G : env.

(* Erase recursively, including under a binder: inspect its body at a
   fresh variable, erase that body, then abstract the same name again.
   The height bounds the traversal even under lambdas and products. *)
Fixpoint erase_at (n:nat) (e:trm) : trm := match n with
 | 0 => e
 | S k => match view e with
   | v_trm_star | v_trm_top | v_trm_dangling _ | v_trm_var_f _ => e
   | v_trm_app a b => trm_app (erase_at k a) (erase_at k b)
   | v_trm_abs a A f =>
       let x := S (names_bound (f trm_star)) in
       trm_abs (erase_at k a) (erase_at k A)
               (from_atom x (erase_at k (f (trm_var_f x))))
   | v_trm_prod a A f =>
       let x := S (names_bound (f trm_star)) in
       trm_prod (erase_at k a) (erase_at k A)
                (from_atom x (erase_at k (f (trm_var_f x))))
   | v_trm_castup a b => trm_castup (erase_at k a) (erase_at k b)
   | v_trm_castdn a => trm_castdn (erase_at k a)
   | v_trm_anno a _ => erase_at k a
   end end.
Definition remove_anno (e:trm) := erase_at (height e) e.
Notation "[# e #]" := (remove_anno e) (at level 2).

Definition rem_anno_env (p:binding) :=
  match p with
  | bind_sub e A => bind_sub (remove_anno e) (remove_anno A)
  end.

Notation "{# E #}" := (List.map (fun xb => (fst xb, rem_anno_env (snd xb))) E) (at level 2).

Inductive dsub : env -> trm -> trm -> Prop :=
  | dsub_star : forall G, ok G -> dsub G trm_star trm_star
  | dsub_var_refl : forall G x e A,
      ok G -> binds x (bind_sub e A) G -> dsub G (trm_var_f x) (trm_var_f x)
  | dsub_var_trans : forall e1 A G x e2,
      binds x (bind_sub e1 A) G -> dsub G e1 e2 ->
      dsub G (trm_var_f x) e2
  | dsub_top : forall G e,
      ok G -> lc_trm e -> dsub G e trm_top
  | dsub_lam : forall L G e1 e2 e3 A,
      Body e1 -> Body e2 ->
      ok G ->
      (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e3#] [#A#])) (e1 (trm_var_f x)) (e2 (trm_var_f x))) ->
      dsub G (trm_abs e3 A e1) (trm_abs e3 A e2)
  | dsub_app : forall G e1 e2 A,
      lc_trm A ->
      dsub G e1 e2 -> dsub G (trm_app e1 A) (trm_app e2 A)
  | dsub_pi : forall L G e A B C D,
      Body B -> Body D ->
      dsub G C A ->
      (forall x, ~ In x L -> dsub (extend G x (bind_sub [#e#] [#C#])) (B (trm_var_f x)) (D (trm_var_f x))) ->
      dsub G (trm_prod e A B) (trm_prod e C D)
  | dsub_castup : forall G A e1 e2,
      lc_trm A -> dsub G e1 e2 -> dsub G (trm_castup A e1) (trm_castup A e2)
  | dsub_castdn : forall G e1 e2,
      dsub G e1 e2 -> dsub G (trm_castdn e1) (trm_castdn e2).

Inductive dir := inf | chk.

Inductive dtyping : dir -> env -> trm -> trm -> Prop :=
  | dtyping_star : forall G,
      dwf G -> dtyping inf G trm_star trm_star
  | dtyping_var : forall e G x A,
      dwf G -> binds x (bind_sub e A) G -> dtyping inf G (trm_var_f x) A
  | dtyping_top : forall G A,
      dtyping chk G A trm_star -> dtyping chk G trm_top A
  | dtyping_lam : forall L G e1 e2 A B,
      Body e2 -> Body B ->
      dtyping chk G e1 [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, ~ In x L ->
                 dtyping inf (extend G x (bind_sub [#e1#] [#A#])) (e2 (trm_var_f x)) (B (trm_var_f x))) ->
      dtyping inf G (trm_abs e1 A e2) (trm_prod [#e1#] [#A#] B)
  | dtyping_app : forall e3 G e A B C,
      Body C ->
      dtyping chk G A B ->
      dsub G [#A#] e3 ->
      dtyping inf G e (trm_prod e3 B C) ->
      dtyping inf G (trm_app e A) (C [#A#])
  | dtyping_pi : forall L G e A B,
      Body B ->
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      (forall x, ~ In x L ->
        dtyping chk (extend G x (bind_sub [#e#] [#A#])) (B (trm_var_f x)) trm_star) ->
      dtyping inf G (trm_prod e A B) trm_star
  | dtyping_castup : forall G e A B,
      dtyping chk G B trm_star ->
      dtyping inf G e A ->
      reduct [#B#] [#A#] ->
      dtyping inf G (trm_castup B e) [#B#]
  | dtyping_castdn : forall G e A B,
      dtyping chk G B trm_star ->
      dtyping inf G e A ->
      reduct [#A#] [#B#] ->
      dtyping chk G (trm_castdn e) B
  | dtyping_anno : forall G e A,
      dtyping chk G e A ->
      dtyping chk G A trm_star ->
      dtyping inf G (trm_anno e A) [#A#]
  | dtyping_sub : forall A G e B,
      dtyping inf G e A ->
      dsub G A [#B#] ->
      dtyping chk G B trm_star ->
      dtyping chk G e B
  | dtyping_chk : forall G e A,
      dtyping inf G e A ->
      dtyping chk G e A

with dwf : env -> Prop :=
  | dwf_nil : dwf empty
  | dwf_cons : forall G x e A,
      fresh x G ->
      dtyping chk G e [#A#] ->
      dtyping chk G A trm_star ->
      dwf (extend G x (bind_sub [#e#] [#A#])).

Theorem sub_to_bidir : forall G e1 e2 A,
  sub G e1 e2 A ->
  dsub G e1 e2 /\
  exists e1' e2',
    dtyping inf G e1' A /\ dtyping inf G e2' A /\
    [#e1'#] = e1 /\ [#e2'#] = e2.

Theorem bidir_to_sub : forall G d e1 e2 A,
  dtyping d G e1 A ->
  dtyping d G e2 A ->
  dsub G e1 e2 ->
  sub {#G#} [#e1#] [#e2#] [#A#].
