Require Export NominalNormalForms.
From Stdlib Require Import List.
Import ListNotations.

Inductive read_nf : scope -> domain_nf -> nf -> Prop :=
| rn_type G i a A : read_typ G a A -> read_nf G (d_dom (d_univ i) a) A
| rn_zero G : read_nf G (d_dom d_nat d_zero) nf_zero
| rn_succ G m M : read_nf G (d_dom d_nat m) M -> read_nf G (d_dom d_nat (d_succ m)) (nf_succ M)
| rn_nat_neut G a m M : read_ne G m M -> read_nf G (d_dom d_nat (d_neut a m)) (nf_neut M)
| rn_fn G a r x B m A v b M :
    read_typ G a A -> eval_app m (reflect_at a G) v ->
    eval_exp B ((x,reflect_at a G)::r) b -> read_nf (under G) (d_dom b v) M ->
    read_nf G (d_dom (d_pi a r x B) m) (nf_fn A (fresh G) M)
| rn_sigma G a r x B m A b B' u v c M N :
    read_typ G a A -> eval_exp B ((x,reflect_at a G)::r) b -> read_typ (under G) b B' ->
    eval_fst m u -> eval_snd m v -> eval_exp B ((x,u)::r) c ->
    read_nf G (d_dom a u) M -> read_nf G (d_dom c v) N ->
    read_nf G (d_dom (d_sigma a r x B) m) (nf_pair M A N (fresh G) B')
| rn_refl G a u v m A M : read_typ G a A -> read_nf G (d_dom a m) M ->
    read_nf G (d_dom (d_eq a u v) (d_refl m)) (nf_refl A M)
| rn_eq_neut G a u v b n N : read_ne G n N ->
    read_nf G (d_dom (d_eq a u v) (d_neut b n)) (nf_neut N)
| rn_neut G a b c m M : read_ne G m M ->
    read_nf G (d_dom (d_neut a b) (d_neut c m)) (nf_neut M)
with read_ne : scope -> domain_ne -> ne -> Prop :=
| re_var G level :
    read_ne G (d_var level) (ne_var (nth (length G - level - 1) G (fresh G)))
| re_natrec G r x B mz p h MS n b B' bz MZ bs ms MS' N :
    eval_exp B ((x,reflect_at d_nat G)::r) b -> read_typ (under G) b B' ->
    eval_exp B ((x,d_zero)::r) bz -> read_nf G (d_dom bz mz) MZ ->
    eval_exp B ((x,d_succ (reflect_at d_nat G))::r) bs ->
    eval_exp MS ((h,reflect_at b (under G))::(p,reflect_at d_nat G)::r) ms ->
    read_nf (under (under G)) (d_dom bs ms) MS' -> read_ne G n N ->
    read_ne G (d_natrec r x B mz p h MS n)
      (ne_natrec (fresh G) B' MZ (fresh G) (fresh (under G)) MS' N)
| re_app G f a F A : read_ne G f F -> read_nf G a A -> read_ne G (d_app f a) (ne_app F A)
| re_fst G m M : read_ne G m M -> read_ne G (d_fst m) (ne_fst M)
| re_snd G m M : read_ne G m M -> read_ne G (d_snd m) (ne_snd M)
| re_eqrec G r a x y q B b BR u v n A U V c C cb br BR' N :
    read_typ G a A -> read_nf G (d_dom a u) U -> read_nf G (d_dom a v) V ->
    eval_exp B ((q,reflect_at (d_eq a (reflect_at a G) (reflect_at a (under G))) (under (under G)))::
                (y,reflect_at a (under G))::(x,reflect_at a G)::r) c ->
    read_typ (under (under (under G))) c C ->
    eval_exp B ((q,d_refl (reflect_at a G))::(y,reflect_at a G)::(x,reflect_at a G)::r) cb ->
    eval_exp BR ((b,reflect_at a G)::r) br -> read_nf (under G) (d_dom cb br) BR' ->
    read_ne G n N -> read_ne G (d_eqrec r a x y q B b BR u v n)
      (ne_eqrec A (fresh G) (fresh (under G)) (fresh (under (under G))) C (fresh G) BR' U V N)
with read_typ : scope -> domain -> nf -> Prop :=
| rt_univ G i : read_typ G (d_univ i) (nf_typ i)
| rt_nat G : read_typ G d_nat nf_nat
| rt_pi G a r x B b A W : read_typ G a A -> eval_exp B ((x,reflect_at a G)::r) b ->
    read_typ (under G) b W -> read_typ G (d_pi a r x B) (nf_pi A (fresh G) W)
| rt_sigma G a r x B b A W : read_typ G a A -> eval_exp B ((x,reflect_at a G)::r) b ->
    read_typ (under G) b W -> read_typ G (d_sigma a r x B) (nf_sigma A (fresh G) W)
| rt_eq G a u v A U V : read_typ G a A -> read_nf G (d_dom a u) U -> read_nf G (d_dom a v) V ->
    read_typ G (d_eq a u v) (nf_eq A U V)
| rt_neut G a n N : read_ne G n N -> read_typ G (d_neut a n) (nf_neut N).

Definition ctx := list (name * exp).
Definition root_scope (G : ctx) := map (@fst name exp) G.
Inductive initial_env : ctx -> env -> Prop :=
| ie_nil : initial_env [] []
| ie_cons G r x A a : ~ In x (root_scope G) -> initial_env G r -> eval_exp A r a ->
    initial_env ((x,A)::G) ((x,reflect_at a (root_scope G))::r).
Inductive nbe : ctx -> exp -> exp -> nf -> Prop :=
| nbe_run G r A a M m W : initial_env G r -> eval_exp A r a -> eval_exp M r m ->
    read_nf (root_scope G) (d_dom a m) W -> nbe G M A W.
