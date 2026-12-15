Require Export NominalSurface.
From Stdlib Require Import List.
Import ListNotations.

Inductive domain : Set :=
| d_univ : nat -> domain | d_nat | d_zero | d_succ : domain -> domain
| d_pi : domain -> list (name * domain) -> name -> exp -> domain
| d_fn : list (name * domain) -> name -> exp -> domain
| d_sigma : domain -> list (name * domain) -> name -> exp -> domain
| d_pair : domain -> domain -> domain
| d_eq : domain -> domain -> domain -> domain | d_refl : domain -> domain
| d_neut : domain -> domain_ne -> domain
with domain_ne : Set :=
| d_var : nat -> domain_ne
| d_app : domain_ne -> domain_nf -> domain_ne
| d_fst : domain_ne -> domain_ne | d_snd : domain_ne -> domain_ne
| d_natrec : list (name * domain) -> name -> exp -> domain -> name -> name -> exp -> domain_ne -> domain_ne
| d_eqrec : list (name * domain) -> domain -> name -> name -> name -> exp -> name -> exp ->
            domain -> domain -> domain_ne -> domain_ne
with domain_nf : Set := d_dom : domain -> domain -> domain_nf.
Definition env := list (name * domain).

Inductive eval_fst : domain -> domain -> Prop :=
| ef_pair a b : eval_fst (d_pair a b) a
| ef_neut a r x B m : eval_fst (d_neut (d_sigma a r x B) m) (d_neut a (d_fst m)).

Inductive eval_exp : exp -> env -> domain -> Prop :=
| ee_typ i r : eval_exp (typ i) r (d_univ i)
| ee_var x r m : lookup_name x r = Some m -> eval_exp (var x) r m
| ee_nat r : eval_exp nat_type r d_nat
| ee_zero r : eval_exp zero r d_zero
| ee_succ e r m : eval_exp e r m -> eval_exp (succ e) r (d_succ m)
| ee_natrec x A Z p h S N r n v : eval_exp N r n -> eval_natrec x A Z p h S n r v ->
    eval_exp (natrec x A Z p h S N) r v
| ee_pi A x B r a : eval_exp A r a -> eval_exp (pi A x B) r (d_pi a r x B)
| ee_fn A x M r : eval_exp (fn A x M) r (d_fn r x M)
| ee_app M N r m n v : eval_exp M r m -> eval_exp N r n -> eval_app m n v ->
    eval_exp (NominalSurface.app M N) r v
| ee_sigma A x B r a : eval_exp A r a -> eval_exp (sigma A x B) r (d_sigma a r x B)
| ee_pair M A N x B r m n : eval_exp M r m -> eval_exp N r n ->
    eval_exp (pair M A N x B) r (d_pair m n)
| ee_fst e r m v : eval_exp e r m -> eval_fst m v -> eval_exp (fst_tm e) r v
| ee_snd e r m v : eval_exp e r m -> eval_snd m v -> eval_exp (snd_tm e) r v
| ee_eq A M N r a m n : eval_exp A r a -> eval_exp M r m -> eval_exp N r n ->
    eval_exp (eq_ty A M N) r (d_eq a m n)
| ee_refl A M r m : eval_exp M r m -> eval_exp (refl_tm A M) r (d_refl m)
| ee_eqrec A x y q B b BR M N P r a m n p v : eval_exp A r a -> eval_exp M r m ->
    eval_exp N r n -> eval_exp P r p -> eval_eqrec a x y q B b BR m n p r v ->
    eval_exp (eqrec A x y q B b BR M N P) r v
| ee_sub M s r r' v : eval_sub s r r' -> eval_exp M r' v -> eval_exp (explicit M s) r v
with eval_natrec : name -> exp -> exp -> name -> name -> exp -> domain -> env -> domain -> Prop :=
| en_zero x A Z p h S r z : eval_exp Z r z -> eval_natrec x A Z p h S d_zero r z
| en_succ x A Z p h S r n ih v : eval_natrec x A Z p h S n r ih ->
    eval_exp S ((h,ih)::(p,n)::r) v -> eval_natrec x A Z p h S (d_succ n) r v
| en_neut x A Z p h S r b m z a : eval_exp Z r z -> eval_exp A ((x,d_neut b m)::r) a ->
    eval_natrec x A Z p h S (d_neut b m) r (d_neut a (d_natrec r x A z p h S m))
with eval_app : domain -> domain -> domain -> Prop :=
| ea_fn r x M n m : eval_exp M ((x,n)::r) m -> eval_app (d_fn r x M) n m
| ea_neut a r x B m n b : eval_exp B ((x,n)::r) b ->
    eval_app (d_neut (d_pi a r x B) m) n (d_neut b (d_app m (d_dom a n)))
with eval_snd : domain -> domain -> Prop :=
| es_pair a b : eval_snd (d_pair a b) b
| es_neut a r x B m b : eval_exp B ((x,d_neut a (d_fst m))::r) b ->
    eval_snd (d_neut (d_sigma a r x B) m) (d_neut b (d_snd m))
with eval_eqrec : domain -> name -> name -> name -> exp -> name -> exp ->
                  domain -> domain -> domain -> env -> domain -> Prop :=
| eqr_refl a x y q B b BR m n v r out : eval_exp BR ((b,v)::r) out ->
    eval_eqrec a x y q B b BR m n (d_refl v) r out
| eqr_neut a x y q B b BR m n c k r out : eval_exp B ((q,d_neut c k)::(y,n)::(x,m)::r) out ->
    eval_eqrec a x y q B b BR m n (d_neut c k) r (d_neut out (d_eqrec r a x y q B b BR m n k))
with eval_sub : sub -> env -> env -> Prop :=
| es_id r : eval_sub identity r r
| es_wk r : eval_sub weaken r (tl r)
| es_ext f x M r r' m : eval_sub f r r' -> eval_exp M r m ->
    eval_sub (extend f x M) r ((x,m)::r')
| es_comp f g r rg rf : eval_sub g r rg -> eval_sub f rg rf -> eval_sub (compose f g) r rf.
