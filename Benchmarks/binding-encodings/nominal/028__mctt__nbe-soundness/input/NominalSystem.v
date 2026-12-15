Require Export NominalAlpha.
From Stdlib Require Import List.
Import ListNotations.

Definition context := list (name * exp).
Definition names (G : context) := map (@fst name exp) G.
Definition new (G : context) x := ~ In x (names G).
Definition inst B x N := explicit B (extend identity x N).
Definition lift_sub f x := extend (compose f weaken) x (var x).
Definition nat_step_type A x := explicit A (extend (compose weaken weaken) x (succ (var x))).
Definition eq_ctx (G:context) A x y q :=
  (q,eq_ty (explicit A (compose weaken weaken)) (var x) (var y))::
  (y,explicit A weaken)::(x,A)::G.
Definition eq_branch_type A B x y q := explicit B
  (extend (extend identity y (var x)) q (refl_tm (explicit A weaken) (var x))).
Definition eq_result B f x y q U V N := explicit B (extend (extend (extend f x U) y V) q N).
Definition new_triple G A x y q := new G x /\ new ((x,A)::G) y /\
    new ((y,explicit A weaken)::(x,A)::G) q.

Inductive wf_ctx : context -> Prop :=
| wc_nil : wf_ctx []
| wc_cons G x A i : new G x -> wf_ctx G -> wf_exp G (typ i) A -> wf_ctx ((x,A)::G)
with wf_ctx_sub : context -> context -> Prop :=
| wcs_nil : wf_ctx_sub [] []
| wcs_cons G D x A B i : new G x -> new D x -> wf_ctx_sub G D ->
    wf_exp G (typ i) A -> wf_exp D (typ i) B -> wf_subtyp G A B ->
    wf_ctx_sub ((x,A)::G) ((x,B)::D)
with wf_exp : context -> exp -> exp -> Prop :=
| wt_univ G i : wf_ctx G -> wf_exp G (typ (S i)) (typ i)
| wt_nat G : wf_ctx G -> wf_exp G (typ 0) nat_type
| wt_zero G : wf_ctx G -> wf_exp G nat_type zero
| wt_succ G M : wf_exp G nat_type M -> wf_exp G nat_type (succ M)
| wt_natrec G x h A i Z MS M : new G x -> new ((x,nat_type)::G) h ->
    wf_exp ((x,nat_type)::G) (typ i) A -> wf_exp G (inst A x zero) Z ->
    wf_exp ((h,A)::(x,nat_type)::G) (explicit A (extend (compose weaken weaken) x (succ (var x)))) MS ->
    wf_exp G nat_type M -> wf_exp G (inst A x M) (natrec x A Z x h MS M)
| wt_pi G A x B i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G (typ i) (pi A x B)
| wt_fn G A x B M i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) B M ->
    wf_exp G (pi A x B) (fn A x M)
| wt_app G A x B M N i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G (pi A x B) M -> wf_exp G A N -> wf_exp G (inst B x N) (NominalSurface.app M N)
| wt_sigma G A x B i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G (typ i) (sigma A x B)
| wt_pair G A x B M N i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G A M -> wf_exp G (inst B x M) N -> wf_exp G (sigma A x B) (pair M A N x B)
| wt_fst G A x B M i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G (sigma A x B) M -> wf_exp G A (fst_tm M)
| wt_snd G A x B M i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G (sigma A x B) M -> wf_exp G (inst B x (fst_tm M)) (snd_tm M)
| wt_var G x A : wf_ctx G -> ctx_lookup x A G -> wf_exp G A (var x)
| wt_eq G A M N i : wf_exp G (typ i) A -> wf_exp G A M -> wf_exp G A N ->
    wf_exp G (typ i) (eq_ty A M N)
| wt_refl G A M i : wf_exp G (typ i) A -> wf_exp G A M ->
    wf_exp G (eq_ty A M M) (refl_tm A M)
| wt_eqrec G A x y q B BR U V P i j :
    new G x -> new ((x,A)::G) y -> new ((y,explicit A weaken)::(x,A)::G) q ->
    wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
    wf_exp ((q,eq_ty (explicit A (compose weaken weaken)) (var x) (var y))::
            (y,explicit A weaken)::(x,A)::G) (typ j) B ->
    wf_exp ((x,A)::G) (explicit B (extend (extend identity y (var x)) q
      (refl_tm (explicit A weaken) (var x)))) BR ->
    wf_exp G (eq_ty A U V) P ->
    wf_exp G (explicit B (extend (extend (extend identity x U) y V) q P))
       (eqrec A x y q B x BR U V P)
| wt_sub G D f A M : wf_sub G D f -> wf_exp D A M -> wf_exp G (explicit A f) (explicit M f)
| wt_subtyp G A B M i : wf_exp G A M -> wf_exp G (typ i) B -> wf_subtyp G A B -> wf_exp G B M
| wt_alpha G A B M N : wf_exp G A M -> nominal_alpha A B -> nominal_alpha M N -> wf_exp G B N
with wf_sub : context -> context -> sub -> Prop :=
| ws_id G : wf_ctx G -> wf_sub G G identity
| ws_weaken G x A : wf_ctx ((x,A)::G) -> wf_sub ((x,A)::G) G weaken
| ws_comp G D E f g : wf_sub G D g -> wf_sub D E f -> wf_sub G E (compose f g)
| ws_ext G D x f A M i : new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
    wf_exp G (explicit A f) M -> wf_sub G ((x,A)::D) (extend f x M)
| ws_subtyp G D D' f : wf_sub G D f -> wf_ctx D' -> wf_ctx_sub D D' -> wf_sub G D' f
with wf_exp_eq : context -> exp -> exp -> exp -> Prop :=
| we_natrec G x h A A' Z Z' K K' M M' i : new G x -> new ((x,nat_type)::G) h ->
    wf_exp ((x,nat_type)::G) (typ i) A -> wf_exp_eq ((x,nat_type)::G) (typ i) A A' ->
    wf_exp_eq G (inst A x zero) Z Z' -> wf_exp_eq ((h,A)::(x,nat_type)::G) (nat_step_type A x) K K' ->
    wf_exp_eq G nat_type M M' -> wf_exp_eq G (inst A x M)
      (natrec x A Z x h K M) (natrec x A' Z' x h K' M')
| we_natrec_sub G D f x h A Z K M i : new G x -> new ((x,nat_type)::G) h ->
    new D x -> new ((x,nat_type)::D) h -> wf_sub G D f -> wf_exp ((x,nat_type)::D) (typ i) A ->
    wf_exp D (inst A x zero) Z -> wf_exp ((h,A)::(x,nat_type)::D) (nat_step_type A x) K ->
    wf_exp D nat_type M -> wf_exp_eq G (explicit A (extend f x (explicit M f)))
      (explicit (natrec x A Z x h K M) f)
      (natrec x (explicit A (lift_sub f x)) (explicit Z f) x h
        (explicit K (lift_sub (lift_sub f x) h)) (explicit M f))
| we_nat_beta_zero G x h A Z K i : new G x -> new ((x,nat_type)::G) h ->
    wf_exp ((x,nat_type)::G) (typ i) A -> wf_exp G (inst A x zero) Z ->
    wf_exp ((h,A)::(x,nat_type)::G) (nat_step_type A x) K ->
    wf_exp_eq G (inst A x zero) (natrec x A Z x h K zero) Z
| we_nat_beta_succ G x h A Z K M i : new G x -> new ((x,nat_type)::G) h ->
    wf_exp ((x,nat_type)::G) (typ i) A -> wf_exp G (inst A x zero) Z ->
    wf_exp ((h,A)::(x,nat_type)::G) (nat_step_type A x) K -> wf_exp G nat_type M ->
    wf_exp_eq G (inst A x (succ M)) (natrec x A Z x h K (succ M))
      (explicit K (extend (extend identity x M) h (natrec x A Z x h K M)))
| we_eq_sub G D f A U V i : wf_sub G D f -> wf_exp D (typ i) A -> wf_exp D A U -> wf_exp D A V ->
    wf_exp_eq G (typ i) (explicit (eq_ty A U V) f) (eq_ty (explicit A f) (explicit U f) (explicit V f))
| we_refl_sub G D f A U i : wf_sub G D f -> wf_exp D (typ i) A -> wf_exp D A U ->
    wf_exp_eq G (explicit (eq_ty A U U) f) (explicit (refl_tm A U) f) (refl_tm (explicit A f) (explicit U f))
| we_eq G A A' U U' V V' i : wf_exp_eq G (typ i) A A' -> wf_exp_eq G A U U' -> wf_exp_eq G A V V' ->
    wf_exp_eq G (typ i) (eq_ty A U V) (eq_ty A' U' V')
| we_refl G A A' U U' i : wf_exp_eq G (typ i) A A' -> wf_exp_eq G A U U' ->
    wf_exp_eq G (eq_ty A U U) (refl_tm A U) (refl_tm A' U')
| we_eqrec_sub G D f A x y q B BR U V N i j : new_triple D A x y q -> new_triple G (explicit A f) x y q ->
    wf_sub G D f -> wf_exp D (typ i) A -> wf_exp D A U -> wf_exp D A V ->
    wf_exp (eq_ctx D A x y q) (typ j) B -> wf_exp ((x,A)::D) (eq_branch_type A B x y q) BR ->
    wf_exp D (eq_ty A U V) N ->
    wf_exp_eq G (eq_result B f x y q (explicit U f) (explicit V f) (explicit N f))
      (explicit (eqrec A x y q B x BR U V N) f)
      (eqrec (explicit A f) x y q (explicit B (lift_sub (lift_sub (lift_sub f x) y) q)) x
        (explicit BR (lift_sub f x)) (explicit U f) (explicit V f) (explicit N f))
| we_eqrec G A A' x y q B B' BR BR' U U' V V' N N' i j : new_triple G A x y q ->
    wf_exp G (typ i) A -> wf_exp G A U -> wf_exp G A V ->
    wf_exp_eq G (typ i) A A' -> wf_exp_eq G A U U' -> wf_exp_eq G A V V' ->
    wf_exp_eq (eq_ctx G A x y q) (typ j) B B' ->
    wf_exp_eq ((x,A)::G) (eq_branch_type A B x y q) BR BR' ->
    wf_exp_eq G (eq_ty A U V) N N' -> wf_exp_eq G (eq_result B identity x y q U V N)
      (eqrec A x y q B x BR U V N) (eqrec A' x y q B' x BR' U' V' N')
| we_eqrec_beta G A x y q B BR U i j : new_triple G A x y q ->
    wf_exp G (typ i) A -> wf_exp G A U -> wf_exp (eq_ctx G A x y q) (typ j) B ->
    wf_exp ((x,A)::G) (eq_branch_type A B x y q) BR ->
    wf_exp_eq G (eq_result B identity x y q U U (refl_tm A U))
      (eqrec A x y q B x BR U U (refl_tm A U)) (inst BR x U)
| we_sigma_sub G D f A x B i : new G x -> new D x -> wf_sub G D f ->
    wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
    wf_exp_eq G (typ i) (explicit (sigma A x B) f) (sigma (explicit A f) x (explicit B (lift_sub f x)))
| we_sigma G A A' x B B' i : new G x -> wf_exp G (typ i) A -> wf_exp_eq G (typ i) A A' ->
    wf_exp_eq ((x,A)::G) (typ i) B B' -> wf_exp_eq G (typ i) (sigma A x B) (sigma A' x B')
| we_pair G A A' x B B' M M' N N' i : new G x -> wf_exp G (typ i) A ->
    wf_exp_eq G (typ i) A A' -> wf_exp_eq ((x,A)::G) (typ i) B B' ->
    wf_exp_eq G A M M' -> wf_exp_eq G (inst B x M) N N' ->
    wf_exp_eq G (sigma A x B) (pair M A N x B) (pair M' A' N' x B')
| we_pair_sub G D f A x B M N i : new G x -> new D x -> wf_sub G D f ->
    wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B -> wf_exp D A M -> wf_exp D (inst B x M) N ->
    wf_exp_eq G (explicit (sigma A x B) f) (explicit (pair M A N x B) f)
      (pair (explicit M f) (explicit A f) (explicit N f) x (explicit B (lift_sub f x)))
| we_sigma_eta G A x B M i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G (sigma A x B) M -> wf_exp_eq G (sigma A x B) M (pair (fst_tm M) A (snd_tm M) x B)
| we_fst G A x B M M' i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp_eq G (sigma A x B) M M' -> wf_exp_eq G A (fst_tm M) (fst_tm M')
| we_fst_sub G D f A x B M i : new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
    wf_exp ((x,A)::D) (typ i) B -> wf_exp D (sigma A x B) M ->
    wf_exp_eq G (explicit A f) (explicit (fst_tm M) f) (fst_tm (explicit M f))
| we_fst_beta G A x B M N i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G A M -> wf_exp G (inst B x M) N ->
    wf_exp_eq G A (fst_tm (pair M A N x B)) M
| we_snd G A x B M M' i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp_eq G (sigma A x B) M M' -> wf_exp_eq G (inst B x (fst_tm M)) (snd_tm M) (snd_tm M')
| we_snd_sub G D f A x B M i : new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
    wf_exp ((x,A)::D) (typ i) B -> wf_exp D (sigma A x B) M ->
    wf_exp_eq G (explicit B (extend f x (fst_tm (explicit M f)))) (explicit (snd_tm M) f) (snd_tm (explicit M f))
| we_snd_beta G A x B M N i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G A M -> wf_exp G (inst B x M) N ->
    wf_exp_eq G (inst B x M) (snd_tm (pair M A N x B)) N
| we_typ_sub G D f i : wf_sub G D f ->
    wf_exp_eq G (typ (S i)) (explicit (typ i) f) (typ i)
| we_nat_sub G D f : wf_sub G D f -> wf_exp_eq G (typ 0) (explicit nat_type f) nat_type
| we_zero_sub G D f : wf_sub G D f -> wf_exp_eq G nat_type (explicit zero f) zero
| we_succ_sub G D f M : wf_sub G D f -> wf_exp D nat_type M ->
    wf_exp_eq G nat_type (explicit (succ M) f) (succ (explicit M f))
| we_succ G M N : wf_exp_eq G nat_type M N -> wf_exp_eq G nat_type (succ M) (succ N)
| we_pi_sub G D f A x B i : new G x -> new D x -> wf_sub G D f ->
    wf_exp D (typ i) A -> wf_exp ((x,A)::D) (typ i) B ->
    wf_exp_eq G (typ i) (explicit (pi A x B) f) (pi (explicit A f) x (explicit B (lift_sub f x)))
| we_pi G A A' x B B' i : new G x -> wf_exp G (typ i) A -> wf_exp_eq G (typ i) A A' ->
    wf_exp_eq ((x,A)::G) (typ i) B B' -> wf_exp_eq G (typ i) (pi A x B) (pi A' x B')
| we_fn G A A' x B M M' i : new G x -> wf_exp G (typ i) A -> wf_exp_eq G (typ i) A A' ->
    wf_exp_eq ((x,A)::G) B M M' -> wf_exp_eq G (pi A x B) (fn A x M) (fn A' x M')
| we_fn_sub G D f A x B M i : new G x -> new D x -> wf_sub G D f ->
    wf_exp D (typ i) A -> wf_exp ((x,A)::D) B M ->
    wf_exp_eq G (explicit (pi A x B) f) (explicit (fn A x M) f)
      (fn (explicit A f) x (explicit M (lift_sub f x)))
| we_app G A x B M M' N N' i : new G x -> wf_exp G (typ i) A ->
    wf_exp ((x,A)::G) (typ i) B -> wf_exp_eq G (pi A x B) M M' -> wf_exp_eq G A N N' ->
    wf_exp_eq G (inst B x N) (NominalSurface.app M N) (NominalSurface.app M' N')
| we_app_sub G D f A x B M N i : new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
    wf_exp ((x,A)::D) (typ i) B -> wf_exp D (pi A x B) M -> wf_exp D A N ->
    wf_exp_eq G (explicit B (extend f x (explicit N f))) (explicit (NominalSurface.app M N) f)
      (NominalSurface.app (explicit M f) (explicit N f))
| we_beta G A x B M N i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp ((x,A)::G) B M -> wf_exp G A N ->
    wf_exp_eq G (inst B x N) (NominalSurface.app (fn A x M) N) (inst M x N)
| we_eta G A x B M i : new G x -> wf_exp G (typ i) A -> wf_exp ((x,A)::G) (typ i) B ->
    wf_exp G (pi A x B) M -> wf_exp_eq G (pi A x B) M
      (fn A x (NominalSurface.app (explicit M weaken) (var x)))
| we_var G x A : wf_ctx G -> ctx_lookup x A G -> wf_exp_eq G A (var x) (var x)
| we_here G D x A M f i : new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
    wf_exp G (explicit A f) M -> wf_exp_eq G (explicit A f) (explicit (var x) (extend f x M)) M
| we_there G D x y A B M f i : new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
    wf_exp G (explicit A f) M -> ctx_lookup y B D ->
    wf_exp_eq G (explicit B f) (explicit (var y) (extend f x M)) (explicit (var y) f)
| we_wk G x y A B : new G x -> wf_ctx ((x,B)::G) -> ctx_lookup y A G ->
    wf_exp_eq ((x,B)::G) (explicit A weaken) (explicit (var y) weaken) (var y)
| we_sub G D f g A M N : wf_exp_eq D A M N -> wf_sub_eq G D f g ->
    wf_exp_eq G (explicit A f) (explicit M f) (explicit N g)
| we_id G A M : wf_exp G A M -> wf_exp_eq G A (explicit M identity) M
| we_comp G D E f g A M : wf_sub G D g -> wf_sub D E f -> wf_exp E A M ->
    wf_exp_eq G (explicit A (compose f g)) (explicit M (compose f g)) (explicit (explicit M f) g)
| we_subtyp G A B M N i : wf_exp_eq G A M N -> wf_exp G (typ i) B -> wf_subtyp G A B ->
    wf_exp_eq G B M N
| we_alpha G A B M M' N N' : wf_exp_eq G A M N -> nominal_alpha A B -> nominal_alpha M M' ->
    nominal_alpha N N' -> wf_exp_eq G B M' N'
| we_sym G A M N : wf_exp_eq G A M N -> wf_exp_eq G A N M
| we_trans G A M N O : wf_exp_eq G A M N -> wf_exp_eq G A N O -> wf_exp_eq G A M O
with wf_sub_eq : context -> context -> sub -> sub -> Prop :=
| wse_id G : wf_ctx G -> wf_sub_eq G G identity identity
| wse_wk G x A : wf_ctx ((x,A)::G) -> wf_sub_eq ((x,A)::G) G weaken weaken
| wse_comp G D E f f' g g' : wf_sub_eq G D g g' -> wf_sub_eq D E f f' ->
    wf_sub_eq G E (compose f g) (compose f' g')
| wse_ext G D x A f f' M M' i : new D x -> wf_sub_eq G D f f' -> wf_exp D (typ i) A ->
    wf_exp_eq G (explicit A f) M M' -> wf_sub_eq G ((x,A)::D) (extend f x M) (extend f' x M')
| wse_id_r G D f : wf_sub G D f -> wf_sub_eq G D (compose identity f) f
| wse_id_l G D f : wf_sub G D f -> wf_sub_eq G D (compose f identity) f
| wse_assoc G D E F f g h : wf_sub E F f -> wf_sub D E g -> wf_sub G D h ->
    wf_sub_eq G F (compose (compose f g) h) (compose f (compose g h))
| wse_ext_comp G D E x A f M g i : new E x -> wf_sub D E f -> wf_exp E (typ i) A ->
    wf_exp D (explicit A f) M -> wf_sub G D g ->
    wf_sub_eq G ((x,A)::E) (compose (extend f x M) g) (extend (compose f g) x (explicit M g))
| wse_drop G D x A f M i : new D x -> wf_sub G D f -> wf_exp D (typ i) A ->
    wf_exp G (explicit A f) M -> wf_sub_eq G D (compose weaken (extend f x M)) f
| wse_eta G D x A f : wf_sub G ((x,A)::D) f ->
    wf_sub_eq G ((x,A)::D) f (extend (compose weaken f) x (explicit (var x) f))
| wse_trans G D f g h : wf_sub_eq G D f g -> wf_sub_eq G D g h -> wf_sub_eq G D f h
| wse_subtyp G D D' f g : wf_sub_eq G D f g -> wf_ctx D' -> wf_ctx_sub D D' -> wf_sub_eq G D' f g
| wse_sym G D f g : wf_sub_eq G D f g -> wf_sub_eq G D g f
with wf_subtyp : context -> exp -> exp -> Prop :=
| wst_pi G A A' x B B' i : new G x -> wf_exp G (typ i) A -> wf_exp G (typ i) A' ->
    wf_exp_eq G (typ i) A A' -> wf_exp ((x,A)::G) (typ i) B -> wf_exp ((x,A')::G) (typ i) B' ->
    wf_subtyp ((x,A')::G) B B' -> wf_subtyp G (pi A x B) (pi A' x B')
| wst_sigma G A A' x B B' i : new G x -> wf_exp G (typ i) A -> wf_exp G (typ i) A' ->
    wf_exp_eq G (typ i) A A' -> wf_exp ((x,A)::G) (typ i) B -> wf_exp ((x,A')::G) (typ i) B' ->
    wf_subtyp ((x,A')::G) B B' -> wf_subtyp G (sigma A x B) (sigma A' x B')
| wst_eq G A B i : wf_exp G (typ i) B -> wf_exp_eq G (typ i) A B -> wf_subtyp G A B
| wst_trans G A B C : wf_subtyp G A B -> wf_subtyp G B C -> wf_subtyp G A C
| wst_univ G i j : wf_ctx G -> i < j -> wf_subtyp G (typ i) (typ j).
