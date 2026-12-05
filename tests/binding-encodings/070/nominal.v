From oadt Require Import lang_oadt.BindingComparison.
From oadt Require Import lang_oadt.base lang_oadt.semantics.
From Stdlib Require Import Strings.String.
Open Scope string_scope.
From oadt Require Import lang_oadt.typing.

Example typed_identity Σ :
  typing Σ ∅ (EAbs "x" false EUnitT (EFVar "x")) false
    (EPi "result" false EUnitT EUnitT).
Proof.
  apply TAbs with (L := ∅) (κ := KAny).
  - intros z _. change (typing Σ (<[z := (false,EUnitT)]> ∅) (EFVar z) false EUnitT).
    eapply TFVar; [rewrite lookup_insert; case_decide; congruence | apply KUnit].
  - apply KUnit.
Qed.

Example public_right : forall Σ,
  nsteps (step Σ) 1 (ECase "a" "b" false (EInj false false EUnitT (ELit true))
      EUnitV (EFVar "b")) (ELit true).
Proof.
  intro. econstructor; [apply (SCase _ "a" "b" false); constructor | constructor].
Qed.

Example secret_right : forall Σ,
  nsteps (step Σ) 1
    (ECase "a" "b" true (EBoxedInj false (ESum true EUnitT (EBool true)) (EBoxedLit true))
       (EFVar "a") (EFVar "b"))
    (EIte true (EBoxedLit false) EUnitV (EBoxedLit true)).
Proof.
  intro. econstructor.
  - apply (SOCase _ "a" "b" false EUnitT (EBool true) (EBoxedLit true)
             (EFVar "a") (EFVar "b") EUnitV (EBoxedLit false)); constructor.
  - constructor.
Qed.

Example equivalent_binders :
  alpha (EAbs "x" false EUnitT (EFVar "x")) (EAbs "y" false EUnitT (EFVar "y")).
Proof. reflexivity. Qed.

Example boxed_injection_hides_tag_and_payload :
  indistinguishable (EBoxedInj true EUnitT EUnitV)
    (EBoxedInj false EUnitT (EBoxedLit true)).
Proof. reflexivity. Qed.

Example boxed_injection_does_not_hide_type :
  ~ indistinguishable (EBoxedInj true EUnitT EUnitV)
    (EBoxedInj false (EBool true) (EBoxedLit true)).
Proof. discriminate. Qed.
Example not_equal_to_free :
  ~ alpha (EAbs "x" false EUnitT (EFVar "x")) (EAbs "y" false EUnitT (EFVar "x")).
Proof. discriminate. Qed.
Example secret_is_not_alpha :
  indistinguishable (EBoxedLit true) (EBoxedLit false) /\ ~ alpha (EBoxedLit true) (EBoxedLit false).
Proof. split; [reflexivity | discriminate]. Qed.
Example public_observable : ~ indistinguishable (ELit true) (ELit false).
Proof. discriminate. Qed.

Example capture : subst "x" (EFVar "y")
    (EAbs "y" false EUnitT (EPair (EFVar "x") (EFVar "y"))) =
  EAbs "aa" false EUnitT (EPair (EFVar "y") (EFVar "aa")).
Proof. reflexivity. Qed.

Example branches_bind_separately : subst "x" (ELit true)
    (ECase "x" "y" false (EGVar "x") (EFVar "x") (EFVar "x")) =
  ECase "aa" "aa" false (EGVar "x") (EFVar "aa") (ELit true).
Proof. reflexivity. Qed.

Example dependent_domain_outside_binder :
  subst "x" EUnitT (EPi "x" false (EFVar "x") (EFVar "x")) =
  EPi "aa" false EUnitT (EFVar "aa").
Proof. reflexivity. Qed.

(* Substituting for an absent name must not turn a bound occurrence into
   the substituted value, even if the name was the old freshness seed. *)
Example absent_subject_stays_absent :
  subst "a" (ELit true) (ELet "" (EBoxedLit false) (EFVar "")) =
  ELet "aa" (EBoxedLit false) (EFVar "aa").
Proof. reflexivity. Qed.
Print Assumptions absent_subject_stays_absent.
