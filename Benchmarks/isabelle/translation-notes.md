# Comparing Isabelle/HOL and Rocq tasks

The [review records](../../results/isabelle-reviews/README.md) describe earlier
versions. The [constructive requirements](constructive-targets.md) specify the
ten tasks with code generation checks.

## Decidability and proof difficulty

- **032.** The second goal is the disjunction `algo_sub G A B \/ ~ algo_sub G A B`.
  In HOL it follows directly from excluded middle and the statement alone requires
  no executable decision procedure. The first goal, equivalence of two subtyping
  judgments, still needs a separate proof. Both statements follow the source.
- **085.** Rocq asks for a propositional proof that a worklist can or cannot reduce
  and forbids adding excluded middle. HOL includes excluded middle, so the same
  statement can be proved without analyzing the worklist or constructing a decision
  algorithm. The statement is unchanged. Report this case separately when comparing
  proof difficulty.

The task cards for 032 and 085 require justification from the corresponding
rules. Direct application of excluded middle alone fails that requirement.

## Executable witnesses

- **010.** A named Boolean function takes two types and an environment. Its
  result must agree pointwise with sub and the function must pass code generation.
- **031.** Two executable functions return an output environment and an inferred
  type respectively. Each None result must exclude all witnesses.
- **034.** Soundness and completeness remain separate goals. Two further goals
  require decision procedures relative to rule enumeration, premise enumeration
  and intersect. Termination and correctness apply to inputs satisfying the
  original interface. Fuel can express recursion that relies on well-foundedness.
- **089.** The type checker is an editable named function. Some T requires a
  typing derivation at T in the empty environment. None excludes every type.
  The task generates and compiles SML code for this function.
- **004.** Submit an instance mapping that passes code generation and prove that
  the source instance holds exactly when the mapped instance holds. The original
  Rocq statement has no separate computability predicate. Code generation in HOL
  checks the effective mapping required by the reduction.
- **014, 049.** The same requirement applies to reductions from SSTS01 to CD_INH
  and from LU2SemiU to SysF_TYP respectively.
- **005, 077.** Case 005 requires derivation conversions in both directions.
  Case 077 requires a derivation after cut, a proof of validity and the original
  strict weight bound. Code generation covers only the conversion functions.
  Typing, logical specifications and correctness proofs need not be executable.

## Variables, scopes and carriers

- **002, 003.** Both retain de Bruijn indices. HOL uses natural numbers and
  scope predicates for the restrictions expressed by `fin n` and dependent types
  in Rocq. The typing premises in 003 express evidence carried by source records.
  The source goal neither compares nor computes with that evidence.
- **066.** Rocq indexes syntax by scope and kind. HOL retains de Bruijn indices
  and checks scope and kind explicitly. The goal starts in an empty context.
  Rules construct term variable contexts by successive extensions, so lists
  suffice. No auxiliary theorems about these checks were added.
- **080, 081, 082, 089.** The locally nameless representation uses indices for
  bound variables and natural-number atoms for free names. The source requires
  freshness of built-in signature names. HOL fixes distinct atoms for them,
  preserving the signature contents and binding depths.
- **064, 065.** A variable retains its binding level and the input at that level.
  Sets indexed by interface or method represent interface parameters and method
  inputs. Methods may have different arities. In 065 the type-space carrier is
  a subset of an arbitrary HOL type with no finiteness or countability assumption.
- **064.** Solvers choose the positive witness carrier in a type slot. The positive
  branch supplies a model on that carrier and the negative branch excludes models
  on arbitrary carriers. Different inputs may use different carrier subsets,
  operations and relations. Both branches share a decision procedure that passes
  code generation. The type choice occurs in the submitted theory, outside the
  HOL proposition. It introduces no existential quantifier over types.

## Branches, sessions and extensionality

- **023.** Lists of matching lengths represent expressions and types indexed
  by `fin n`. Injection and elimination retain index bounds and branch-count
  constraints. Lock types remain coinductive. HOL codatatypes provide extensional
  equality. The source already permits excluded middle and functional extensionality.
- **024.** A list of pairs preserves the shared finite index of each session
  payload and continuation. Type and session type equivalence remain explicit
  coinductive relations. HOL codatatypes also have extensional equality.
  HOL already provides the excluded middle and functional extensionality allowed
  by the source. As in Rocq, the reference set of `If` includes only the condition
  and the first branch.
- **044, 078.** Lists of length n represent `fin n -> T`. Branch access retains
  index bounds. Pattern matching requires equal branch counts for expressions
  and types. Contexts and thread configurations remain finite maps. In 044 each
  branch pairs a payload type with a continuation session so their lengths agree.
  HOL provides the functional extensionality allowed in both cases and the
  classical logic permitted in 078. In 044 codatatype equality supplies session
  extensionality and additionally gives extensional equality for payload codatatypes.
