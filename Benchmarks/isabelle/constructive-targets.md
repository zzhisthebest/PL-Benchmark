# Constructive requirements for ten Isabelle tasks

The [Rocq tasks](../rocq/) with matching IDs define the reference problems.
This work changed only Isabelle. Cases 032 and 085 fall outside this group.
See the [translation notes](translation-notes.md) for their proof requirements.

| Case | Implementation to submit | Property to prove |
|---|---|---|
| 004 | Map an H10C constraint list to a System F environment and type. | The constraints are satisfiable exactly when the output type is inhabited in that environment. |
| 014 | Map a semi-Thue rewriting system to an intersection type inhabitation instance. | SSTS01 holds exactly when the output is inhabited. |
| 049 | Map a semi-unification instance to a pure lambda term. | The two constraints have a joint solution exactly when the output term is typable. |
| 010 | Implement a Boolean subtyping test. | For every environment and pair of types, the result agrees with the source subtyping relation. |
| 031 | Implement a subtyping solver and a type inference function. | Returned environments and types must be valid. None must rule out every witness. |
| 034 | Implement two decision procedures relative to the supplied enumerations and intersect. | Under the original interface conditions every input eventually receives an answer and every answer is correct. The soundness and completeness goals remain unchanged. |
| 089 | Implement a type checker for closed terms. | The input must have the returned type. None must rule out all assignable types. |
| 005 | Convert between BCD derivations and sequent derivations with an empty axiom list in both directions. | Each valid input yields a valid derivation between the same two formulas. |
| 077 | Compute a derivation after cut from the two original derivations. | Under the original premises the same output must derive the target and satisfy the strict weight bound. |
| 064 | Decide program validity and choose the carrier type for positive witnesses. | Every well-formed program must receive an answer. Acceptance requires a model. Rejection must rule out models on every carrier. |

Replace the named placeholder functions and prove their correctness. The placeholders
allow the starter theories to load. Isabelle's `export_code … checking SML` compiles
the functions. Specifications and correctness proofs need not be executable.
The Rocq reduction statements have no separate computability predicate. Exportable
mappings express the constructive requirement without imposing a time or complexity bound.

## Fuel in 034 and 064

The Rocq proofs cover only interfaces satisfying the premises or well-formed inputs.
Requiring termination on invalid interfaces in HOL would strengthen the task.
Solvers may implement bounded steps and prove that sufficient fuel exists for
valid inputs. A total implementation can ignore fuel and return Some.

## Witness types in 064

Solvers fill in a **type slot** for positive witnesses. The initial `unit` is
replaceable. Models may use different carrier subsets and operations for different
programs. The negative branch quantifies over an independent arbitrary carrier.
A build with an uncountable carrier containing `nat set` succeeded. There is no
countable-model assumption. Where Rocq uses dependent types, a HOL submission
must explicitly select the type representing its positive witnesses.

## Checks on alternative implementations

In separate copies of the tasks, we tested mappings for 004, 014 and 049 that
selected outputs by the truth of the source problem. For 010 and 034 we used
the original judgments directly as decision functions. For 031 and 089 we
selected outputs by classical choice and for 005 and 077 we selected derivations
the same way. All nine builds reached code generation and failed there, with
valid syntax and unchanged theorem names. Case 064 built successfully with
an uncountable positive carrier. These experiments tested the task interfaces
and submission requirements. They left the full solutions open.
