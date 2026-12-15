# Round 3. Isabelle2025/HOL task review

We compared the official Rocq and Isabelle tasks with matching IDs available during this round.
Successful builds show that the tasks load. Theorem equivalence requires separate evidence.
See the [review history](README.md) for the version and subsequent changes to the tasks.

## 064. Which models must a negative decision exclude?

Rocq's `ProgramV` existentially quantifies an entire `TypeSpace` with unrestricted
`SpaceType : Type`. A negative result must rule out valid witnesses on every carrier.
The input `Finite` records supply concrete finite representations in addition to finiteness.

We gave `program_valid_on` an explicit carrier. At this stage a positive result still required
a witness indexable by natural numbers. A negative result had to hold for every HOL carrier.
We supplied enumerations of interfaces, parameters and method inputs so that solvers could
use them directly without recovering them by classical choice. The target kept its name.
PLB064 rebuilt successfully in isolation.

Requiring a countable positive witness strengthened the explicit source requirement.
Equivalence would need a proof. HOL existential quantification also leaves executability
open. Comparing this case across systems requires inspecting the submitted algorithm.

## Decidability goals proved without an algorithm

In six separate working copies we replaced only the placeholder proofs of the targets below.
Definitions and statements stayed fixed. All six Isabelle2025 sessions built successfully.
Other goals in those cases retained their placeholders. The evidence applies to the
**individual targets** tested here.

| Case | Target tested | Reason the proof succeeded |
|---|---|---|
| 010 | decidability | Choosing `λa b e. sub e a b` required no inspection of the sub rules. |
| 031 | dec_sub | Test whether an output environment exists. If so, select one with SOME. Otherwise return None. Rocq requires an actual output or a report that no solution exists. |
| 032, 085 | decidability, a_wf_wl_red_decidable_thm | Both instantiate excluded middle for a specific relation. Each passed with `by blast`. The test excluded the subtyping correspondence theorem in 032. |
| 034 | IntegratedDecidability | Use isub itself as the function. Soundness and completeness remain separate goals. |
| 089 | FC_typechecker | Test whether an assignable type exists and select one with SOME when available. This bypasses inspection of the input term. |

## Cases 001–010, 014 and 049

- In 001 environment concatenation retains duplicate types positionally. The resulting environment must match the input length and have no empty slots. Both confluence goals in 002 require a common successor at the same binding depth, for computations and values respectively. In 003 explicit premises carry the input typing proofs. Observation compares the same return value in closing ground contexts.
- Cases 004, 014 and 049 require many-one reductions. Classical existence of a function alone gives no effective algorithm. In 004 one natural-number assignment must satisfy the entire constraint list. The endpoints in 014 are constant strings of equal positive length. The inequalities in 049 share the inner substitution and allow different outer substitutions. The first two targets concern inhabitation and the last concerns typability.
- In 005 Rocq's iffT requires two conversions of derivations. HOL represents derivations explicitly, stores the intermediate type at transitivity nodes and appends the argument in the right arrow rule. The conclusion gives conversion functions without guaranteeing algorithms. In 006 only completeness requires the empty environment and Pos mode. HOL finite corresponds to Rocq's finite sets of free variables.
- In 007 both versions check cast arrow domains in the forward direction, unlike ordinary contravariant subtyping. The source of 008 defines diverge as inability to reach a value. Deriving divergence equivalence from termination equivalence is therefore valid in both systems. Case 009 checks one-step preservation of closed terms. Unfold/fold annotations must each be well formed and may differ. See the table for 010.

## Cases 011–030

See the reductions above for 014.

| Case | Findings |
|---|---|
| 011, 026, 029, 030 | In 011 each environment entry v must be a value and yield its environment type under Top. In 029 the source permits non-values and compares immediate successors of the same starting point. Case 026 accumulates intersections from the context tail and puts the current field on the right. Case 030 compares two accounts of the absence of a common ordinary upper bound, one declarative and the other given by recursive algorithmic rules. |
| 012, 013, 016 | In 012 merge applies both sides to the same argument. Runtime safety covers all multistep reachable points. In 013 removing Ann permits zero target steps. In 016 each typeof choice has findtype and the corresponding arm's subtyping test. The goal compares successors only for the same pg and well-typed starting point. |
| 015, 017, 018 | In 015 SN covers every strong successor. In 017 the translations must reach a common successor, possibly indirectly. The indices of process_exceptions and recursive translation inside closure values agree. In 018 the left and right modes are Neg and Pos. With two empty lists amber_cov returns the input type directly in the **goal** in both systems. |
| 019, 020, 021 | In 019 only preservation adds Ctx and progress requires an empty environment. Case 020 separates free-variable coverage, local closure and environment freshness. HOL finite L represents the source finite atom set. In 021 Pi consistency requires equal grades and local closure of both Pi types, allowing distinct types. |
| 022, 023, 024, 025 | Case 022 uses coinductive big-step semantics and constrains post for every in-range random outcome and every fresh allocation address. In 023 fully_reachable requires inactive or reachable for each index. Case 024 requires reachability of all active objects and deadlock freedom. In 025 divergence means infinite execution, whereas 008 defines it by failure to reach a value. The Rocq card for 025 already allows classic, so case analysis alone gives no evidence of reduced difficulty in HOL. |
| 027, 028 | nbe builds the initial environment, evaluates type and term separately and applies read_nf at the context length. Case 027 uses a single existential normal form for both NbE judgments. In 028 the normal form as an expression must be definitionally equal to the original term. HOL nf_to_exp implements the Rocq coercion. |

## Cases 031–040

- See the tests for 031, 032 and 034. Case 031 has distinct decisions returning an environment and a type. The two other goals in 034 require both subtyping implications. In 033 a program without literal locations has a type under three empty environments. Safety and disentanglement apply to every state reachable from initialization.
- In 035 the non-value branch requires a step for each store satisfying CtxOK and wf_store. The result of that step must satisfy preserve. The two big-step goals in 036 require a typed result given an execution and an execution given typing. We compared fixed-width arithmetic with the original implementation. Unsigned arithmetic takes a remainder and signed arithmetic also recovers negative numbers using the high bit. Both hi and lo in slice are positive. Value equality compares widths and list type tags too.
- In 037 a closure has two potentially different lengths. The argument scope shrinks to outer and inner determines the closure environment length and body binding depth. Case 038 changes the specified Lazy slot to Absent while preserving length. Computation failure in 039 concerns only CF and excludes evaluation at function types. In 040 the actual evaluation effect must satisfy actual ≤ declared.

## Cases 041–060

- In 041 CEq requires a matching step only when observable and GEq requires it unconditionally. App argument erasure uses the argument's grade. Case 042 retains thunk environments for CBN and value environments for CBV, with CF around the CBV return type. In 043 empty-type consistency is parametric in the lattice and related modules. Case 044 pairs payload and continuation at the same fin n index in one list. SendB bounds its index and RecvB returns continuation first.
- Case 045 checks every reached state. The source interface supplies cok, iok and absence of Object from the class table. In 046 Terminating and LEntails range over all environment-satisfying substitutions. The refinement predicate receives expression e itself. In 047 the final heaps may differ. The lattice order compares the join and second operand by set equivalence without requiring HOL equality. In 048 Rocq proof arguments provide isMap on both sides of typeCheck and NoDup(domain) for the initial lts environment. HOL makes these three premises explicit. See the reductions for 049.
- In 050 a value with an empty continuation is final and preservation retains U. In 051 the transformed terminating run may take at most the original step count. Divergence requires both runs to take exactly n steps for every n. In 052 the exception concerns mutable reachability in the **original** configuration. Case 053 extends a signature by prefixing new entries and splits two mutually recursive pairs into four HOL goals. In 054 preservation retains both environments and progress empties both.
- In 055 RSFun reverses the argument mode while keeping the type order. RSSym also swaps the types. In 056 ctx_equiv quantifies two elaborations of one source term independently and requires an actual common observed integer. In 057 applyfs folds from the right. The forward direction retains the given coercion and the reverse permits another witness. In 058 the two environments constrain free variables and local closure for source and target types respectively. In 059 reflexive sub serves as typing and preservation concerns a single weak-head step. In 060 completeness supplies preimages under erasure and soundness erases the entire environment, both terms and the type.

## Cases 061–080

- Both directions in 061 match values and heaps after sealcomp. Heaps correspond address by address in both directions. Only forward simulation requires typing. In 062 capture prediction applies to values and bounds their free-variable qualifier by the typing qualifier. State typing in 063 omits the result type parameter used in 050. See the separate analysis of 064. For any given space, 065 requires progress and preservation for every successor. Its two step rules cover receiver reduction and object method substitution, independently of the decision problem in 064.
- In 066 safe covers all multistep reachable terms. In 067 divergence requires a successor after every exact step count n. Case 068 allows the call to finish **before** k steps and otherwise preserves each old heap binding. In 069 arrow translation translates the result type under one extra environment entry and then removes the first attribute. The source goal covers only results of the form CF.
- In 070 the other program must run for the same number of steps and all same-length results must be indistinguishable. Case 071 excludes stuck terms throughout reachability. In 072 Elaboration typing preservation requires an empty environment. Case 073 requires two closed Bool programs to reduce to values. In 074 preservation allows general environments and progress requires an empty one. Preservation permits arbitrary E in 075 and requires an empty environment in 076.
- In 077 the source produces a derivation in Type and a proof of its bound. The reviewed HOL statement asserted existence of a derivation under a strict weight bound. WithR and PlusL take max and MapL adds. We required explicit derivation construction on the Isabelle cards for 005 and 077, excluding witness extraction by classical choice alone. Excluded middle alone does not establish derivability or the bound. In 078 global progress requires all threads inactive or some thread able to step. Both directions in 079 use the specification that all common **lower bounds** are bottomlike. Progress in 080 allows open environments and irrelevant uses the entire environment domain.

## Cases 081–100

- In 081 reverse correspondence recovers terms, types and an equivalence derivation before erasure, with both sides typed in the same annotated environment. In 082 reduction and equivalence carry roles, and progress has an environment irrelevance premise. Case 083 uses arbitrary environments for preservation and the empty environment for progress. Only the two typeof branch bodies increase binding depth.
- In 084 completeness starts with different work items for checking and inference. The table records the separate classical decidability test for 085. In 086 outer Some indicates an evaluator result and the inner result must still exclude stuck evaluation. Case 087 interprets result correspondence using the **output** stack. Preservation in 088 allows environment extension. In 089 choice can bypass a type-checking algorithm.
- In 090 explicit and implicit typing guarantee safety only for specified labels under a disjointness condition. Preservation in 091 permits blame. The two branches in 092 translate their own environments and types. Case 093 preserves fields in concrete states. Case 095 requires a protected-field premise for abstract states. In 094 completeness covers only user_exp and soundness requires a well-formed environment and expected type.
- Case 096 separates well-formedness after success from exclusion of MUTATIONEXP. In 097 readonly and transitive have distinct field restrictions. In 098 fold/unfold elimination allows distinct well-formed annotations. Case 099 checks one-step preservation including fork and application compatibility. In 100 program_type must be assignable and a subtype of every other assignable type. This round left 081–100 unchanged.

## Build and grading findings at the time of review

Only Isabelle cases 005, 064 and 077 changed. Rocq remained unchanged.
The local Isabelle2025 build check covered 100 sessions and exited with status 0,
reusing cached builds for unchanged sessions. All 145 target names and their order
matched case by case. Only targets contained placeholders. These checks covered
the task templates. Submitted proofs require separate grading.

For cross-system comparisons the review called for algorithm checks in 004, 010, 014,
031, 032, 034, 049, 085 and 089, and derivation construction checks in 005 and 077.
Case 064 required both an algorithm check and separate reporting of the positive
witness space. In the remaining 88 cases this round identified no translation
difference likely to affect grading.
