# Variable binding experiments

Each variant retains the upstream license for its case. PL-Benchmark adapted
variable representations, binding and substitution operations, and the related
declarations. Redistribute each task with its license files and the `third-party/`
materials for bundled dependencies. See [licensing and redistribution](../rocq/README.md#licensing-and-redistribution).

The five directories use the same IDs for variants of each original task.
All five encodings are available for 006, 009, 012, 015, 019, 027, 028, 046,
047, 049, 053, 054, 060, 061, 070, 071, 073, 081, 084 and 099. All 100 projects
built in separate copies with networking disabled. Their task cards match the
reference versions. Run the external checks below from the repository root.

## 006

Tests compare recursive identity types and reject dangling variables. The pure
de Bruijn variant looks up variables by context position and retains the atom
set returned by the original algorithm. A test covers a recursive body referring
to an outer variable in negative mode. The named and nominal variants also
compare types whose binders have different names.

## 009

Only type variables change. All five variants derive a type application step
in which the substituted type appears in an ordinary function parameter's
annotation. Pure de Bruijn tests cover shifting across an inner type abstraction,
looking up a term variable's annotation across a type binder, and preserving
labels and outer variables when unfolding recursive types. The named variant
uses name maps and the nominal variant swaps atoms to avoid capture. A test
uses the same name for a recursive binder, a free argument and a label and
checks that renaming affects only the bound occurrences.

The higher-order abstract syntax (HOAS) variant represents the bodies of
universal types, recursive types and type abstractions with Rocq functions.
Public interface tests derive a polymorphic application step and a recursive
subtyping judgment involving labeled unfolding. They exclude functions that
branch on argument syntax. The external check
`python tests/binding-encodings/009/check_hoas.py` compares judgment rules
and the axiom list on the card. Its Rocq proofs establish round trips for all
original types and expressions and agreement of the three opening operations
at every depth for every argument.

## 012

Only term variables introduced by λ and fixpoint change. Type variables,
merges, type-directed application and the multistep safety goal stay fixed.
All variants derive one step of annotated identity application and test open
substitution across a type abstraction under fixpoint. Named and nominal tests
check that merge consistency treats functions differing only in parameter
names as the same program.

HOAS tests cover annotated application, substitution of a fixpoint into itself
and consistency of two annotated functions differing only in parameter names.
`python tests/binding-encodings/012/check_hoas.py` compares all judgment rules
with the reference. The Rocq checks prove round trips for arbitrary expressions
and binder bodies and agreement of three opening operations at arbitrary depth,
including decrementing outer indices when a binder opens.

## 015

The reference uses finite indices throughout the context. The locally nameless
version draws root variables from a finite set of names. Under a binder,
`None` denotes the nearest binding and `Some` preserves outer occurrences.
Both versions derive a strong reduction step inside a λ body and a two-variable
pair elimination that leaves an outer variable free.

The named variant updates a variable map by lexical scope. The nominal variant
swaps names to choose fresh representatives. Both preserve reduction under λ.
Renaming `λx.x` to `λy.y` alone is no reduction. External checks cover simultaneous
substitution, shadowing, capture and variable order during pair elimination.
`python tests/binding-encodings/015/check_scoped_coverage.py` checks recovery of
any original program after conversion to either representation.

HOAS bodies are Rocq functions of one or two values. Typing and strong reduction
inside a body open it with fresh variables. Application and pair elimination
substitute actual arguments. Tests derive a strong step under λ, check component
order and rule out capture of outer variables. The external check
`python tests/binding-encodings/015/check_hoas.py` compiles the original rules and
converts typing derivations, basic reductions and strong reductions in both
directions in any finite open context. Strong normalization remains a task goal.

## 019

All variants derive weak pair elimination step by step. They substitute the
first component and pass the second to the resulting function. The HOAS test
uses the first component as that function's type annotation and returns the
second. It excludes meta-level functions branching on argument shape. Named
and nominal tests check three positions after substitution into a dependent
function type. Free occurrences in the domain and body stay free. Bound
occurrences in the body follow parameter renaming. The preservation and
progress statements match the reference verbatim.

## 027 and 028

All five variants retain explicit substitutions in the object language.
The locally nameless variant names external variables and uses indices inside
function and eliminator bodies. HOAS represents program and normal form bodies
by Rocq functions. Tests distinguish readback of constant and identity functions
and check explicit weakening and extension, argument order in the recursive
branch and the three scopes of equality elimination. Case 027 requires the
same syntactic normal form. In 028 converting the normal form back to a program
must yield a term definitionally equal to the input.
`python tests/binding-encodings/027/check_hoas.py` compares both variants
against their respective references offline, outside the tasks.

Named versions look up the nearest lexical binding and remove one binding
when entering the body of an explicit weakening. Readback chooses fresh names
from the output context, making the result independent of input parameter names.
Both cases test shadowing, eliminator scopes, α-renaming, β-equality and
concrete instances of the targets. The targets remain open.

Nominal versions compare bodies with finite atom swaps. At each binding
level both parameters swap with the same fresh atom. Explicit weakening
restores the previous permutation. Tests allow differently named identity
functions to share a normal form while distinguishing a free variable from
a parameter with the same name.

## 046

Pure de Bruijn indices distinguish refinement results, method parameters
and receivers by position. Classes, fields and methods retain their names.
Tests cover open typing, method execution and arguments to superclass
constructors. External proofs for the reference derive scope bounds for
method bodies, field types and method return types in the class table from
the existing typing premises.

The named and nominal variants bind `let` variables and refinement results
explicitly in typing, evaluation, class table conditions and target theorems.
External tests derive a complete `let` reduction, a call with a given method body,
an open typing judgment and an implication between Boolean refinement predicates.
`python tests/binding-encodings/046/check_named_kernel.py` checks round trips
for arbitrary reference expressions and refinement types and checks substitution
for results, parameters and receivers.

HOAS uses Rocq functions for `let` bodies, refinement predicates, method bodies
and method types. Public tests derive a `let` reduction, open typing and a method
call and check the order of the parameter and receiver.
`python tests/binding-encodings/046/check_hoas.py` compares rules, class table
assumptions and target statements offline. Separate Rocq proofs establish that
every original body is representable and instantiation agrees with the original
substitution, including for open arguments allowed by the reference. These
proofs stay outside the task.

## 047

The same open program receives two high-security inputs in separate runs.
The locally nameless variant names external inputs and indexes local variables
bound by λ, let, branches and unpack. Labels, types and storage locations
remain unchanged. Both the reference and this variant derive one execution
step after substituting an arbitrary Boolean input into the same open program
and test the scopes of case and type abstraction.

The HOAS variant applies the same body to both secret inputs. Tests cover
shadowing under λ and case, shifting open arguments and type abstraction.
Rocq functions that branch on argument syntax cannot serve as programs.
`python tests/binding-encodings/047/check_hoas.py` recompiles the reference
rules and checks two-way correspondence for typing derivations, one-step
reduction and arbitrary finite executions. A Rocq proof establishes equivalence
of the complete target propositions. The task supplies neither that proof nor
a proof of the target.

The named and nominal versions derive the same step and test capture and
shadowing. Under a binder the named version updates a map and the nominal
version swaps the bound atom with a fresh one. Results are compared up to
α-equivalence. For Booleans a separate check shows that this coincides with
the original equality and distinguishes true from false.

## 049

The semi-unification problem, pure λ terms and many-one reduction goal stay
fixed. Only polymorphic types, generalization and instantiation in Curry-style
System F change. Tests cover the polymorphic identity, environments with free
type variables and instantiation across an inner quantifier. The tests in
`tests/binding-encodings/049/` are withheld from the solving model.

## 053 and 061

Only term binding in λ and let changes. All five variants test variables in
record fields, preservation of field labels and β-reduction of open programs.
HOAS also tests type substitution across term binders. The annotation changes
and the term parameter stays fixed. Case 061 derives a structural comparison
that adds a seal around the parameter inside λ. Pure de Bruijn lookup counts
only term bindings. Untyped backward simulation in 061 permits open programs.
The sealing relation retains its original premises so dangling indices can
participate in structural sealing comparisons.

## 054

All variants test pair elimination order. Named and nominal tests check that
elimination binds only the branch body, leaves the result type annotation
outside its scope and avoids capturing a substituted free variable with the
same name. Pure de Bruijn and HOAS tests cover a result type referring to both
components and an outer variable. Both derive the identity function's type.
To recover a body's free variables the HOAS β interface instantiates it with
the closed unit type. Named and nominal versions remove parameters from the
body's free variables. All three check visibility of outer variables. The task
card matches the original.

## 060

The goals retain both directions of correspondence, two annotation witnesses
and two erasure equations. Pure de Bruijn syntax also admits free slots outside
the typing environment to distinguish local closure from typability. Tests
construct an annotated open-variable witness and check instantiation and
erasure of dependent function types. The pure de Bruijn test passed. The
reference test compiled, but its witness depends through the original definitions
on TLC's `fun_ext_dep`. The reference card lists `func_ext_dep`, which the bundled
TLC lacks. Both the card and acceptance criteria stayed unchanged.

The named and nominal variants retain the reduction, unified judgment and
bidirectional rules. They compare the original erasure equations up to
α-equivalence on named syntax. Both test annotation witnesses for open variables,
an actual β-step and capture avoidance by dependent function parameters after
erasure. Named instantiation uses a shadowing map and nominal instantiation
swaps atoms. Tests check that shadowing leaves the parameter's own type
annotation outside its scope.

HOAS represents λ and dependent function bodies as Rocq functions. Tests
cover an identity β-step, dependent type instantiation and an annotation
witness for an open variable. They exclude functions branching on argument
shape. An external proof establishes exact agreement with the original
constructor-by-constructor erasure for arbitrary inputs, including dangling
indices. Both target statements match the reference verbatim.

## 070 and 071

Both cases share the encoding of local variables and preserve global names,
visibility and operational rules. Tests in 070 show that two different secret
Booleans each take exactly one step through the same branch and produce
indistinguishable results. Tests in 071 construct a branch reduction and
exclude a stuck initial state. Pure de Bruijn tests distinguish an outer variable
from a newly bound payload when a dependent branch type refers to both.

Named and nominal variants derive an identity function whose term parameter
and dependent function type parameter have different names. Case 070 also
checks public and secret case steps and shows that secret Booleans can be
indistinguishable while remaining distinct under α-equivalence. Case 071
verifies reachability of a branch reduction and excludes a stuck initial state.

HOAS constructs bodies with `bind (fun x => ...)` and instantiates them with
`run`. Both variants derive identity typing, public and secret case steps
and application of a global OADT type body. They distinguish local and global
names with identical spellings. External Rocq proofs by constructor establish
round trips between the syntaxes and agreement of instantiation with the
original opening at every depth and argument, including the rule that leaves
sealed secret values untouched. In 070 comparison after opening two bodies
with a fresh name is equivalent to the original direct comparison of bodies.
Both cases retain their original targets and axiom lists.

## 073

All five variants construct an indistinguishability relation, two typing
derivations and two reduction sequences for distinct secret Boolean inputs.
The named and nominal variants use α-equivalence for the original syntactic
equality and check that it coincides with ordinary equality on Boolean literals.
Tests cover renaming an identity parameter and substituting a free variable
into a dependent function type without capture by a like-named inner parameter.

HOAS λ, Π and Σ accept Rocq functions and instantiate them by application.
Each original syntactic body gives an admissible function. An internal proof
shows that reconstruction recovers the body. A negative test excludes functions
that inspect whether the argument is true and choose different constructors.
The target theorem matches the reference verbatim.

## 081

All variants derive types for the annotated and erased identity functions.
Only term variable encoding changes. Coercion variables keep their original
names and local indices. Named and nominal variants compare terms, coercions
and contexts up to α-equivalence. The external check
`python tests/binding-encodings/081/check_representation.py` verifies round
trips and erasure. `python tests/binding-encodings/081/check_hoas.py` compares
HOAS rules with the original and tests independence of term and coercion
opening. Both targets retain all original subpropositions.

## 084

All variants preserve soundness and completeness for checking and inference
and derive the polymorphic identity. Pure de Bruijn tests propagate a solution
for an unknown type across two binding levels. Named and nominal tests exclude
references to later free type variables in solutions while admitting bound
occurrences of the same name.

`python tests/binding-encodings/084/check_representation.py` loads the reference
and verifies worklist round trips and α-equivalence for these two variants.
`python tests/binding-encodings/084/check_hoas.py` compares all rules and four
goals with the original and builds the public project and audit copy separately
offline. Rocq checks that a type abstraction shares one binder between the
program and its annotation, that nested quantifiers preserve outer variables
and that the original worklist ordering restriction still applies.

## 099. Type preservation for tree calculus

Each directory contains an independent Rocq project for 099. Program trees
have no binders, so the variants change type quantification. Program syntax,
one-step reduction, the three typing constructors, target theorem and card
stay fixed. All five retain the empty set of allowed additional axioms.

| Directory | Quantifier representation |
|---|---|
| `de-bruijn` | An unchanged copy of the reference. Relative variable indices shift across quantifiers. |
| `locally-nameless` | Free variables have names. In a quantified body `None` denotes the nearest binder and `Some None` the next outer binder. |
| `named` | Quantifiers carry names. Type comparison tracks each side's enclosing binders for α-equivalence. Substitution renames explicitly to avoid capture. |
| `nominal` | Quantifiers carry names. Atom swaps and freshness define α-equivalence and substitution directly on names. |
| `hoas` | Quantifiers take a Rocq function `dtype -> dtype` and instantiate by application. Rules executing bodies require `Body` to admit only syntactic contexts and exclude pattern matching on the argument. A sealed Hybrid-style deep embedding hides the underlying constructors from solutions. Rocq proofs establish the public interface properties. |

`tests/binding-encodings/099/check.py` checks all five tasks in temporary copies.
It tests capture avoidance, contravariant positions and instances of `sub_tree`
with free type variables. It also checks that HOAS excludes inadmissible functions.
Tests and answers stay outside the tasks. These checks leave equivalence of
the five variants and the preservation theorem open.
