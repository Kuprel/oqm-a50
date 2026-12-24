# Preparing the quantum Golay logical zero

[Paper (PDF)](output/pdf/A50.pdf) · [LaTeX source](A50.tex) · [Guide to the Lean proof](PROOF.md) · [Verification log](output/verification.txt)

**Five layers suffice with 44 CNOTs. Lean verifies a [lower bound of 37 CNOTs](lower37/Lower.lean) at any depth.** These are partial results for [Open Quantum Problems A50](https://openquantumproblems.com/p/A50). Write $g(D)$ for the minimum CNOT count at depth **at most** $D$. There are 23 wires, arbitrary connectivity, disjoint pairs within each layer and free single-qubit Cliffords before, between and after layers. Preparation is exact up to global phase.

The [paper](output/pdf/A50.pdf) proves both bounds. The proof of 37 starts with a circuit, reduces it to a graph on ten groups and excludes every possible graph. See the [short mathematical argument](lower37/SHORT.md) and [Lean theorem](lower37/Lower.lean#L10). Run `./verify.sh` to check the complete project or `./verify37.sh` for the lower bound alone.

| Allowed CNOT layers | Bound on the minimum count | Verified circuit |
|---|---|---|
| At most 4 | Impossible by [Anson Ye](https://github.com/jpbruneton/open_quantum_problems/issues/140) | |
| 5 | $37 \le g(5) \le 44$ | [Drawing](output/golay_44cx_d5.svg) · [OpenQASM](circuits/golay_44cx_d5.qasm) |
| 6 or more | $37 \le g(D) \le 43$ | [Drawing](output/golay_43cx_d6.svg) · [OpenQASM](circuits/golay_43cx_d6.qasm) |

## What changes for A50

* **One fewer gate at the optimal depth.** The catalogue lists [Tolga Mert Gülebay’s circuits](https://github.com/jpbruneton/open_quantum_problems/issues/100) with 45 CNOTs in five layers and 43 in six. Our five-layer schedule uses widths 11, 11, 9, 6 and 7. It prepares the exact target in the original cyclic order. Our six-layer circuit matches the earlier count.
* **A lower bound for the full circuit model.** Gülebay’s [bound of 32](https://doi.org/10.5281/zenodo.24938991) assumes Hadamards followed by CNOTs. The proof here allows arbitrary changes of local Clifford basis throughout. The minimum stabilizer weight gives 35. The overlap of weight-seven Golay supports rules out 35 as well. Pages 3–7 give this intermediate bound of 36.
* **Excluding 36 gates.** On pages 8–11 the [proof](lower37/SHORT.md) bounds how many small vertices can occur when edges carrying no output are contracted. It reduces the obstruction to 43 cases on ten vertices. One cut inequality rules them all out, using two tree leaves at once in the last case. The [earlier proof](lower37/README.md) checks 167,930 graphs on 26 vertices.
* **The exact optimum remains open.** A 43-CNOT circuit in five layers or a 42-CNOT circuit at any depth would improve an upper bound. The theorem `A50.records_iff` shows that excluding both possibilities would determine the full curve. Neither exclusion is assumed or proved.

The comparison is with the A50 catalogue on 19 December 2026. The catalogue has since credited lower bounds of 38, [proved in Lean by Ali Can Bozkurt](https://github.com/jpbruneton/open_quantum_problems/issues/169) from the graph reduction here, and 39, by [Saturnboots’ computer search](https://github.com/Saturnboots/quantum-research-notes/tree/ca4209aba20bfb8a0f2f6e2aa917bf1738d71efe/A50-golay-logical-zero). The [paper](output/pdf/A50.pdf) gives the references and distinguishes the circuit models.

## Verification

Run the checks from the project root.

| Command | What it checks |
|---|---|
| `python3 check_paper.py` | Python standard library only. Compare the printed five-layer schedule with Lean and OpenQASM, simulate both circuits exactly, check the parity masks, code distances and overlaps, all single-omission obstructions, inequalities (4), (5) and (10), and all 43 graph cases. |
| `./verify.sh` | Build with Lean 4.33.0 and Lake, audit the axioms, replay all library modules with `leanchecker`, then run the Python checks with Lean typechecking of the manuscript references, main statements, schedules, masks, transfers and prices. |
| `./verify37.sh` | Build the [37-CNOT theorem](lower37/Lower.lean), check its type and axioms, and replay every new module with `leanchecker`. See the [saved log](output/short37.txt). |
| `python3 -B lower37/short.py` | Independently check the local inequality and 43 graph cases using the Python standard library. The [certificate generator](lower37/certificate.py) is optional. |
| `python3 lower37/run.py` | Reproduce the earlier 26-vertex proof using Lean and a C++17 compiler. |
| `uv run render.py --check` | Rebuild with Tectonic and compare page text and drawing commands with the supplied PDF. To regenerate the PDF use `uv run render.py`. |

The Lean project uses the standard library and has no Mathlib dependency. The [saved log](output/verification.txt) prints the model, theorem statements, axiom reports and circuits. Run `python3 draw.py` to regenerate the circuit drawings and verify their coordinates.

[Anson Ye’s proof](Proof/NOTICE.md) supplies the model, amplitude and Pauli lemmas, and the exclusion of four layers. The included sources have a CC BY 4.0 license and a [record of the one syntax change](Proof/NOTICE.md). The new schedules and parity certificates are in [A50.lean](A50.lean). The count proof is in [Bound](Bound) and [lower37](lower37/SHORT.md). [Finite](Finite) reduces the remaining questions to finite searches.

**AI use.** OpenAI Codex packaged the Lean project, developed and formalized the lower bound of 37, wrote the paper and ran the checks. Claude assisted with an earlier README revision.

## Exact model

Wire *i* is coordinate *i* in cyclic order, starting at zero. The classical generator polynomial has coefficients at 0, 2, 4, 5, 6, 10 and 11. The 12 checks are its shifts by 0 through 11. The target has equal positive amplitudes on all 2,048 words satisfying those checks, up to a global phase. It vanishes elsewhere.

[Proof/Core.lean](Proof/Core.lean) represents amplitudes as pairs of integers, omitting the common normalization of each Hadamard. Equality of rays requires one nonzero common value on the correct support. This represents the normalized physical state because each omitted factor is uniform across all basis states. There are exactly 23 qubits initialized at zero, arbitrary local H and S gates, and CNOTs grouped into disjoint pairs. H and S generate the one-qubit Clifford group up to phase. The circuit type has no ancillary wires, measurement or postselection.

## How the circuits were found

For the construction search only, start with 11 Hadamards and use CNOTs thereafter. Each wire holds a binary linear form on 11 independent bits. A CNOT with control form *a* and old target form *b* changes the target to *a + b*. A zero target gives a copy. The 23 desired output forms are the columns of a generator matrix of the cyclic dual.

The search added auxiliary forms and looked for independent three-term equations among the forms. Each equation says that three columns sum to zero. When the equation matrix on a set of *n* columns has rank *n − 11*, the 11 input bits determine the remaining forms once an independent basis has been chosen. The next step was to schedule the equations and copies, choosing which column was produced, which served as the control and which was overwritten. The five-layer witness uses 43 distinct nonzero forms, 32 independent equations and 12 copies. The six-layer witness uses 42 forms, 31 independent equations and 12 copies. The rank test alone does not give a schedule. Only the two explicit gate lists are used in the proof. Failure of this construction method would not rule out circuits with general local Clifford gates.

## Checking the constructions

The five-layer circuit has widths 11, 11, 9, 6 and 7. The six-layer circuit has widths 10, 10, 6, 7, 5 and 5. Both start with 11 Hadamards. In the drawings, each band is a parallel layer. A filled dot controls a circled plus. The horizontal offset within a layer makes the vertical lines legible.

For each circuit, invert the CNOT sequence on a symbolic output string. The 12 input positions that did not receive Hadamards must be zero, giving 12 binary parity equations. The theorem `A50.pivot_iff` proves that a row operation preserves the solution set on every word. The kernel checks equality of the two reduced lists of parity masks, once for each schedule. Ye's amplitude lemma then gives `exactRay`. The statements `A50.Five.witness` and `A50.Six.witness` include the depth, the number of CNOTs, disjointness and output.

The independent [checker](check.py) reads both OpenQASM files, compares their gates with Lean, propagates a sparse amplitude dictionary and generates the target words using the cyclic parity recurrence. It also propagates the 12 input Z checks and verifies equality of the 4,096-element spans. Its independent checks are supplementary to the proofs.

## Why every circuit needs at least 37 CNOTs

First we use that every nonidentity Pauli stabilizing the target has weight at least seven. We then use the overlap of the weight-seven supports. Both arguments apply at any depth.

### Information across a cut

Label the products of the 23 input Z operators by 23 bits. Track the unsigned Pauli images through the gates. Distinct labels produce a nonidentity Pauli when their images are multiplied. At the target that product has weight at least seven. Consequently, if at most six output wires are hidden, the visible restrictions distinguish all the labels.

A visible restriction can initially be described by one bit per visible wire. If the number of hidden wires is *h*, start with *k + h = 23*, where *k* is the number of bits in the description. A CNOT across the boundary costs at most one extra bit. The control can receive only the target's Z bit, and the target can receive only the control's X bit. Changing a wire's side increases *k + h* by at most one. When revealing it, use two bits for its Pauli label and subtract one hidden wire. When hiding it, retain the old description. Local gates and CNOTs on the same side cost nothing. See [Signal](Bound/Signal.lean) and [Distance](Bound/Distance.lean).

### Turning the circuit into a graph

Start with one isolated vertex for each wire end. Insert one edge between the current ends for each CNOT. Whenever an end reaches degree two, attach a fresh vertex by an edge and move that end to the new vertex. Thus every used internal vertex has degree three. The number of edges plus the sum of the endpoint degrees is three times the CNOT count *m*.

A coloring of the vertices determines which wires are hidden throughout. Each cut edge pays for a crossing CNOT or a change of side. At the output, if *h* is at most six, the encoding requires at least 23 bits by injectivity. Thus any such cut has size at least *h*. In particular every endpoint has degree one. This leaves 23 leaves and *3m − 23* edges. See [Network](Bound/Network.lean) and [Lower](Bound/Lower.lean).

### Suppressing the leaves

An edge weight counts terminals already suppressed along that edge. Given a set of vertices, let *r* count selected remaining leaves, *I* sum the weights of edges entirely inside, and *T* sum the weights of edges with at least one endpoint inside. The invariant is

    r + I ≤ 6  implies  min(r + T, 6) ≤ size of the cut.

It holds initially with all weights zero. The invariant rules out adjacent leaves, leaves with a common neighbor, and a loop at a leaf's neighbor. Remove a leaf and its trivalent neighbor. Replace the two other incident edges of weights *s* and *t* with an edge of weight *1 + s + t*. The cut isolating the removed pair implies that this new weight is at most two.

For equal colors at the new endpoints, assign their color to both removed vertices. For different colors, the two choices for the removed pair give the consecutive intervals from 0 to *s* and from *s + 1* to *s + 1 + t*, with the same cut size. This preserves the invariant. Each step removes two edges and adds one to the total weight. The result has *E = 3m − 69* edges and total weight *W = 23*. All used vertices have degree three. See [Reduce](Bound/Reduce.lean) and [Contract](Bound/Contract.lean).

### Counting the attachments

Write *d(x)* for the sum of the three incident weights, counting a loop twice. For a set of at most three used vertices with a cut of size at most five and sum of incident weights at most 13, the internal weight is at most six. The invariant implies that the sum of the incident weights, plus the sum of *2 − w* on internal edges of weight *w*, is at most three times the number of vertices.

At a vertex *x* write *d = d(x)*. Index the three edge ends by *i* and let *aᵢ = d(yᵢ) − wᵢ*, where *yᵢ* is the vertex across the edge. Applying the preceding estimate to a singleton, a pair and a three-vertex star gives

    d ≤ 3,    d + aᵢ ≤ 4,    d + aᵢ + aⱼ ≤ 5  for distinct ends i and j.

The formal argument also handles loops and multiple edges. These inequalities give the following local estimate, where positive parts truncate negative values at zero.

    3d + Σᵢ max(0, aᵢ − 1) ≤ 6 + Σᵢ max(0, d − wᵢ − 1).

To see this, for *d = 3* the left sum vanishes and the right sum is three. For *d = 2* the left sum is at most one, and a zero-weight end gives at least one on the right. For *d = 1* the left sum is at most three. For *d = 0* it is at most six.

Summing over the graph cancels the two positive-part sums in opposite directions. The total load is twice the total weight. Counting the three edge ends at each used vertex now gives *3W ≤ 2E*. Substitution gives *69 ≤ 6m − 138*, hence *m ≥ 35*. See [Core](Bound/Core.lean) and [Density](Bound/Density.lean).

### From 35 to 36

For a cut hiding seven terminals with only six crossing edges, the encoding has a collision. The two Pauli labels differ on exactly those seven wires. Their product is pure Z because the minimum nonzero X weight is eight. Every such support has the same twelve parity values, all one. Distinct supports have symmetric difference of weight at least eight and therefore intersect on at most three wires. See [Seven](Bound/Seven.lean).

During suppression, put both removed vertices inside a selected set whenever either endpoint of the replacement edge is inside. This lifts the set back to the original graph, preserving the cut size, the number of covered terminals and unions. In the final cubic graph, two four-vertex sets that touch weight seven with cut size six must coincide if their intersection touches weight at least four. [Overlap](Bound/Overlap.lean) proves this implication. [Stars](Bound/Stars.lean) and [Paths](Bound/Paths.lean) use it to forbid the two configurations on page 6.

These restrictions let us replace the preceding local estimate by inequality (5) on page 7. [Charge](Bound/Charge.lean) checks the integer transfers for every allowed choice of edge weights, gains and marks. Summation cancels the two directions of every transfer, leaving **11W ≤ 7E**. A 35-gate circuit would have *E = 36* and *W = 23*, requiring *253 ≤ 252*. Thus *m ≥ 36*. The proof uses no circuit search.

### From 36 to 37

The [argument on pages 8–11](lower37/SHORT.md) keeps the weights of crossing edges in the transfer estimate and tracks which selected outputs can be omitted individually. A second charge calculation bounds the number of small groups after contraction. The [Lean checker](lower37/Check.lean) proves that the [branching certificate](lower37/Certificate.lean) excludes every graph allowed by the [circuit reduction](lower37/Model.lean). Both the reduction and the computation are part of the proof of [`Bound.lower37`](lower37/Lower.lean).

## Bounding the remaining search in Lean

The theorem `A50.forty_two` reduces the any-depth question exactly to `A50.Search 42 42`. For budgets above 42 the existing six-layer circuit already suffices, so `A50.stabilizes` proves that the attainable counts at every depth of at least 42 are the same as at depth 42. The theorem `A50.records_iff` makes the following equivalence explicit.

* The exact frontier has minimum count 44 at depth five and 43 at every larger depth, with no shallower solution.
* Both `A50.Search 42 42` and `A50.Search 5 43` are false.

The equivalence is proved. The two exclusions are open. Finding a witness for either predicate would improve the corresponding upper bound.

In the original semantics the lists of free local gates can be arbitrarily long. [Finite/Local.lean](Finite/Local.lean) uses 24 single-wire words. In circuit order these are S to the power *a* followed by one of the empty word, HSSH, H, HS, HSS or HSSS, with *a* from zero through three. For both possible gates prefixed to each word, Lean checks the corresponding representative in this list directly on a symbolic pair of amplitudes, keeping a common injective scalar map. [Finite/Blocks.lean](Finite/Blocks.lean) verifies that gates on distinct wires commute and collapses a complete local list to one word per wire. [Finite/Plan.lean](Finite/Plan.lean) absorbs empty layers and bounds each remaining matching to 1 through 11 gates. These facts prove `A50.finite_search` without a restriction on the original positions of local operations.

## What deleting gates can achieve

Lean proves `A50.Six.no_deletion` and `A50.Five.no_deletion`. Start with either ordered list of directed CNOTs. Keep any subsequence and choose arbitrary single-qubit Clifford gates before and after that subsequence. Exact preparation requires keeping **every** CNOT. These theorems concern the two specific lists with all local operations at the ends. A new list of pairs or interspersed single-qubit gates can fall outside the theorems.

The proof in [Bound/Prune.lean](Bound/Prune.lean) tracks an input Z stabilizer. After the opening local operations, its X and Z components can each occupy its original wire. For a CNOT from *a* to *b*, enlarge the possible X support to include *b* if it contains *a*. Enlarge the Z support in the opposite direction. Keep all earlier positions. This allowance covers retaining or skipping the gate, even when a retained gate would cancel a component. The final local operations preserve containment in the union of the two masks.

For every omitted gate, [Bound/PruneData.lean](Bound/PruneData.lean) specifies a starting wire. The resulting union mask cannot support a nonidentity Pauli stabilizing the desired state. To see this, apply the twelve cyclic checks to either component of a target stabilizer. The X results are all zero and the Z results are all equal. The XOR of four checks therefore gives zero for either component. Each certificate step chooses four checks whose XOR intersects the current mask at just one position, forcing that position to vanish. When the mask empties, the stabilizer would be the identity, contradicting invertibility. The kernel verifies 43 and 44 certificates respectively. A shorter subsequence has at least one omitted gate, so the argument covers simultaneous deletions.

## A reproducible search for 42

The optional [SAT search](search.py) tests two restricted families. Choose one of the pictured schedules. Replace its first layer by any matching, allow each later pair to be deleted in place, and allow any choice of local Clifford frames. In the reverse sweep a wire is represented by two columns of the unsigned target stabilizer tableau. A local change of basis can permute its three binary forms. Retain one form at each end of a CNOT and add it to the opposite complementary form. Changing that complement by adding the retained form is absorbed by a local basis choice. At the first-layer boundary, require either a single-qubit state or a Bell pair, counting one gate per pair. The column data used to initialize the search are verified against the cyclic row spaces.

Run the following with Python and the optional `python-sat` package. The saved runs used version `1.9.dev27` and CaDiCaL 1.9.5.

```sh
python3 search.py --budget 42
python3 search.py --budget 43 --depth 5
python3 search.py --budget 43 --depth 6
python3 search.py --budget 44 --depth 5
```

At budget 42 the solver reported [UNSAT for both families](output/search.txt). At budget 43 the solver also reported [UNSAT for the five-layer family](output/five43.txt). The matching-budget runs are [positive controls](output/controls.txt). The search omits signs and performs no proof replay in Lean. A SAT assignment is a candidate for further verification. No solver answer is an assumption in the formal results. In particular an unrestricted circuit can use different pairs in every layer.

The option `--free 2` allows a new second matching as well. The option `--limit 100000` sets a solver conflict limit. Both exploratory two-free-layer runs reached this limit at budget 42. An UNKNOWN result gives no exclusion.

### An independent check with two free opening matchings

For [the five-layer circuit](circuits/golay_44cx_d5.qasm), allow **both** opening layers to use arbitrary disjoint matchings. Keep any ordered subsequence of the final 22 pairs and allow arbitrary single-qubit Cliffords throughout. A separate [enumeration](output/suffix.txt) rules out budgets 42 and 43 for this family. The two-free-layer SAT run above reached its conflict limit. This independent calculation uses different constraints and has no solver dependency. Run `python3 suffix.py` with a C++17 compiler named `c++` or set `CXX` to the compiler path. This computation sits outside the Lean proof.

1. A stabilizer is recorded by the positions of its nonidentity Paulis. On one CNOT, a position can be toggled only if the opposite endpoint is occupied. [suffix.cpp](suffix.cpp) propagates all such possibilities through the 22 scheduled pairs. It indexes the resulting supports against all unsigned target stabilizers, using X words in the cyclic dual and Z words in the cyclic code. After two layers, no weight-one stabilizer can reach the target. The weight-two possibilities give 16 combinations of support and target label.
2. To test two proposed stabilizers together, classify their local entries as both absent, first only, second only, equal nonzero, or distinct nonzero. These are the five orbits under single-qubit Clifford actions. At each scheduled gate, enumerate the CNOT and the identity on all ordered pairs of local entries. Repeatedly remove values with no compatible transition. A gate is forced if the identity cannot connect its surviving input and output values. The test retains a superset of the jointly realizable cases.
3. Two independent commuting weight-two operators on the same support anticommute locally at both ends. If they overlap in just one position, their local axes agree there. Using these facts in the preceding test, no three independent weight-two images are pairwise compatible. The span of the stabilizers of weight at most two after the opening thus has dimension at most two.
4. The first matching prepares Bell pairs and singletons up to local gates. A nonentangling first gate can be dropped. Write *k* for the number of Bell pairs and *l* for the number of second-layer gates. The *23 − 2k* singletons each yield a stabilizer of weight at most two after the second layer. Every one of the *23 − 2l* idle wires in that layer must belong to a Bell pair, since an idle singleton would yield weight one. For a Bell pair with one idle endpoint, choose the stabilizer whose active endpoint has the axis retained by the CNOT. For two idle endpoints, use both generators. These contributions are independent. Thus *46 − 2k − 2l ≤ 2*, forcing *k = l = 11*.
5. For a Bell pair with two active endpoints, repeating the same edge or retaining both ends of the same Bell stabilizer would give another independent short stabilizer. The two retained axes must therefore correspond to distinct Bell stabilizers. Each spreads from the pair to exactly one second-layer neighbor. For a Bell pair with one idle endpoint, the two supports are the pair itself and the pair with its one neighbor. In both cases the two stabilizers anticommute locally on the original pair. This gives the input patterns for the joint test.
6. [suffix.py](suffix.py) covers each wire once, with one idle wire per layer, requiring consistent second-layer partners. It finds 16 possible opening layouts among 1,776 local options. Every surviving layout forces all 22 later gates. The known witness appears among the survivors. Survival alone does not certify any of the other layouts.

The unrestricted 42-CNOT question remains open. The six-layer suffix with two arbitrary opening layers also remains unresolved by these checks.

### Replacing a gate in 1,989 schedules

The [starting circuits](circuits/starts43.txt) contain 1,989 distinct directed CNOT lists. Each line gives 11 initial Hadamard wires, then 43 ordered control and target pairs in circuit order. The first line is `A50.Six`. The second follows the [published 43-CNOT schedule](https://github.com/jpbruneton/open_quantum_problems/issues/100). The remaining lists were generated by scheduling ternary equations as described above. Different lists may be equivalent after commuting disjoint operations or applying code symmetries.

[splice.cpp](splice.cpp) verifies each starting list by reversing all 43 gates on eleven independent cyclic dual generators. It tests the following restricted changes.

* Delete any one CNOT.
* Delete any two CNOTs and insert a two-qubit Clifford on any pair at any cut of the remaining list.
* In both cases allow arbitrary single-qubit Cliffords before and after the whole list. The surviving CNOTs retain their original directions and order. Gates disjoint from the insertion can be commuted past it.

The search includes all 720 unsigned symplectic actions on two wires. This is a relaxation that includes a CNOT with arbitrary local gates on the chosen pair. A matching action would still require a physical circuit and a gate-count check. In particular a physical SWAP is not assumed free.

For each input stabilizer, the possible starting axes are X, Z and Y. Every choice must have a propagated support that occurs among the target stabilizers. The program precomputes the 8,388,607 nonidentity target labels. On a fixed pair it propagates the sixteen possible differences to the output and checks the supports for each action. It then searches for simultaneous generator images. On each wire, the choice of final local Clifford must preserve which axes are equal and which are distinct. Signs are omitted from these necessary conditions.

The [run](output/splice.txt) tested 1,881,594 deletion choices across the starting pool. There were 344,334 cases left after individual tests and zero consistent simultaneous assignments. A [control](output/splice-control.txt) restores the 43-gate budget by deleting one gate and permitting one insertion. It finds an assignment. These are computational search results outside Lean.

```sh
c++ -std=c++17 -O3 splice.cpp -o /tmp/a50-splice
/tmp/a50-splice control < circuits/starts43.txt
/tmp/a50-splice < circuits/starts43.txt
```

## Random searches

These experiments look for candidates. Visits can repeat the same circuit or label set, and the random choices do not sample all circuits uniformly. Search failures give no lower bound.

* [clifford.cpp](clifford.cpp) starts at the desired output and works backward. At each wire, X, Z and X+Z denote the three linear forms in an unsigned stabilizer tableau. Each move retains one form at each endpoint and adds it to a complement on the other wire. This represents a CNOT conjugated by local Cliffords. The search changes the pairs, axes, order and number of moves using simulated annealing. Equal forms at two distinct wires allow a gate that disentangles at least one wire. The search greedily performs such gates and counts each of them. It checks that every supplied 43-gate starting circuit reaches a product state. A candidate still needs signs, a forward schedule and exact validation.
* [wander.cpp](wander.cpp) searches the Hadamard-first model using random restarts and a pool of promising label sets. One mutation shifts a random collection of intermediate values by a common XOR. A three-term equation changes only if the collection contains an odd number of its terms. This gives a way to score many shifts for a randomly chosen collection. The program recomputes the rank independently of the scoring calculation after every accepted move. For 41 distinct labels the required rank is 30. Reaching that rank would call for a scheduling check.

The seeds below reproduce the settings of the [saved runs](output/random.txt). Compiler and platform differences can change random trajectories. The optional standard input of the second program consists of 18 auxiliary labels per line. With empty input it builds its own pool.

```sh
c++ -std=c++17 -O3 clifford.cpp -o /tmp/a50-clifford
/tmp/a50-clifford 367642 3000 1900 42 < circuits/starts43.txt
/tmp/a50-clifford 774660 13000 2750 42 < circuits/starts43.txt
/tmp/a50-clifford --symmetry 7715559 1800 2700 < /dev/null
c++ -std=c++17 -O3 wander.cpp -o /tmp/a50-wander
/tmp/a50-wander 2803629 18000 < /dev/null
python3 random_starts.py | /tmp/a50-wander 250390 2150
/tmp/a50-wander 818205 1100 42 < /dev/null
echo '1611 581 596 901 1435 1581 1682 1939 1984 1920 1367 1746 1086 1659 1548 1417 18 85 1112' | /tmp/a50-wander 818205 100 42
```

The grouped Clifford run chooses permutations of orders 2, 3, 5 and 7 that preserve the code. It mutates blocks of gates obtained by applying one permutation repeatedly to a pair. It also allows individual gates and an unrestricted greedy finish. Its best completed reduction took 47 gates. The other two Clifford runs reached 43.

The two 41-label runs made 8,420,690 proposals, scoring 5,955,798,101 common shifts. They reached rank 29. The second run used [random_starts.py](random_starts.py) to remove one auxiliary label at random from each of the 1,989 schedules. The final argument 42 on the last two commands is the **number of labels**, corresponding to a 43-gate control. With empty input the shorter control reached rank 30 of 31. The seeded control repaired a damaged label set, reached rank 31 and yielded a verified 43-CNOT schedule. The controls illustrate how strongly the starting data can affect this search.

## A necessary condition on intermediate values

[Bound/Labels.lean](Bound/Labels.lean) formalizes the relation test for Hadamards on distinct wires followed by CNOTs. The theorem `A50.auxiliary_limit` allows any number of such initial Hadamards and any valid CNOT schedule of cost at most 42. It produces a list of **at most 18 auxiliary labels** in addition to the prescribed 23 output columns. The labels are 11-bit integers. Zero and repeated labels can be ignored.

Here is the counting argument. Label each output wire by its column in an eleven-row generator matrix of the cyclic dual. Lean verifies the eleven rows against the cyclic parity checks. Reversing a CNOT replaces one label by its XOR with the control label. Each bit of the reversed labels describes a possible input word, so every nonzero input label must belong to a wire that received a Hadamard.

There are at most eleven nonzero input positions. To see this, encode arbitrary values on these positions using the first eleven coordinates of their output. The cyclic parity recurrence determines every remaining output coordinate. The inverse circuit recovers the input. Together with the bits on all other input positions, this gives an injective encoding of 23 bits. The counting lemma in [Signal](Bound/Signal.lean) gives the claim.

Track the length of a list covering all values encountered, plus the number of currently nonzero wires. Initially this sum is at most 22. When the old target is zero, the new value is a copy and the list need not grow. Otherwise, at most one list entry is needed and the number of nonzero wires cannot increase. At the end all 23 wires are nonzero, so the list has length at most 22 + 42 − 23 = 41. Removing the 23 distinct output values leaves at most 18 entries.

The theorem also constrains the assignments to this list. Assign zero to label zero and require that whenever *a*, *b* and *a XOR b* are present, the assigned bits respect the XOR. Lean proves that the output bits form a word of the cyclic dual and that zero outputs force zero everywhere on the list. Thus restriction to the outputs has trivial kernel.

In linear algebra terms, there are at most eleven independent assignments. The actual eleven bit coordinates give eleven independent assignments because the output labels span the 11-bit space. This is the rank test used below. The translation to matrix rank and the C++ enumeration are outside the formal proof.

## Excluding up to five triple labels

Every nonzero 11-bit label has a unique expression as the XOR of one, two or three distinct output columns. The program checks all 23 + 253 + 1,771 possibilities. Call the latter two kinds *pairs* and *triples*. The [enumeration](output/triples.txt) found no set passing the rank test with at most 18 auxiliary labels and at most five triples. This permits every choice of pair labels. The six-layer witness uses nine triples. The search leaves six or more triples open, as well as the model allowing interspersed local Clifford gates.

```sh
c++ -std=c++17 -O3 triples.cpp -o /tmp/a50-triples
/tmp/a50-triples
```

The [program](triples.cpp) first checks a positive control. With only the nine triples from the six-layer witness and an auxiliary budget of 19, it finds ten pairs and checks rank 31 directly on the resulting 42 labels. The exclusion uses no search cutoffs.

### Symmetry reduction

The program constructs two permutations of the 23 columns and checks their induced linear actions on all 2,048 labels. For each triple it finds a group element carrying the first triple to it. For each of these elements and each generator it composes with the inverse transport of the resulting triple. These products fix the first triple and generate its stabilizer, since multiplying by any generator can be factored into transport and such a product. The group order obtained is 1,771 × 5,760.

For a sorted triple set, the program tries all ordered choices of the first two preimages and all actions of the two-point stabilizer. It discards the set if a smaller image exists and counts the ties to compute the orbit size. A lexicographically minimal set has minimal prefixes, so the same test prunes prefixes. For each size through five, the sum of orbit sizes is checked against the corresponding binomial coefficient. The five-triple case has 14,219,945 representatives covering 144,363,440,795,574 sets.

### Choosing the pairs

With *t* fixed triples, the pair budget is *p* = 18 − *t*. Eliminate each chosen pair using its defining equation on two outputs, giving one pivot per pair. Write each triple as the sum of its three formal outputs plus a separate variable. The output coefficients in any remaining equation form a word of the cyclic code. Its low 12 bits suffice because the twelve generator shifts have distinct lowest bits. The remaining rank target is *q* = 12 + *t*.

Rows needing no pairs give a fixed rank *b*. A row needing one pair belongs to a vertex of a graph on the 253 possible pairs. A row needing two pairs belongs to the corresponding edge. Three-pair rows vanish after elimination because a dependency on at most six outputs is trivial. For a set *S* of vertices take all its vertex and internal edge rows along with the fixed rows. Write *r(S)* for the rank and call *r(S) − b − |S|* its surplus. A successful set has surplus at least *q − b − p*.

1. Within any successful set choose a subset *U* of smallest size among those maximizing surplus. Removing any nonempty subset of *U* strictly lowers surplus. In particular every vertex must carry at least two incident rows including its own rows, after reduction by the fixed rows. Each component makes a strictly positive contribution to surplus even when added last. With no edges between components, its marginal rank gain can only increase when added earlier.
2. The program enumerates connected sets meeting those necessary conditions, starting at their least vertex. At each step it appends newly discovered neighbors and keeps skipped alternatives unavailable until backtracking. It combines disjoint candidates in a fixed order. A knapsack bound on the remaining gain ignores intersections and rank dependencies. These relaxations can increase the work but cannot exclude the components of *U*.
3. At sufficient surplus it tries to complete the selection. If all rows available by adding one vertex at a time together span the required space, greedily take vertices with positive rank gain. The surplus threshold guarantees sufficient budget. Otherwise select a missing coordinate after reduction by that span. Any completion must include an edge between two remaining vertices contributing to that coordinate. Branch over connected additions containing such an edge.
4. For completeness, consider the components left after removing *U* from the successful set. Each has nonpositive marginal surplus over *U* by maximality. It still has nonpositive marginal surplus when other such components have already been added. Thus adding a whole component containing the required edge cannot take surplus below that of the successful set. This gives a surviving branch through the completion step.
