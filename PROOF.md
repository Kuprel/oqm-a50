# Guide to the A50 proof

The [paper](output/pdf/A50.pdf) has two main claims. On 19 December 2026 the [catalogue](https://openquantumproblems.com/p/A50) asked whether five layers can suffice with 44 CNOTs and whether any depth can suffice with 42. The first answer is **yes**. The second question remains open. The lower bound of **37 CNOTs** holds at every depth.

| Claim | Statement to inspect first | Quantifiers |
|---|---|---|
| Theorem 1 | [`A50.Five.witness`](A50.lean#L157) and [`A50.five_layers`](A50.lean#L174) | A specified circuit with exactly five valid layers and 44 CNOTs prepares the exact target. |
| Theorem 2 | [`A50.count_lower`](A50.lean#L247) and [`Bound.lower37`](lower37/Lower.lean#L10) | For every circuit, validity and the target ray imply that the sum of the layer widths is at least 37. There is no depth limit or hypothesis about the location of Hadamards. |
| Combined result | [`A50.bounds`](A50.lean#L255) | At every depth below five, no budget works. At five, 44 works. At every larger depth, 43 works. Every feasible budget is at least 37. |

For the lower bound alone, run `./verify37.sh` from the project root. [Audit37.lean](Audit37.lean) checks the statement and reports its axioms. The [short argument](lower37/SHORT.md) covers pages 8–11, including the cut that eliminates the last graph.

## Model and interpretation

Read [`Golay.Circuit`](Proof/Core.lean#L44), [gate semantics](Proof/Core.lean#L15), [`Golay.exactRay`](Proof/Core.lean#L57) and [`A50.Achievable`](A50.lean#L22) together. The two natural numbers in `Achievable D b` are upper limits. `countCX` sums the lengths of the actual gate lists. `Layer.valid` puts every endpoint, control or target, into a single list and requires no repetitions. The 23 wires start at zero. A pair is ordered as control, target. Local lists are allowed initially and after each matching, including the last. No other operations or wires occur.

Each amplitude is a pair of integers representing its real and imaginary parts. The Hadamard uses sum and difference, with its common normalization omitted. After restoring all factors of $1/\sqrt{2}$, the circuit is unitary. Lean checks a single nonzero value on the prescribed support and zero off it. This is equality up to global phase for the normalized state. The standard identification of these formulas with complex gates and generation of the single-qubit Clifford group by H and S are the interpretation of this model. The project uses [Ye’s original definitions](Proof/NOTICE.md).

## Paper to Lean

| Page | Mathematical step | Source |
|---|---|---|
| 1 | Fixed cyclic coordinates, logical zero and exclusion of four layers | [`parity`, `dual`](Proof/Core.lean#L52), [`no_four`](Proof/Lemmas/Lower.lean#L75), [`minimum_depth`](A50.lean#L178) |
| 2 | All eleven H gates and 44 directed pairs, widths and matching | [`Five.plusWires` through `Five.witness`](A50.lean#L131), [OpenQASM](circuits/golay_44cx_d5.qasm) |
| 2 | Inverting the gates and reducing the twelve equations preserves the support | [`pivot_iff`](A50.lean#L55), [`pulled_iff`, `certified`](A50.lean#L108), [`hcx_ray`](Proof/Lemmas/Affine.lean#L123). The concrete row equality is [`Five.certificate`](A50.lean#L151). |
| 3 | Nonidentity Pauli products, distance and information across the cut | [`Strong`](Bound/Distance.lean#L6), [`eigen_target`](Proof/Lemmas/Exact.lean#L13), [`target_distance`](Proof/Lemmas/Lower.lean#L13), [`Enc`](Bound/Signal.lean#L65), [`Enc.gate`, `Enc.shift`](Bound/Signal.lean#L109) |
| 3 | Represent the circuit by a graph and constrain small cuts | [`represent`](Bound/Network.lean#L166), [`terminal_cut`](Bound/Distance.lean#L37), [`seven_cut`](Bound/Seven.lean#L53) |
| 4 | Preserve (1), lift a union and suppress each leaf | [`Safe`](Bound/Basic.lean#L85), [`Frame`](Bound/Reduce.lean#L7), [`shape`, `compressSafe`, `squeeze`](Bound/Contract.lean#L30), [`Rigid`, `liftRigid`](Bound/Seven.lean#L113) |
| 5 | Equations (2)–(4), including loops and parallel edges | [`balances`, `budget`](Bound/Core.lean#L79), [`two`, `three`](Bound/Density.lean#L21), [`local_bound`](Bound/Density.lean#L91), [`density`](Bound/Density.lean#L178). This gives the intermediate estimate of 35. |
| 6 | Two distinct seven-site supports cannot intersect in four sites | [`orth_constant`](Proof/Lemmas/Linear.lean#L58), [`minimal_zero`](Proof/Lemmas/Code.lean#L149), [`same_seven`](Bound/Seven.lean#L92) |
| 6 | Transfer this overlap condition to four-vertex sets | [`cross_count`](Bound/Overlap.lean#L10), [`common7`](Bound/Overlap.lean#L57), [`force_common`](Bound/Overlap.lean#L101). The last theorem gives inclusion, which is equality for two four-element sets. |
| 6–7 | Marked neighbors and the two forbidden configurations | [`High`](Bound/Stars.lean#L7), [`tight_four`](Bound/Paths.lean#L44), [`tight_path`](Bound/Paths.lean#L85), [`limit_one`](Bound/Paths.lean#L198), [`limit_two`](Bound/Paths.lean#L151) |
| 7 | Transfer table, inequality (5) and the intermediate bound of 36 | [`transfer`](Bound/Charge.lean#L10), [`table`](Bound/Charge.lean#L44), [`local_charge`](Bound/Charge.lean#L123), [`sharp_density`](Bound/Charge.lean#L155), [`sharp_compress`](Bound/Charge.lean#L188), [`size_bound`](Bound/Lower.lean#L81), [`lower`](Bound/Lower.lean#L88) |
| 8 | Keep track of the same outputs under different cuts and prove (6) | [`reduce`](lower37/Route.lean#L175), [`forced_dual` and `capacity`](lower37/Cuts.lean#L70), [`keep_eight`](lower37/Cuts.lean#L134), [`restrict`](lower37/Omit.lean#L116) |
| 8 | Localize the transfers in (7) and bound the deficit for sets of up to six vertices | [`weighted`](lower37/Localized.lean#L120), [`small_cut`](lower37/Small.lean#L120) |
| 9 | Sum the deficits over multiplicity layers, combine three arms for (8) and reserve one for (9) | [`layered`](lower37/Layers.lean#L42), [`combine`](lower37/Layers.lean#L77), [`loop_pay`](lower37/Layers.lean#L113), [`val_bound`, `star` and `send_bound`](lower37/Layers.lean#L163) |
| 10 | Verify (10) on the 64 records and sum to bound the number of groups of degree two or three | [`price`](lower37/ChargeTable.lean#L40), [`charge`](lower37/ChargeTable.lean#L214), [`monotone`](lower37/Prices.lean#L5), [`density`](lower37/Density.lean#L63) |
| 10 | Subdivide weight-two edges, form ten groups and find disjoint leaf pairs | [`expand`](lower37/Expand.lean#L106), [`circuit_unit`](lower37/Unit.lean#L20), [`decompose`](lower37/Blocks.lean#L173), [`findEnds`](lower37/Offers.lean#L39), [`create`](lower37/Board.lean#L45) |
| 11 | Apply (11), justify relabeling and build the finite model | [`inequality`](lower37/Link.lean#L100), [`arrange`](lower37/Order.lean#L30), [`model`](lower37/Model.lean#L100) |
| 11 | Check every branch and conclude Theorem 2 | [`sound`](lower37/Check.lean#L210), [`impossible`](lower37/Certificate.lean#L907), [`lower37`](lower37/Lower.lean#L10) |
| 12 | Matching the earlier six-layer count | [`Six.witness`](A50.lean#L213), [OpenQASM](circuits/golay_43cx_d6.qasm) |
| 12 | Finite local representatives and exact criterion for optimality | [`transition`](Finite/Local.lean#L151), [`normalize`](Finite/Blocks.lean#L100), [`pack`](Finite/Plan.lean#L39), [`finite_search`](A50.lean#L270), [`records_iff`](A50.lean#L306) |
| 12 | Deletions with local Cliffords at the two ends only | [`Prune.minimal`](Bound/Prune.lean#L216), [`Five.no_deletion`](A50.lean#L168), [`Six.no_deletion`](A50.lean#L224) |
| 13 | Reproducibility and provenance | [Audit](Audit.lean), [script](verify.sh), [saved output](output/verification.txt), [source notice](Proof/NOTICE.md) |

## Where 36 enters

For a used vertex, `ports` lists three edge ends with multiplicity. The load is the sum of their weights. A port's gain is the load at its other end minus the edge weight. `High g x p` tests the **far end** of the port from $x$. It supplies the bit $k$ in the table. The local bit $h$ is determined by the other two gains at $x$. Reversing the edge exchanges those bits as well as the two loads.

The two restrictions on page 6 give `permitted` in all three cyclic orders. The kernel evaluates `Bound.table` on bounded integers and booleans. Summing (5) counts both directions of each edge, so the transfers cancel and $11W\le 7E$. The induction in `sharp_compress` includes the leaves still to be suppressed. At the original graph its inequality reads $11(0+23)+14\cdot23\le 7(3m-23)$. This is exactly $253\le 7(3m-69)$ from the paper. At $m=35$ the right side is 252.

## How Lean excludes 36

[`circuit_unit`](lower37/Unit.lean#L20) combines the previous bound with an assumed budget of at most 36, forcing exactly 36. It gives a graph with 23 edges of weight one and all other edges of weight zero. The inequality $3n_2+2n_3\le7$ limits the ten group degrees. [`model`](lower37/Model.lean#L100) records the adjacency counts and the two pairs of ends available at each eligible tree. The model includes the test (11) for whole groups and for one or two extra leaves. In the checker, `inner` counts twice the number of internal unit edges seen from whole groups. It omits edges between selected leaves, so it gives a lower bound on $2e$, which suffices for (11).

The [independent enumeration](lower37/short.py) finds 205 sorted degree sequences, then 43 graph cases after whole-group cuts. One-leaf cuts exclude 42. In the last case at least four tree rows must supply eight pairs from four columns. There are only six distinct column pairs. Two leaves in different rows use the same pair, violating (11).

The formal proof does not assume those counts. The [generator](lower37/certificate.py) proposes a branching certificate with 54,531 leaves. [`Bound.Check.sound`](lower37/Check.lean#L210) proves that a successful check excludes every assignment in a branch. The kernel evaluates the [certificate](lower37/Certificate.lean) and [`Bound.lower37`](lower37/Lower.lean#L10) applies this exclusion directly to the circuit model.

## Reproducing the checks

* `python3 check_paper.py` runs without Lean or third-party packages. It reads the gate, mask and price literals in [A50.tex](A50.tex) and invokes [check.py](check.py). It independently checks code distances, all 253 weight-seven supports, both circuits, the local arithmetic including all 28,418 triples in (10), and the ten-group enumeration. For deletions, it enumerates nonzero codewords inside possible supports instead of using Lean’s certificates.
* `./verify.sh` builds the project, typechecks [Audit.lean](Audit.lean), checks 51 axiom reports and replays all 56 project modules. It then runs `python3 check_paper.py --lean`. The latter checks every tagged name in the paper, typechecks explicit versions of the main statements, compares the gate, mask and price literals to Lean values, and compares all 192 transfers and 64 prices with their Lean definitions.
* `uv run render.py --check` uses Tectonic to rebuild the PDF. The PDF is a presentation of the proof. The proof depends on neither the renderer nor the exploratory searches.

The two negative search statements on page 12 remain unproved. The restricted label search in [`A50.auxiliary_limit`](A50.lean#L28) only concerns Hadamards followed by CNOTs. It contributes no premise to either main result.
