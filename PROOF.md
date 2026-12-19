# Guide to the A50 proof

The [paper](output/pdf/A50.pdf) has two main claims. The [catalogue](https://openquantumproblems.com/p/A50) asks whether five layers can suffice with 44 CNOTs and whether any depth can suffice with 42. The first answer is **yes**. The second question remains open. The lower bound of 36 applies to both questions.

| Claim | Statement to inspect first | Quantifiers |
|---|---|---|
| Theorem 1 | [`A50.Five.witness`](A50.lean#L157) and [`A50.five_layers`](A50.lean#L174) | A specified circuit with exactly five valid layers and 44 CNOTs prepares the exact target. |
| Theorem 2 | [`A50.count_lower`](A50.lean#L247) and [`Bound.lower`](Bound/Lower.lean#L82) | For every circuit, validity and the target ray imply that the sum of the layer widths is at least 36. There is no depth limit or hypothesis about the location of Hadamards. |
| Combined result | [`A50.bounds`](A50.lean#L255) | At every depth below five, no budget works. At five, 44 works. At every larger depth, 43 works. Every feasible budget is at least 36. |

## Model and interpretation

Read [`Golay.Circuit` and its gate semantics](Proof/Core.lean#L15), [`Golay.exactRay`](Proof/Core.lean#L57) and [`A50.Achievable`](A50.lean#L22) together. The two natural numbers in `Achievable D b` are upper limits. `countCX` sums the lengths of the actual gate lists. `Layer.valid` puts every endpoint, control or target, into a single list and requires no repetitions. The 23 wires start at zero. A pair is ordered as control, target. Local lists are allowed initially and after each matching, including the last. No other operations or wires occur.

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
| 7 | Transfer table, inequality (5) and the final bound | [`transfer`](Bound/Charge.lean#L10), [`table`](Bound/Charge.lean#L44), [`local_charge`](Bound/Charge.lean#L123), [`sharp_density`](Bound/Charge.lean#L155), [`sharp_compress`](Bound/Charge.lean#L188), [`size_bound`](Bound/Lower.lean#L18) |
| 8 | Matching the earlier six-layer count | [`Six.witness`](A50.lean#L213), [OpenQASM](circuits/golay_43cx_d6.qasm) |
| 8 | Finite local representatives and exact criterion for optimality | [`transition`](Finite/Local.lean#L151), [`normalize`](Finite/Blocks.lean#L100), [`pack`](Finite/Plan.lean#L39), [`finite_search`](A50.lean#L270), [`records_iff`](A50.lean#L306) |
| 8 | Deletions with local Cliffords at the two ends only | [`Prune.minimal`](Bound/Prune.lean#L216), [`Five.no_deletion`](A50.lean#L168), [`Six.no_deletion`](A50.lean#L224) |
| 9 | Reproducibility and provenance | [Audit](Audit.lean), [script](verify.sh), [saved output](output/verification.txt), [source notice](Proof/NOTICE.md) |

## Where 36 enters

For a used vertex, `ports` lists three edge ends with multiplicity. The load is the sum of their weights. A port's gain is the load at its other end minus the edge weight. `High g x p` tests the **far end** of the port from $x$. It supplies the bit $k$ in the table. The local bit $h$ is determined by the other two gains at $x$. Reversing the edge exchanges those bits as well as the two loads.

The two restrictions on page 6 give `permitted` in all three cyclic orders. The kernel evaluates `Bound.table` on bounded integers and booleans. Summing (5) counts both directions of each edge, so the transfers cancel and $11W\le 7E$. The induction in `sharp_compress` includes the leaves still to be suppressed. At the original graph its inequality reads $11(0+23)+14\cdot23\le 7(3m-23)$. This is exactly $253\le 7(3m-69)$ from the paper. At $m=35$ the right side is 252.

## Reproducing the checks

* `python3 check_paper.py` runs without Lean or third-party packages. It reads the gate and mask literals in [A50.tex](A50.tex) and invokes [check.py](check.py). It independently checks code distances, all 253 weight-seven supports, both circuits, and the local arithmetic. For deletions, it enumerates nonzero codewords inside possible supports instead of using Lean’s certificates.
* `./verify.sh` builds the project, typechecks [Audit.lean](Audit.lean), checks 44 axiom reports and replays all 34 library modules. It then runs `python3 check_paper.py --lean`. The latter checks every tagged name in the paper, typechecks explicit versions of the main statements, compares the gate and mask literals to Lean values, and checks all 192 entries of the transfer function against the independent Python function.
* `uv run render.py --check` uses Tectonic to rebuild the PDF. The PDF is a presentation of the proof. The proof depends on neither the renderer nor the exploratory searches.

The two negative search statements on page 8 remain unproved. The restricted label search in [`A50.auxiliary_limit`](A50.lean#L28) only concerns Hadamards followed by CNOTs. It contributes no premise to either main result.
