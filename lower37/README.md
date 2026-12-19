# Why 36 CNOTs cannot prepare the Golay logical zero

The [shorter proof](SHORT.md) reduces the calculation to 43 graphs on ten vertices. This note gives the original proof on 26 vertices and explains the common circuit-to-graph reduction.

**Theorem (computer-assisted).** An exact preparation of the quantum Golay logical zero in the [A50 model](https://openquantumproblems.com/p/A50) requires at least **37 CNOTs**, at any depth. The circuit starts on 23 zero wires. Connectivity is unrestricted, and arbitrary single-qubit Cliffords are free throughout. There are no extra wires, measurements or postselection.

This note extends the [Lean proof of 36](../Bound/Lower.lean). The new ingredient is a constraint on **both sides of an eight-edge cut**. A cut of that size cannot isolate 11 terminals on one side and then, by moving a single terminal, isolate 11 on the other. This forces a hypothetical 36-gate circuit to have a cubic graph with unusually large balanced cuts. We enumerate the remaining graph shapes and exclude their terminal assignments by integer inequalities.

**Verification status.** Lean checks the original lower bound and the new [localized charge bounds and equality calculation](Localized.lean). The rest of this argument uses the mathematics below and a finite C++ computation. The [shorter argument](SHORT.md) has a complete [Lean theorem for 37](Lower.lean) and uses a different enumeration.

## 1. From the circuit to a weighted graph

Let $C$ be the binary code spanned by the 12 shifts of $1+x^2+x^4+x^5+x^6+x^{10}+x^{11}$. Put $D=C^\perp$. The target is the uniform positive superposition on $D$. Its unsigned Pauli stabilizers are exactly $(a,b)$ with $a\in D$ and $b\in C$, where $a$ gives the X bits and $b$ the Z bits. Indeed, translation must preserve $D$, and the phase must be constant on $D$.

The 12 rows have odd dot product with one another, including themselves. Thus the dot product of two words in $C$ equals the product of their weight parities. The even subcode is $D$ by dimension. In particular two odd words cannot have disjoint supports. The distances of $C,D$ are 7 and 8. [The driver](run.py) checks these facts directly on all 4,096 words.

By the existing bound we need only exclude exactly 36 gates. We use the following steps from the [original proof](../A50.tex).

1. [Build the graph](../Bound/Network.lean) with an edge at each CNOT. When a wire end reaches degree two, attach a fresh end by an edge. The old end now has degree three. The 23 outputs are distinct leaves, and every other used vertex has degree three. At 36 gates the graph has $3\cdot36-23=85$ edges.
2. [Suppress the leaves](../Bound/Contract.lean). Remove each output and its trivalent neighbor and join the two remaining incident edges. The new weight is one plus the sum of their weights. This records the number of outputs along the resulting edge. The [local constraints](../Bound/Core.lean) give weights $0,1,2$ and incident weight sum at most three at every vertex. Loops count twice in the incident sum. We obtain a cubic multigraph $G$ with **39 edges, 26 vertices and total weight 23**. We always discard unused vertices.
3. For a vertex set $S$, let $c(S)$ count edges leaving $S$, $I(S)$ be the weight of internal edges and $T(S)$ that of all edges touching $S$. Then $T(S)=23-I(\bar S)$. Every terminal count $h$ in the integer interval $[I(S),T(S)]$ is attainable by a cut of the original graph of size $c(S)$. To see this, expand each edge to its path of attachment vertices. This description follows inductively from suppression, since the two edges being joined are concatenated with the newly removed leaf's neighbor between them. An internal path contributes all its leaves. On a crossing path, take any initial segment from the selected end and put each leaf on its neighbor's side. Exactly one path edge crosses. The choices on different paths are independent, and the sets for successive counts can be chosen nested.

For any such set $A$ of $h$ terminals, write $C_A,D_A$ for the words supported in $A$. The [information bound](../Bound/Signal.lean) gives

$$
|C_A|\,|D_A|\ \ge\ 2^{h-c(S)}. \tag{1}
$$

Indeed, there are $2^{23}$ distinct unsigned stabilizers from the input Z products. Their restrictions outside $A$ have at most $2^{23+c(S)-h}$ possible values. Take differences from one member of a largest fiber. All these distinct differences are supported in $A$. This argument works for interleaved single-qubit Cliffords.

## 2. What small cuts can separate

Two distinct nonzero $C$ words together occupy at least 11 positions. Twice the union size is the sum of their two weights and the weight of their XOR, at least 21. For two nonzero distinct $D$ words the same argument gives at least 12 positions. Thus on at most ten positions there is at most one nonzero $C$ word. On at most eleven positions there is at most one nonzero $D$ word and at most two odd $C$ words, since the odd words form a coset of the even subcode when present.

Applying (1) on the smaller side gives the following table. Write $a=\min(h,23-h)$.

| $a$ | Maximum $\lvert C_A\rvert\,\lvert D_A\rvert$ on that side | Necessary cut size |
|---|---:|---:|
| 0 through 6 | 1 | $a$ |
| 7 | 2 | 6 |
| 8 | 4 | 6 |
| 9 | 4 | 7 |
| 10 | 4 | 8 |
| 11 | 8 | 8 |

Three consequences will be useful.

* A seven-terminal set at cost six must support a weight-seven word. An eight-terminal set at cost six must support a weight-eight even word. They cannot be nested, by uniqueness of the nonzero word on eight positions.
* A nine-terminal set at cost seven must support a weight-eight even word. Any eight-terminal subset attainable at cost seven must support that very word. Hence at most one of its terminals can be individually dropped at the same cost.
* **At cut size eight or less, $T(S)\le 11$ or $I(S)\ge 12$.** Otherwise there are nested sets of sizes 11 and 12 at the same cost. The smaller set and the complement of the larger one are disjoint 11-sets. Each must support an odd $C$ word, since without one the product in (1) is at most four. This contradicts the odd dot product.

## 3. Localizing the charge bound

We use the [charge calculation](../Bound/Charge.lean) from the proof of 36. Its hypotheses hold on this same graph. In [the original argument](../Bound/Lower.lean), the seven-terminal overlap condition holds before suppression, and the lemma `squeeze_rigid` preserves it at every suppression. This supplies the condition `Rigid g []` used by the new Lean lemmas.

Write $d(x)$ for total incident weight at $x$. The gain at $x$ along an edge of weight $w$ to $y$ is $d(y)-w$. The local inequality says that $11d(x)$ plus the incoming transfers is at most 21 plus the outgoing transfers. Summing over $S$ cancels the internal transfers. The sum of the loads counts internal weights twice and crossing weights once. Thus

$$
22I(S) + 11\sum_{e\in\partial S} w_e + \text{incoming} \le 21|S| + \text{outgoing},
$$

where both transfer totals refer only to the boundary $\partial S$. Each outgoing transfer is at most eight. Dropping the incoming transfers and the nonnegative boundary weight terms gives

$$
22 I(S)\le 21|S|+8c(S). \tag{2}
$$

If no crossing edge of weight zero has an endpoint of load three on the selected side, every outward transfer is at most five, so eight can be replaced by five. Both inequalities are checked in [Localized.lean](Localized.lean), including loops and multiple edges.

The graph is connected. Otherwise, the zero-cut case in the table forces all 23 attachments into a single component. Every cubic component has an even number of vertices, so this component has at most 24. Then (2) gives $506\le504$.

Here are the constraints used in [weights.cpp](weights.cpp). All are necessary. We need only use a subset of them in the calculation.

| Vertex count | Cut size $c$ | Constraint |
|---|---|---|
| at most 11 | at most 5 | $T\le c$ |
| at most 11 | 6 or 7 | $T\le c+2$ |
| at most 6 | 6 or 7 | $T\le c+1$ |
| at most 8 | 8 | $T\le11$ |
| 9 through 12 | 8 | $T\le11$ or $I\ge12$ |

For the first two rows, (2) gives $I\le13$. For $c\le5$ all counts from $c+1$ to 13 violate the table. For $c=6,7$ all counts from $c+3$ to 13 violate it. The interval of attainable counts gives the result. For the last two rows use the disjunction in Section 2 and, when $|S|\le8$, the bound $I\le10$ from (2).

For the third row with $c=6$, (2) gives $I\le7$, and nested counts seven and eight are impossible. With $c=7$, cubicity forces $|S|$ odd, hence at most five. There are at most four internal edges. At most two can have weight two, since the load bound makes such edges a matching. Hence $I\le6$. If $T=9$, at least three attachments lie on crossing edges. Their weights are at most two, so on at least two distinct crossing paths one can drop the last attachment while keeping the cut size. This contradicts the nine-terminal consequence of (1).

## 4. Every bisection crosses at least nine edges

Suppose two sets of 13 vertices have boundary size $c\le7$. By parity $c$ is odd. Equation (2) gives $I\le14$ on both sides. Thus the interval of choices runs within 9 through 14. The table rules out $c\le5$, and at $c=7$ it rules out 10 through 13. Relabel the two sides $A,B$ so that $I(A)=14$ and $T(B)=9$.

Move one boundary vertex $x$ of $A$ to $B$. If it has at least two crossing edges or has a loop, the cut drops to at most six, while the new touched weight lies between 9 and 12, impossible. Every boundary vertex of $A$ therefore has one crossing edge and two non-loop edges within $A$. If its crossing edge has weight zero and its load is three, moving it makes a cut of eight touching 12 terminals on the enlarged side. The two formerly internal edges at $x$ now cross and carry three attachments, so the internal weight there is at most nine. This violates the eight-edge disjunction.

We may therefore use the improved version of (2). It is tight since

$$
22\cdot14=21\cdot13+5\cdot7.
$$

Every crossing weight is zero, every outgoing transfer is five and every selected vertex has equality in its local inequality. The two internal edges at each boundary vertex must both have weight one. Indeed, sending five requires load two with another port of gain at least two. If the two weights were zero and two, the other zero-weight port would go to a vertex of load exactly two, by the adjacent load inequality. The transfers in both directions on that port and on the weight-two port would be zero. The local inequality would then be strict. The finite implication is also checked by `Bound.Localized.tight_five`.

No two boundary vertices in $A$ can be adjacent. Moving both to $B$ would give a cut of at most seven touching 11 or 12 terminals. Thus seven boundary vertices have neighbors among only six interior vertices. Choose two boundary vertices sharing an interior neighbor. Move all three to $B$. If there are just two edges within the triple, the new cut has size eight, internal weight $9+2=11$ and touched weight at least 13. If there are three edges, the cut is at most six and the touched weight is 13. Both cases contradict Section 2. This proves the bisection assertion.

## 5. Reducing the graph enumeration

Define the excess $e(S)$ of a nonempty vertex set as its number of internal edges minus $|S|$. Then $c(S)=|S|-2e(S)$. Any proper set can be enlarged by one vertex without decreasing its excess, by connectivity. Section 4 implies that every set of size at most 13 has excess at most two.

We use a short counting argument several times. Suppose a set of $x$ vertices has boundary $b$ and adjoining up to three vertices cannot increase its excess. Each crossing edge must lead to a distinct new vertex. These vertices are independent, and the other two edges at each lead to $2b$ further distinct new vertices. Any failure creates an extra edge on a branch or a meeting of branches, giving an increase in excess with at most three additions. Thus $x+3b\le26$. If up to four additions cannot increase the excess, the second group is also independent. Its remaining $4b$ edge ends must go to vertices outside both groups and the original set. Hence $4b\le3(26-x-3b)$. The argument counts loops and parallel edges as extra edges.

Let $s$ be the least size of a set of excess at least two. We show $s\in\{11,12,13\}$.

* If $s\le10$, enlarge to ten vertices. The excess is two, the boundary is six and no three additions can raise the excess. But $10+3\cdot6>26$.
* If $s\ge14$, any set of excess at least one on at most ten vertices could be enlarged to ten with excess one and boundary eight. The same test gives $10+3\cdot8>26$. Thus no such set exists. A cycle on at most seven vertices could now be enlarged to seven with excess zero and boundary seven. This gives $7+3\cdot7>26$. So the girth would be at least eight. Starting from the ends of any edge and growing away from it through three levels would then give $2(1+2+4+8)=30$ distinct vertices. A repetition would give a cycle of length at most seven.

The following lower bounds on the size of a nonempty set with the indicated excess are used to prune the search.

| $s$ | Excess ≥ 0 | Excess ≥ 1 | Excess ≥ 2 | Excess ≥ 3 |
|---|---:|---:|---:|---:|
| 11 | 1 | 3 | 11 | 14 |
| 12 | 1 | 8 | 12 | 14 |
| 13 | 6 | 10 | 13 | 14 |

For $s=11$, excess one on two vertices would use all six edge ends, contradicting connectivity. For $s=12$, a seven-vertex set of excess one would have $b=5$. Four additions cannot raise the excess, yet $20>3(26-7-15)$. For $s=13$, a nine-vertex set of excess one would have $b=7$, and $9+21>26$. A five-vertex set of excess zero would have $b=5$ with four additions unable to raise the excess, yet $20>3(26-5-15)$. Enlargement handles all smaller sizes.

### Enumerating the two sides

Take a smallest set $A$ of excess two and put $B=V(G)\setminus A$. In $A$ the internal degrees are two and three, since deleting a vertex of degree at most one would preserve excess at least two. There are four degree-three vertices. The boundary consists of $b=s-4$ edges. Each goes to a different vertex of $B$. For $s\le12$ a repeated endpoint would increase the excess with one more vertex. For $s=13$, $B$ itself has size 13 and excess two, so the same minimum-degree argument applies there.

Both sides can therefore be built by subdividing smaller cubic multigraphs. Neither has a component consisting only of degree-two vertices. Such a component is a cycle, and its deletion preserves excess. In $A$ this contradicts minimality. In $B$ the excess is $15-s$. For $s=13,12$ deleting a cycle contradicts the size bounds above. For $s=11$ the same holds after deleting a cycle of size at least two. If it is a lone loop, delete one other degree-two vertex too, leaving excess at least three on 13 vertices.

On the $B$ side with $s=11$, two adjacent degree-two vertices could be deleted to leave excess at least three on 13 vertices. With $s=12$, deleting three consecutive degree-two vertices would leave excess at least two on 11 vertices. These are the only extra limits on subdivision lengths.

| $s$ | Cubic vertices before subdivision in $A,B$ | Added vertices per side | Maximum added on one edge in $A,B$ |
|---|---|---:|---|
| 11 | 4, 8 | 7 | 7, 1 |
| 12 | 4, 6 | 8 | 8, 2 |
| 13 | 4, 4 | 9 | 9, 9 |

[halves.cpp](halves.cpp) recursively fills the three incidences at the first unfinished vertex, allowing loops and repeated neighbors. A loop consumes two incidences. It keeps one labeling under vertex permutations, then tries all allowed subdivision lengths summing to $b$. It sorts lengths on parallel edges and drops a list only when a symmetry yields a smaller one.

### Joining the sides

[join.cpp](join.cpp) checks each side against the size bounds and tries bijections between the degree-two vertices. It can reject a partial bijection as soon as the edges already fixed witness a violation. Here is how the program does this without listing every vertex subset of the joined graph.

For any $h$ matching edges already chosen, consider the subsets of $A$ containing all their left endpoints. For each index $i$, record the smallest such subset with excess at least $i-h$. Do the same on the right. A left entry at $i$ and right entry at $j$ give a union with excess at least $i+j-h$, since at least $h$ matching edges become internal. If $i+j=e+h$ and the two recorded sizes sum to less than the table entry for $e$, every completion fails. The arrays are obtained by enumerating subsets of each side and then relaxing required endpoints. Removing one required endpoint lowers the index by one for a fixed excess. Missing a rejection would merely leave another graph to check.

For $s=13$ the two side lists are identical, so side exchange reduces the work. After joining, the program skips disconnected graphs. To avoid repeated work, it numbers the vertices using color refinement and compares **all 78 adjacency entries** of the renumbered graphs. Different numberings of the same graph might survive. No two nonisomorphic graphs can have the same complete adjacency list.

| $s$ | Eligible side lists | Surviving matchings | Graphs passed to the weight check |
|---|---:|---:|---:|
| 11 | 1,155 × 1,313 | 1,217,395 | 155,112 |
| 12 | 544 × 1,577 | 1,674,652 | 12,818 |
| 13 | 30 × 30 | 0 | 0 |

## 6. Checking the weights

Each edge variable satisfies $0\le w_e\le2$. [weights.cpp](weights.cpp) grows connected sets and imposes the necessary inequalities from Section 3. For a set of $n$ vertices incident to $m$ distinct edges, the cut size is $2m-3n$, including for loops. The first pass uses cuts up to seven. The second adds the constraints for cuts of size eight. A disjunction can be split into its two branches. The checker also supports splitting on an integer weight, although this run used no such splits.

Every leaf of the calculation supplies an integer certificate. A floating-point routine proposes a nonnegative combination of valid inequalities. The program takes the proposed multipliers, scales and rounds them, then **recomputes** the sum using signed 64-bit integers. Write the resulting inequality as $\sum_e a_e w_e\le R$, and set $L=10^6$. Add copies of $w_e\le2$ for any deficient coefficient and use nonnegativity for any excess. The only numerical rejection criterion is

$$
R+2\sum_e\max(0,L-a_e)<23 L.
$$

This contradicts $\sum_e w_e=23$. There are at most 40 combined rows with multipliers at most $2\cdot10^{12}$, coefficients of magnitude at most one and right sides of magnitude at most 12. Even allowing all 39 coefficient corrections gives a magnitude below $8\cdot10^{15}$. Search failures, unresolved branches and malformed inputs stop the run. Floating-point comparisons alone never exclude a graph.

The [saved run](../output/lower37.txt) used 180,258 integer certificates on 167,930 graphs, including 12,328 splits on eight-edge cuts. Every graph was excluded. This rules out 36 gates and completes the computer-assisted proof of the lower bound of 37.

## Reproduction

From the repository root, run

```sh
python3 lower37/run.py
```

Use the repository's Lean toolchain, Python 3.9 or later and a C++17 compiler supporting GCC or Clang builtins. The driver uses the Python standard library and takes the compiler path from `CXX`, defaulting to `c++`. It verifies the Golay facts, builds `Bound.Charge`, checks the new Lean file, compiles the three programs into a temporary directory and regenerates all graphs. It checks the intermediate counts against a separate development run. Orderings and certificate counts can vary with the compiler. To repeat the original Lean audit and paper checks as well, run `./verify.sh`.

The new result covers arbitrary depth and interleaved single-qubit Cliffords. It uses neither the Hadamard-first scheduling search nor a restriction on the allowed CNOT pairs. The minimum count within the remaining interval is open.
