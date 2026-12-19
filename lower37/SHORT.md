# The 37-CNOT lower bound

**[Theorem `Bound.lower37`](Lower.lean).** Every valid circuit preparing the exact 23-qubit Golay logical zero uses at least 37 CNOTs. This holds at any depth with arbitrary interleaved single-qubit Cliffords in the [A50 model](https://openquantumproblems.com/p/A50).

The proof adds two ideas to the [bound of 36](../Bound/Lower.lean). A counting argument on vertex multiplicities limits how many small vertices can appear after contracting the zero-weight edges. Then **one cut inequality excludes all 43 remaining graph cases**, including the final one by splitting two trees at once. Lean verifies the reduction, the finite checks and the circuit theorem.

## Keeping track of omissions

Suppose 36 gates suffice. The [circuit reduction](../Bound/Network.lean) and [suppression of the 23 output leaves](../Bound/Contract.lean) give a cubic multigraph on 26 vertices with 39 edges. Edge weights $w$ count output attachments, lie in $\{0,1,2\}$ and sum to 23. We allow loops and parallel edges.

For a set of vertices write $I$ for the internal weight, $T$ for the weight touched and $c$ for the number of crossing edges. Any $h$ from $I$ to $T$ outputs can be selected at cost $c$. Take all internal attachments and an initial segment on each crossing edge. [Route](Route.lean) keeps several selections together through suppression so that individual omissions refer to the same outputs in the original circuit.

The [information bound](../Bound/Signal.lean) forces a nonzero Golay word on the selected outputs if $h>c$. If $h\ge c+2$, we can force a word in the even subcode, of weight at least eight. On at most ten outputs the nonzero word is unique. Indeed twice the size of the union of two distinct supports is the sum of the weights of the two words and their XOR, at least 21.

Suppose $c+2\le h\le10$. Removing the last selected attachment on any nonempty crossing segment preserves the forced word, since $h-1>c$. If weights are at most $m$, at least $(h-I)/m$ different positions can be omitted individually. The [omission bound](Omit.lean) is therefore
$$
8+(h-I)/m\le h. \tag{1}
$$
We also use [capacity](Cuts.lean), which gives $h\le c+2$ for $h\le10$. For eleven outputs, shifting one output alone costs at most one extra, so $c\ge7$.

## Small sets

For $k$ vertices, [localizing the earlier transfer inequality](Localized.lean) gives
$$
7I+15T\le21k+8c.
$$
An internal edge contributes $22w$. On a crossing edge the outgoing transfer is at most $8-4w$, and the selected endpoint already pays $11w$. Together these give the coefficient 15.

**[Small-cut lemma](Small.lean).** For $k\le6$, $T-c\le1$. For $k\le3$, $T-c\le0$.

For a connected set $c\le k+2$. If $c\le5$, the estimate gives $22I\le166$, hence $I\le7$. Selecting up to six outputs costs at least their number, and seven cost at least six, so $T\le c$. Otherwise $6\le c\le8$. If $T\ge c+2$, the estimate gives $7(I+c)\le96$, hence $I+c\le13$ and $I\le c+2$. But (1) with $h=c+2$ and $m=2$ gives $I+c\ge14$. This proves both bounds. Across disconnected components the deficits add, and at most one component has four or more vertices.

## Counting small vertices

Let $m_x$ be nonnegative integer multiplicities, $|m|=\sum_x m_x$, and set
$$
F(m)=\sum_{xy}\left(w_{xy}\max(m_x,m_y)+2\min(m_x,m_y)\right)-3|m|.
$$
On an indicator this equals $T-c$. In general it is the sum of those deficits over the layers $\{x:m_x\ge i\}$ for $i\ge1$. Thus $F\le0$ for $|m|\le3$ and $F\le1$ for $|m|\le6$. This replaces the need to enumerate walks.

On an edge $xy$ of weight $w$, the message toward $x$ at budget $j$ is
$$
q_j=\max_{|m|\le j}\{F(m)+(2-w)[m_y>m_x]\}.
$$
The entries start at zero, are nondecreasing and satisfy $q_3+w\le2$ and $q_5+w\le3$. There are 64 records $(w,q_1,\ldots,q_5)$.

Write $(p*q)_j=\max_{a+b=j}(p_a+q_b)$. If $p,q,r$ are incoming records and $d$ is the sum of the three weights, [Layers](Layers.lean) proves
$$
d+(p*q*r)_2\le3,\qquad d+(p*q*r)_5\le4.
$$
Add the maximizing multiplicities and one copy of $x$. The new copy contributes $d-3$. The remaining edge term $(2-w)\min(m_x,m_y)$ is superadditive and gains an extra $2-w$ if the corresponding neighbor had a strict surplus in its own maximizer. This works for parallel edges. A loop never earns the strict-surplus bonus.

Reserving the first port instead gives the lower bound $\max(0,d-w-1+(q*r)_{j-1})$ on its outgoing message. The [price](ChargeTable.lean) is [monotone](Prices.lean), so this lower bound suffices. For the 28,418 admissible unordered triples the kernel checks
$$
16d+9b+12a+\sum\text{incoming prices}
\le30+\sum\text{outgoing prices},
$$
where $b$ counts ends of weight two and $a$ indicates three positive weights. [Summing](Density.lean) cancels prices. With $B$ double edges and $A$ vertices having three positive weights we get
$$
18B+12A\le30\cdot26-16\cdot46=44,\qquad 3B+2A\le7.
$$

## Ten groups

[Subdivide](Expand.lean) each double edge once. The 23 unit edges now have independent output choices. Of $26+B$ vertices, $B$ are new degree-two vertices. There are $16+B$ zero edges. Each tree component of zero edges contributes one to vertices minus zero edges. Each cyclic component contributes at most zero. [Keep nine tree components separate](Blocks.lean) and group everything else into a tenth block.

A tree of $k$ original vertices has $k+2$ unit-edge ends. A subdivision vertex is a singleton of degree two. The grouped block contains a tree and has at least its degree. Thus the ten degrees sum to 46, are at least two, and satisfy $3n_2+2n_3\le7$, where $n_i$ counts groups of degree $i$.

At degree at least four, each of the nine trees has [two distinct leaves](Offers.lean), each carrying two unit-edge ends. Select some whole groups and optionally one leaf from each of up to two other trees. Put $k$ equal to the number of such leaves and $v$ equal to the degree sum of the whole groups plus $3k$. Write $e$ for the number of internal unit edges. Then the cut costs $c=v-2e$ and touches $T=e+c-k$ outputs.

For $v\le23$ the [cut test](Link.lean) gives
$$
k=0,\ e\ge1\ \Longrightarrow\ v\ge8,\qquad
e\ge k+2\ \Longrightarrow\ v\ge 2e+9.
$$
Indeed $v<8$ with $k=0$ and $e\ge1$ would give $c<T\le6$. For the second implication suppose $c\le8$. If $e\le7$, take $h=\max(e,c+2)\le10$ and apply (1) with $m=1$, forcing $e\ge8$. If $8\le e\le10$, capacity requires $c\ge6$ and $v\le23$ gives $c\le7$. Then $T\ge10$, so selecting ten forces $c\ge8$. If $e=11$, then $c\le1$, also impossible. Lower bounds on $e$ suffice for both tests.

## The final case

The [enumeration](certificate.py) considers 205 sorted degree sequences. It orders interchangeable vertices using [a proved relabeling rule](Order.lean). The whole-group cuts leave 43 cases. In 42, at least two groups cannot supply two disjoint pairs passing the one-leaf cuts, although only one group can be exceptional.

The last graph has five rows, four columns and an extra vertex $z$. Every row meets every column once. Three rows also meet $z$. There are no other edges.

At least four rows are trees. No leaf pair can use $z$ and a column. Select that leaf, $z$, that column and a different row meeting $z$. This gives $v=16$, $k=1$, $e=4$, violating the test. So the four trees supply eight pairs among the four columns. There are only six possible column pairs. A repeated pair must come from different trees since each row meets each column once. Select those two leaves and both columns. Now $v=16$, $k=2$, $e=4$, again impossible.

## Verification

From the A50 project root run `./verify37.sh`. The [circuit theorem](Lower.lean) uses [the model reduction](Model.lean) and [the proof of impossibility](Certificate.lean). The [checker](Check.lean) verifies every branch in Lean, including branches discarded before a graph is complete. Python is optional. To reproduce the proof data independently run

```sh
mkdir -p .work
python3 -B lower37/certificate.py > .work/Certificate.lean
cmp lower37/Certificate.lean .work/Certificate.lean
```

The [earlier 26-vertex proof](README.md) is independent of the ten-group enumeration.
