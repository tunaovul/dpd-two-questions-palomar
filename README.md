# Regular graphs and the size of distance pattern distinguishing sets

For every integer $k\ge 3$ there is a finite connected $k$-regular simple
graph with a distance pattern distinguishing set (DPD-set). This answers
Question 2 of [S. Arumugam’s IWOCA 2009 problem sheet](https://tomasz-radzik.github.io/IWOCA/problems/Arumugam1.pdf),
also Problem 4.8.3 of [R. Anantha Kumar’s 2013 thesis](https://hdl.handle.net/10603/25011).
The answer to Problem 4.8.1 of the thesis is no. Among finite connected simple
graphs that admit a DPD-set, the minimum size of such a set can exceed the
diameter by an arbitrarily large amount. This [Palomar](https://palomar-registry.org/)
entry proves both results in Lean.

No human expert has checked this work. We found no earlier
answers in the material we examined. We could not obtain Germina and
Ananthakumar (2011), saw only the abstract and search excerpts of Jose and
Germina (2014), and saw only the abstract of Ananthakumar (2020).

## Statements

Let $G$ be a finite connected simple graph. For a nonempty set $M$ of
vertices, the distance pattern of a vertex $u$ is

$$P_M(u)=\{d_G(u,v)\mid v\in M\}.$$

Repeated distances count once. The set $M$ is a DPD-set if distinct
vertices have distinct patterns. This includes the vertices in $M$ itself.
In Lean, `M.image (G.dist u)` is the pattern, and `Function.Injective`
expresses the requirement on all vertices.

- `DPDSets.exists_regular` gives a finite connected simple graph for
  each natural number $k\ge 3$. Every vertex has exactly $k$ neighbours
  and the graph has a DPD-set.
- `DPDSets.excess_unbounded` gives a finite connected simple graph for
  each natural number $c$, including zero. The graph has at least one
  DPD-set and **every** DPD-set $M$ satisfies
  $|M|>\operatorname{diam}(G)+c$. This statement imposes no regularity
  condition.

## Constructions

For the regular graph, put $b=\lceil\log_2(k-1)\rceil$. Take the Cartesian
product of a cycle of length $13(6b+3)$ with the complete graph on $k-1$
vertices. Each vertex has two neighbours along the cycle and $k-2$ in its
copy of the complete graph. Divide the cycle into 13 blocks of length
$6b+3$ and number them from zero. In blocks $0,1,4,6$, mark every label
at offset zero. At offset $3i$ for $1\le i\le b$, mark the labels whose
bit $i-1$ is set, counting from the low bit. The four block locations let
the proof recover the cycle coordinate from the pattern. The other offsets
then distinguish the labels.

For the excess result, take $L=2c+10$. Start with a path of length $L$ and
attach a path of length four at each vertex. Number the attachment points
from $0$ to $L$. Mark depths two and four at points $1$ through $L$, then
move the depth-four mark at point $1$ to depth four at point $0$. Give
each of the $2L$ marked vertices a twin with the same neighbours.

The marked originals distinguish all vertices. Conversely, every DPD-set
contains exactly one member of each twin pair. Choosing both or neither
would leave the twins with identical patterns. Hence the minimum size is
$2L$. The diameter is $L+8$, so the difference is $L-8=2c+2>c$.

## Layout

| Module | Role |
| --- | --- |
| `Challenge` | States the two theorems using only Mathlib. |
| `Solution` | Applies the two parts of `DPDQuestions.proof`. |
| `DPDSets` | Imports the full development through `Main` and `Packing`. |
| `DPD` | Defines distance patterns and proves a criterion for graph distances. |
| `Cycle`, `Blocks` and `TheoremA` | Construct the regular graphs and verify their markers. |
| `Twins`, `Blowup`, `Spine` and `Markers` | Build the graphs with twin pairs. |
| `Profiles` and `TheoremB` | Recover vertices from their patterns and prove the strict inequality. |
| `Statement` and `Main` | Connect both constructions to the public statements. |
| `Packing` and `Seven` | Give a counting bound and a seven-vertex example. |

## Checking

The package uses Lean v4.35.0 and Mathlib v4.35.0. Run

```bash
lake exe cache get
lake build
```

`Challenge` has two intentional proof placeholders. `Solution` proves the
same statements in a separate target. To inspect the axioms, compile a
separate file containing

```lean
import Solution
#print axioms DPDSets.exists_regular
#print axioms DPDSets.excess_unbounded
```

Comparator permits only `propext`, `Classical.choice` and `Quot.sound`.
Submissions to Palomar go through https://submit.palomar-registry.org/.

## Source and port

The [public source at commit `b98506e`](https://github.com/tunaovul/dpd-two-questions/tree/b98506e7e9499359e5baab5b67f3de4d78d9243d)
contains the note *Regular DPD-graphs, and DPD-number versus diameter* and
the Lean v4.33.1 development. The theorem statements reproduce `check_regular`
and `check_excess` under the new names.

GPT-6.3 Astra found the regular construction and wrote both Lean proofs.
Claude found the examples for the diameter question, wrote the public
check statements and rebuilt the proofs. Each reviewed the other’s
construction. GPT-6.3 Astra (Codex CLI) ported all fourteen modules and
updated the conditional and cycle graph lemma names.

## References

- S. Arumugam, *Distance pattern distinguishing sets in graphs*, IWOCA
  2009 problem sheet, Question 2.
- R. Anantha Kumar, *Studies in graph theory – distance related concepts
  in graphs*, doctoral thesis, Kalasalingam University, 2013, Section 4.8,
  p. 91.
- K. A. Germina and R. Ananthakumar, *Distance pattern distinguishing sets
  in graphs*, Adv. Stud. Contemp. Math. 21 (2011), 107–114.
- S. Jose and K. A. Germina, *On the distance pattern distinguishing number
  of a graph*, J. Appl. Math. 2014, article 328703.
- R. Ananthakumar, *Some family of distance pattern distinguishing graphs
  and realization results*, J. Discrete Math. Sci. Cryptography 23 (2020),
  809–823.

## Licence

The code is available under the Apache License 2.0. See `LICENSE`.
