# Erdős Problem 1032

**Sparse certificates for non-three-colorability and the minimum degree of critical graphs**

Ethan Yang

**Theorem.** For every $\varepsilon>0$, there exists $N_\varepsilon$ such that every edge-critical four-chromatic graph $G$ on $n\ge N_\varepsilon$ vertices satisfies $\delta(G)<\varepsilon n$.

That is, $\delta(G)=o(n)$ along every sequence of such graphs with order tending to infinity. Edge-criticality means that deleting any edge lowers the chromatic number from four to three. [Original problem](https://www.erdosproblems.com/1032)

**[Paper (PDF)](paper/Erdos-1032-Sparse-Coloring-Certificates.pdf) · [Lean formalization](Erdos1032.lean) · [Verification records](https://ethnyang.vercel.app/#yenolab)**

## Sparse certificates

**Sparse certificate theorem.** For each $\varepsilon>0$, every non-three-colorable graph $G$ on $n$ vertices with $\delta(G)\ge\varepsilon n$ has a non-three-colorable spanning subgraph $H$ with at most $C_\varepsilon n$ edges, where $C_\varepsilon$ depends only on $\varepsilon$.

If $G$ is edge-critical and $H$ omits an edge $e$, a three-coloring of $G-e$ would color $H$. Thus $H=G$, and the degree-sum formula gives $\delta(G)\le 2|E(G)|/n\le 2C_\varepsilon$. Together with $\delta(G)\ge\varepsilon n$, this bounds $n$ in terms of $\varepsilon$.

### The branching step

After singleton propagation, each uncolored vertex has a list of size two or three. The two-element lists give a 2-SAT instance. At a vertex with a three-element list, a color is *hard* if choosing it removes that color from at least $\lfloor d/2\rfloor$ neighbor lists, where $d$ is a lower bound on the minimum degree. Each such vertex has at most one other color, its *default*.

![Two default choices impose unit literals p and q. A path from p to ¬q blocks the joint choice, and every surviving branch reduces the potential by at least floor(d/2).](assets/default-obstruction.svg)

In the illustrated case, two defaults impose unit literals $p$ and $q$ on a satisfiable two-list formula. An implication path from $p$ to $\neg q$ certifies their incompatibility. Retaining the edges that impose the units and support the path rules out the joint default. Each surviving branch uses a hard color and decreases the potential $r(\rho)=\sum_v\max\{|\operatorname{dom}_\rho(v)|-1,0\}$ by at least $\lfloor d/2\rfloor$. The potential starts at $2n$, and there are at most nine children per node. This gives a tree whose size is bounded in terms of $\varepsilon$, so the union of its local edge supports has $O_\varepsilon(n)$ edges.

## Formal verification

[`Erdos1032.target`](Erdos1032.lean) proves the negation of [`FullOldProblems.ErdosCriticalMinimumDegree`](Statement.lean), the exact proposition used in the Conjectures.io task. The platform verified the submitted proof with the Lean kernel and Comparator on 24 October 2026 and approved the result on 26 October 2026. [Saved verification records](https://ethnyang.vercel.app/#yenolab)

The standalone project uses the same Lean and Mathlib pins as the production run. With [Elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
lake exe cache get
lake build
lake build Challenge
```

The proof ends with `#print axioms Erdos1032.target`. The production report records the axiom closure `propext`, `Quot.sound`, and `Classical.choice`.

## How the statements fit together

[Challenge.lean](Challenge.lean) spells out the graph question using only Mathlib.
[Solution.lean](Solution.lean) proves that exact statement using the original theorem.
The deliberate placeholder in the challenge belongs to the comparison protocol.
The proof builds independently of it.

[Correspondence.lean](Correspondence.lean) checks the connection to the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1032.lean).
Deleting an edge can save at most one color, since one endpoint could always be
given a fresh color. Consequently a drop from four colors must be to three.
The file also checks the translation from minimum degree and arbitrarily large
orders to the pointwise degree bounds and quantifiers of the original proof.
The argument works even without the additional vertex-criticality condition.
