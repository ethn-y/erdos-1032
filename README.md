# Erdős Problem 1032

**Sparse certificates for non-three-colorability and the minimum degree of critical graphs**

Ethan Yang

**Theorem.** For every $\varepsilon>0$, there exists $N_\varepsilon$ such that every edge-critical four-chromatic graph $G$ on $n\ge N_\varepsilon$ vertices satisfies $\delta(G)<\varepsilon n$.

That is, $\delta(G)=o(n)$ along every sequence of such graphs with order tending to infinity. Edge-criticality means that deleting any edge lowers the chromatic number from four to three. [Original problem](https://www.erdosproblems.com/1032)

**[Paper (PDF)](paper/Erdos-1032-Sparse-Coloring-Certificates.pdf) · [Lean formalization](Erdos1032.lean) · [Verification record](https://conjectures.io/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8)**

## Sparse certificates

**Sparse certificate theorem.** For each $\varepsilon>0$, every non-three-colorable graph $G$ on $n$ vertices with $\delta(G)\ge\varepsilon n$ has a non-three-colorable spanning subgraph $H$ with at most $C_\varepsilon n$ edges, where $C_\varepsilon$ depends only on $\varepsilon$.

If $G$ is edge-critical and $H$ omits an edge $e$, a three-coloring of $G-e$ would color $H$. Thus $H=G$, and the degree-sum formula gives $\delta(G)\le 2|E(G)|/n\le 2C_\varepsilon$. Together with $\delta(G)\ge\varepsilon n$, this bounds $n$ in terms of $\varepsilon$.

### The branching step

After singleton propagation, each uncolored vertex has a list of size two or three. The two-element lists give a 2-SAT instance. At a vertex with a three-element list, a color is *hard* if choosing it removes that color from at least $\lfloor d/2\rfloor$ neighbor lists, where $d$ is a lower bound on the minimum degree. Each such vertex has at most one other color, its *default*.

![Two default choices impose unit literals p and q. A path from p to ¬q blocks the joint choice, and every surviving branch reduces the potential by at least floor(d/2).](assets/default-obstruction.svg)

In the diagram, two default choices impose unit literals $p$ and $q$. The implication path from $p$ to $\neg q$ shows why they cannot both hold. Keeping the edges that impose the units and support the path rules out this joint choice.

For a partial coloring ρ, let <i>D</i><sub>ρ</sub>(<i>v</i>) be the set of colors still available at vertex <i>v</i>. An assigned vertex keeps only its assigned color. To measure progress, count the choices beyond the first at each vertex and add them up.

<p align="center"><i>r</i>(ρ) = ∑<sub>v</sub> max(0, |<i>D</i><sub>ρ</sub>(<i>v</i>)| − 1)</p>

This potential starts at $2n$. Each surviving branch uses a hard color and lowers the potential by at least $\lfloor d/2\rfloor$, where $d$ is the minimum degree. Since each node has at most nine children, the size of the tree is bounded in terms of $\varepsilon$ alone. Together the local certificates use $O_{\varepsilon}(n)$ edges.

## Formal verification

[`Erdos1032.target`](Erdos1032.lean#L1939) proves the negation of [`FullOldProblems.ErdosCriticalMinimumDegree`](Statement.lean#L20), the exact proposition used in the Conjectures.io task. The platform verified the submitted proof with the Lean kernel and Comparator on 24 October 2026 and approved the result on 26 October 2026. [Publicly archived submission](https://conjectures.io/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8/solution/download)

The standalone project uses the same Lean and Mathlib pins as the production run. With [Elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
lake exe cache get
lake build
```

The proof ends with `#print axioms Erdos1032.target`. The production report records the axiom closure `propext`, `Quot.sound`, and `Classical.choice`.
