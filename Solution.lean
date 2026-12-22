module

public import Erdos1032

/-!
# Erdős problem 1032 · minimum degree of a critical graph

An edge-critical graph here needs four colors, and every single-edge deletion
leaves a graph that needs three. The question asks whether the minimum degree
can stay above a fixed positive fraction of the order for arbitrarily large
graphs. This is the exact negative answer, with the degree written as the
cardinality of the neighbor set.

See [Erdős problem 1032](https://www.erdosproblems.com/1032) and Theorem 1.1
of Ethan Yang, *Sparse certificates for non-three-colorability and the
minimum degree of critical graphs*.
-/

@[expose] public section

namespace Erdos1032Palomar

/-- No fixed positive fraction bounds the minimum degree from below
on arbitrarily large edge-critical four-chromatic graphs. -/
theorem result :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ G : SimpleGraph (Fin n),
        (G.chromaticNumber = 4 ∧
          ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber = 3) ∧
        ∀ v : Fin n, c * (n : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := by
  exact Erdos1032.target

end Erdos1032Palomar
