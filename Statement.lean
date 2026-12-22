module

/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See licenses/Apache-2.0.txt.

The two definitions below are extracted from FullOldProblems.lean in the
Conjectures.io audit patch pinned by verifier commit
38533e8620a9da0cd66568d79b82e0041eef55e0.
-/
public import Mathlib

@[expose] public section

namespace FullOldProblems

/-- A four-chromatic graph is edge-critical if deleting any edge leaves
a graph of chromatic number three. -/
def FourChromaticCritical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.chromaticNumber = 4 ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber = 3

/-- Erdős's question, stated as the existence of arbitrarily large critical
graphs with a fixed positive lower bound on minimum degree divided by order. -/
def ErdosCriticalMinimumDegree : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ G : SimpleGraph (Fin n), FourChromaticCritical G ∧
      ∀ v : Fin n, ε * (n : ℝ) ≤ ((G.neighborSet v).ncard : ℝ)

end FullOldProblems
