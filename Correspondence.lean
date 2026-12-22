module

public import Solution

/-!
# Applying the proof to the current Formal Conjectures formulation

The statement in Formal Conjectures adds vertex criticality and requires
each edge deletion to lower the chromatic number. We can omit the vertex
condition. Deleting a single edge can save at most one color, since a
coloring of the smaller graph extends by giving one endpoint a fresh color.
This file only imports the proved solution and its dependencies.
-/

open Filter

namespace Erdos1032Palomar

private theorem after_deletion {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.chromaticNumber = 4) (e : Sym2 (Fin n))
    (h : (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber) :
    (G.deleteEdges {e}).chromaticNumber = 3 := by
  classical
  rw [hG] at h
  apply le_antisymm
  · exact Order.le_of_lt_add_one (by simpa using! h)
  · by_contra! hlt
    have htwo : (G.deleteEdges {e}).Colorable 2 := by
      apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
      exact Order.le_of_lt_add_one (by simpa using! hlt)
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨f⟩ := htwo
      let c : Fin n → Fin 3 := fun v => if v = x then Fin.last 2 else (f v).castSucc
      have hc : G.Colorable 3 := by
        refine ⟨SimpleGraph.Coloring.mk c ?_⟩
        intro a b hab
        by_cases ha : a = x
        · have hb : b ≠ x := by subst a; exact hab.ne.symm
          simpa only [c, ite_eq_left ha, ite_eq_right hb] using (Fin.castSucc_ne_last (f b)).symm
        by_cases hb : b = x
        · simpa only [c, ite_eq_right ha, ite_eq_left hb] using Fin.castSucc_ne_last (f a)
        have hd : (G.deleteEdges {s(x, y)}).Adj a b := by
          simp [SimpleGraph.deleteEdges_adj, hab, ha, hb]
        simp only [c, ite_eq_right ha, ite_eq_right hb]
        exact fun he => f.valid hd (Fin.castSucc_injective _ he)
      have hh := hc.chromaticNumber_le
      rw [hG] at hh
      norm_num at hh

open scoped Classical in
/-- The negative answer with strict edge deletion, minimum degree, and frequently
at infinity. Any additional vertex-criticality assumption only restricts witnesses. -/
public theorem no_frequent_witness :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), G.chromaticNumber = 4 ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber) ∧
        c * (n : ℝ) ≤ (G.minDegree : ℝ) := by
  rintro ⟨c, hc, h⟩
  apply result
  refine ⟨c, hc, ?_⟩
  intro N
  obtain ⟨n, hn, G, hG, he, hd⟩ := frequently_atTop.mp h N
  refine ⟨n, hn, G, ⟨hG, fun e hmem => after_deletion G hG e (he e hmem)⟩, ?_⟩
  intro v
  rw [SimpleGraph.ncard_neighborSet]
  exact hd.trans (by exact_mod_cast G.minDegree_le_degree v)

end Erdos1032Palomar

#print axioms Erdos1032Palomar.result
#print axioms Erdos1032Palomar.no_frequent_witness
