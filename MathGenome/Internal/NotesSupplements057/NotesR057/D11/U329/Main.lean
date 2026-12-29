import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U329.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D11.U329.Edges

/-! R057-D11-329. The two horizontal edges share a single square cover. -/
open Set Metric D11.Ch03 D11.Ch22.ContentNotMeasure
open scoped ENNReal

namespace NotesR057.D11.U329

theorem edge_counterexample : Specs.NotesR057.D11.U329.edge_counterexample_statement := by
  have sub : edge 0 ∪ edge 1 ⊆ closedBox (0 : Fin 2 → ℝ) 1 :=
    union_subset (edge_subset_square 0 ⟨le_rfl, zero_le_one⟩)
      (edge_subset_square 1 ⟨zero_le_one, le_rfl⟩)
  have bound : unrestrictedContent 1 (edge 0 ∪ edge 1) ≤ ENNReal.ofReal (Real.sqrt 2) := by
    refine (unrestrictedContent_le_diameter 1 _).trans ?_
    rw [NNReal.coe_one, ENNReal.rpow_one, ← square_diameter]
    exact ediam_mono sub
  have strict : ENNReal.ofReal (Real.sqrt 2) < 2 := by
    have h : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr h
  have total : 2 = unrestrictedContent 1 (edge 0) + unrestrictedContent 1 (edge 1) := by
    rw [content_edge, content_edge, one_add_one_eq_two]
  exact ⟨compact_edge 0, compact_edge 1, disjoint_edges, content_edge 0, content_edge 1,
    bound, strict, total, (bound.trans_lt strict).trans_eq total⟩

theorem not_additive : Specs.NotesR057.D11.U329.not_additive_statement := by
  intro hadd
  obtain ⟨h₀, h₁, hd, _, _, _, _, _, hlt⟩ := edge_counterexample
  exact hlt.ne (hadd _ _ h₀ h₁ hd)

end NotesR057.D11.U329
