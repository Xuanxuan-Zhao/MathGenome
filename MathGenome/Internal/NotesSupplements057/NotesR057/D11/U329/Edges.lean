import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U329.Edges
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-! R057-D11-329. Projection of arbitrary covers of horizontal segments. -/
open Set Metric MeasureTheory D11.Ch03 D11.Ch22.ContentNotMeasure
open scoped ENNReal

namespace NotesR057.D11.U329

def edge : ℝ → Set (Point 2) := Specs.NotesR057.D11.U329.edgeValue

theorem edge_subset_square (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
    edge b ⊆ closedBox (0 : Fin 2 → ℝ) 1 := by
  rintro _ ⟨x, hx, rfl⟩ i
  fin_cases i
  · exact hx
  · exact hb

private theorem horizontal_isometry (b : ℝ) :
    Isometry (fun x : ℝ => (WithLp.toLp 2 ![x, b] : Point 2)) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq (dist_nonneg (x := x) (y := y))]

theorem compact_edge (b : ℝ) : IsCompact (edge b) :=
  isCompact_Icc.image (horizontal_isometry b).continuous

theorem disjoint_edges : Disjoint (edge 0) (edge 1) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
  exact one_ne_zero (congrArg (fun p : Point 2 => p 1) h : (1 : ℝ) = 0)

private theorem projection_cost (S : Set (Point 2)) :
    volume ((fun p : Point 2 => p 0) '' S) ≤ ⨆ _ : S.Nonempty, ediam S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  refine (Real.volume_le_diam _).trans (le_iSup_of_le h ?_)
  apply ediam_image_le_iff.mpr
  intro x hx y hy
  exact (PiLp.edist_apply_le x y 0).trans (edist_le_ediam_of_mem hx hy)

theorem content_edge (b : ℝ) : unrestrictedContent 1 (edge b) = 1 := by
  apply le_antisymm
  · refine (unrestrictedContent_le_diameter 1 _).trans ?_
    unfold edge Specs.NotesR057.D11.U329.edgeValue
    rw [NNReal.coe_one, ENNReal.rpow_one, (horizontal_isometry b).ediam_image]
    simp
  · unfold unrestrictedContent Specs.D11.Ch22.ContentNotMeasure.unrestrictedContentValue
    simp only [NNReal.coe_one, ENNReal.rpow_one]
    refine le_iInf fun U => le_iInf fun hU => ?_
    let V := fun n => (fun p : Point 2 => p 0) '' U n
    have hV : Icc (0 : ℝ) 1 ⊆ ⋃ n, V n := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hU (show WithLp.toLp 2 ![x, b] ∈ edge b from
        ⟨x, hx, rfl⟩))
      exact mem_iUnion.mpr ⟨n, _, hn, rfl⟩
    calc
      1 = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
      _ ≤ volume (⋃ n, V n) := measure_mono hV
      _ ≤ ∑' n, volume (V n) := measure_iUnion_le V
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => projection_cost (U n)

end NotesR057.D11.U329
