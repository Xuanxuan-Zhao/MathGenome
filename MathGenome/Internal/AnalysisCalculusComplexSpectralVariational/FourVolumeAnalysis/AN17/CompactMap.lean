import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CompactMap

open scoped ENNReal

namespace FourVolumeAnalysis.AN17

universe u v

/-- Compactness on the specified domain D, including the whole image. -/
def CompactMap {D : Type u} {X : Type v} [TopologicalSpace D] [TopologicalSpace X]
    (T : D → X) : Prop :=
  Continuous T ∧ IsCompact (closure (Set.range T))

variable {X : Type u} [NormedAddCommGroup X]

/-- Joint compactness on the full closed cylinder. -/
def CompactHomotopy (U : Set X) (T : Set.Icc (0 : ℝ) 1 × ↥(closure U) → X) : Prop :=
  CompactMap T

/-- The infimum of the boundary residual norm over all times. -/
noncomputable def boundaryGap (U : Set X)
    (T : Set.Icc (0 : ℝ) 1 × ↥(closure U) → X) : ℝ≥0∞ :=
  ⨅ (t : Set.Icc (0 : ℝ) 1) (x : ↥(frontier U)),
    ‖x.val - T (t, ⟨x.val, frontier_subset_closure x.property⟩)‖ₑ

theorem boundaryGap_eq_top_of_frontier_empty {U : Set X} (h : frontier U = ∅)
    (T : Set.Icc (0 : ℝ) 1 × ↥(closure U) → X) : boundaryGap U T = ⊤ := by
  apply top_unique
  refine le_iInf fun _ => le_iInf fun x => ?_
  exact (Set.notMem_empty x.val (h ▸ x.property)).elim

end FourVolumeAnalysis.AN17
