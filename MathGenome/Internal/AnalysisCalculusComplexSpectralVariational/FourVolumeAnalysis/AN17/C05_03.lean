import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.Ekeland

namespace FourVolumeAnalysis.AN17

/-- Ekeland's variational principle (AN17-C05-03). -/
theorem ekeland {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    (Φ : M → ℝ) (hΦ : LowerSemicontinuous Φ) (hb : BddBelow (Set.range Φ))
    (ε : ℝ) (hε : 0 < ε) (x₀ : M) :
    ∃ z : M, Φ z ≤ Φ x₀ ∧ ∀ y : M, y ≠ z → Φ z - ε * dist y z < Φ y := by
  obtain ⟨z, hz, terminal⟩ := ExpandedFA.P1.exists_terminal_descent hΦ hb hε x₀
  refine ⟨z, (le_add_of_nonneg_right (mul_nonneg hε.le dist_nonneg)).trans hz, ?_⟩
  intro y hy
  exact sub_lt_iff_lt_add.mpr (lt_of_not_ge fun h => hy (terminal y h))

end FourVolumeAnalysis.AN17
