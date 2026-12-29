import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_10

namespace FourVolumes.AN01

/-- AN01-D03-10. Uniform polynomial approximation on the closed unit interval. -/
theorem polynomialApproximationUnitInterval
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (η : ℝ) (hη : 0 < η) :
    ∃ q : Polynomial ℝ, (⨆ t : Set.Icc (0 : ℝ) 1, |q.eval t.val - g t|) < η := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap 0 1 g η hη
  rw [ContinuousMap.norm_eq_iSup_norm] at hq
  exact ⟨q, hq⟩

end FourVolumes.AN01
