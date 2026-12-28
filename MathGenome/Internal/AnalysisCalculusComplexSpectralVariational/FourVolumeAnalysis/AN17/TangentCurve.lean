import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.TangentCurve
import MathGenome.Internal.VariationalMethods.VariationalNotes.Ch06.EqualityChart

namespace FourVolumeAnalysis.AN17

/-- A regular equality admits a bounded right inverse to its derivative and
two-sided feasible curves realizing every velocity in the kernel. -/
theorem tangentCurve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {k : ℕ} {U : Set X} {G : X → EuclideanSpace ℝ (Fin k)} {u : X}
    (hU : IsOpen U) (hu : u ∈ U) (hG : ContDiffOn ℝ 1 G U) (hz : G u = 0)
    (hs : Function.Surjective (fderiv ℝ G u)) :
    ∃ R : EuclideanSpace ℝ (Fin k) →L[ℝ] X,
      (fderiv ℝ G u).comp R = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) ∧
      VariationalNotes.Ch06.EqualityChart.Specs.FeasibleCurves (fderiv ℝ G u) 1 U G u := by
  have hd := ((hG.contDiffAt (hU.mem_nhds hu)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨R, hR, _, _, curves⟩ :=
    VariationalNotes.Ch06.EqualityChart.finiteTargetEqualityChart X
      (EuclideanSpace ℝ (Fin k)) 1 le_rfl U hU G hG u hu hz (fderiv ℝ G u) hd hs
  exact ⟨R, hR, curves⟩

end FourVolumeAnalysis.AN17
