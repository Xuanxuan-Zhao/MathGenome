import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_EXISTENCE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.RationalLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.CancelZeros

namespace JointExpansions.AN13

theorem rationalExistence {a b : ℝ} (hab : a < b) (m n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    ∃ r, Specs.JointExpansions.AN13.IsBest f (rationalClass a b m n) r := by
  obtain ⟨p, q, hp, hq, hne, h⟩ := rationalLimit hab m n f
  have hd : 0 ≤ Metric.infDist f (rationalClass a b m n) := Metric.infDist_nonneg
  obtain ⟨r, hr, _, herr⟩ :=
    cancelZeros hab hp hq hne (fun x => (h x).1) f hd (fun x => (h x).2)
  refine ⟨r, hr, le_antisymm ((ContinuousMap.norm_le (f - r) hd).mpr ?_) ?_⟩
  · intro x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    exact herr x
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hr

end JointExpansions.AN13
