import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_COSINE_TRANSPORT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ArcsineLift
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_PERIODIC_JACKSON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C06_PERIODIC_INVERSE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace JointExpansions.AN13

theorem cosineEstimates : Expected.cosineEstimates := by
  intro r hr
  obtain ⟨A, hA, J⟩ := Periodic.periodicJackson r hr
  obtain ⟨B, hB, S⟩ := Periodic.periodicInverse.1 r hr
  have R := Periodic.periodicInverse.2 r hr
  refine ⟨A, B, hA, hB, ?_, ?_, ?_⟩
  · intro f
    simp only [realCosineErrorSup]
    exact ⟨fun n hn => (J n hn).2.1 _, fun n hn => (S n hn).1 _,
      fun α ha har => (R α ha har).1 _⟩
  · intro f
    simp only [complexCosineErrorSup]
    exact ⟨fun n hn => (J n hn).2.2 _, fun n hn => (S n hn).2.1 _,
      fun α ha har => (R α ha har).2.1 _⟩
  · intro p hp hfin
    constructor
    · intro f
      simp only [realCosineErrorLp]
      exact ⟨fun n hn => ((J n hn).1 p).1 _, fun n hn => ((S n hn).2.2 p).1 _,
        fun α ha har => ((R α ha har).2.2 p).1 _⟩
    · intro f
      simp only [complexCosineErrorLp]
      exact ⟨fun n hn => ((J n hn).1 p).2 _, fun n hn => ((S n hn).2.2 p).2 _,
        fun α ha har => ((R α ha har).2.2 p).2 _⟩

open Real in
theorem cosineStep (θ h : ℝ) :
    |cos (θ + h) - cos θ| ≤ |h| * sqrt (1 - cos θ ^ 2) + h ^ 2 / 2 := by
  have hc : |cos h - 1| ≤ h ^ 2 / 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one h))]
    linarith [one_sub_sq_div_two_le_cos (x := h)]
  rw [← sin_sq θ, sqrt_sq_eq_abs]
  calc
    _ = |sin h * sin θ - cos θ * (cos h - 1)| := by
      rw [cos_add, ← abs_neg (sin h * sin θ - _)]
      congr 1
      ring
    _ ≤ |sin h * sin θ| + |cos θ * (cos h - 1)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right abs_sin_le_abs (abs_nonneg _))
        ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)).trans hc)

theorem cosineTransport : Expected.cosineTransport :=
  ⟨realCosineErrorLp, complexCosineErrorLp, realCosineErrorSup, complexCosineErrorSup,
    cosineEstimates, cosineStep⟩

end JointExpansions.AN13
