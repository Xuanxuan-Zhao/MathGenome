import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.PositiveForm
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSparse

namespace ShiftLimits.Analytic.PositiveForm

private theorem heightExponent_eq :
    OrdinaryV89.thetaCircle = (4 : ℝ) / 100000000 := by
  unfold OrdinaryV89.thetaCircle OrdinaryV89.rho0
  ring

/-- The sparse prime-power positive form, with constants uniform in the list. -/
theorem positive_form_bound : Spec.positiveFormBound := by
  obtain ⟨C, P₀, hC, hP₀, hform⟩ := OrdinaryV89.SexticPositiveForm.positive_form_bound
  refine ⟨C, P₀, hC, hP₀, ?_⟩
  intro P hP q J _ V χ t ht hsep hlog hJ d
  cases J with
  | zero =>
    simp
  | succ J =>
    have hV : 0 ≤ V := (abs_nonneg _).trans (ht 0)
    rw [← heightExponent_eq] at hlog hJ
    have hsparse : OrdinaryV89.SparseTwistList P q (J + 1) V := ⟨hlog, hJ⟩
    exact hform P hP V χ t ⟨hV, ht, hsep⟩ hsparse d

/-- The direct estimate obtained by restricting the positive form to the prime
band and applying finite duality, as in Appendix B. -/
theorem sparse_mean_square : Spec.sparseMeanSquare := by
  obtain ⟨C, P₀, hC, hP₀, hmean⟩ := OrdinaryV89.SexticSparse.sparse_mean_square
  refine ⟨C, P₀, hC, hP₀, ?_⟩
  intro P hP q J _ V χ t ht hsep hlog hJ left right c primes hc
  cases J with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      mul_nonneg hC.le (Real.sqrt_nonneg (Real.log P))
  | succ J =>
    have hV : 0 ≤ V := (abs_nonneg _).trans (ht 0)
    rw [← heightExponent_eq] at hlog hJ
    have hsparse : OrdinaryV89.SparseTwistList P q (J + 1) V := ⟨hlog, hJ⟩
    exact hmean P hP V χ t ⟨hV, ht, hsep⟩ hsparse left right c hc

end ShiftLimits.Analytic.PositiveForm
