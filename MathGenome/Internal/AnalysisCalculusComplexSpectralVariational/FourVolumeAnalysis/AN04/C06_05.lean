import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C06_05
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.FiniteOrderOmittedValue
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.NonintegralOrderValues

namespace FourVolumeAnalysis.AN04.C06_05
open D12Complex.FiniteOrderOmittedValue

theorem omittedValue : Specs.FourVolumeAnalysis.AN04.C06_05.omittedValue := by
  intro f hnc hfin a ha
  obtain ⟨Q, hQ, he, _⟩ := finite_order_omitted_value f hnc hfin a ha
  refine ⟨Q, hQ, he, ?_⟩
  intro b hb
  let T : ℂ := 2 * Real.pi * Complex.I
  have hT : T ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hs (n : ℤ) : ∃ z : ℂ, Q.eval z = Complex.log (b - a) + n * T :=
    polynomial_surjective Q hQ _
  choose z hz using hs
  have hinj : Function.Injective z := by
    intro m n h
    have e := (hz m).symm.trans ((congrArg Q.eval h).trans (hz n))
    exact Int.cast_injective (mul_right_cancel₀ hT (add_left_cancel e))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  change f.toFun (z n) = b
  rw [he, hz, Complex.exp_add, Complex.exp_log (sub_ne_zero.mpr hb),
    show Complex.exp (n * T) = 1 from Complex.exp_int_mul_two_pi_mul_I n,
    mul_one, add_sub_cancel]

theorem nonintegralOrder : Specs.FourVolumeAnalysis.AN04.C06_05.nonintegralOrder :=
  D12Complex.NonintegralOrderValues.nonintegral_order_infinite_preimages

end FourVolumeAnalysis.AN04.C06_05
