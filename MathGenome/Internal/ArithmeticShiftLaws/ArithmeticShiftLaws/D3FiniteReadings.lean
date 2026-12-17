import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D3FiniteReadings
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.FiniteReadings

namespace ArithmeticShiftLaws.D3FiniteReadings

open MeasureTheory
open DAffineDataSpec (testField reference)
open ComplexShiftLimits.Companion

/-- Bounded real observables in the projected test field have finite affine approximations
under every positive prefix. -/
theorem finiteReadings : D3FiniteReadingsSpec.finiteReadingsStatement := by
  intro k v A V B ε hV hbound hε
  let V₀ := fun y => max (-1) (min 1 (V y))
  have hm : Measurable[testField A] V₀ :=
    measurable_const.max (measurable_const.min hV)
  have hb (y) : |V₀ y| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  have hEq : V =ᵐ[reference A] V₀ := by
    filter_upwards [hbound] with y hy
    obtain ⟨hlo, hhi⟩ := abs_le.mp hy
    simp [V₀, min_eq_right hhi, max_eq_right hlo]
  have hac : A.prefixModel.M B ≪ reference A := by
    rw [(OrdinaryV89.AffineReference.prefix_density A B).2.2.1]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨q₀, r, a, b, W, F, hW, hF, hf, hfb, herr⟩ :=
    FiniteReadings.finiteReadings A V₀ B ε hm hb hε
  refine ⟨q₀, r, a, b, W, F, hW, hF, hf, hfb, ?_⟩
  dsimp only
  refine lt_of_eq_of_lt (integral_congr_ae ?_) herr
  filter_upwards [hac.ae_le hEq] with y hy
  rw [hy]

end ArithmeticShiftLaws.D3FiniteReadings
