import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DilationOrbit
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Orbit

open Filter MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.Companion.DilationOrbit

open DilationOrbitSpec
open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineFieldsSpec (completedReference smoothScales)
open OrdinaryV89.AffineStrataSpec (weight)
open OrdinaryV89.AffineOrbitSpec (orbitAverage)


theorem referenceLaw : referenceLawStatement := ShiftLimits.Coding.Orbit.referenceLaw

theorem prefixDensity : prefixDensityStatement := ShiftLimits.Coding.Orbit.prefixDensity

theorem rawDilation : rawDilationStatement := ShiftLimits.Coding.Orbit.rawDilation

theorem partition : partitionStatement := ShiftLimits.Coding.Orbit.partition

theorem orbitBase : orbitBaseStatement := ShiftLimits.Coding.Orbit.orbitBase

theorem integral : integralStatement := ShiftLimits.Coding.Orbit.integral

private theorem weight_toReal {k : ℕ} {v : Factors k}
    (A : Model v) (x : PositiveRecord k) (a : ℕ+) :
    (weight A a x).toReal = exponentialWeight A x a :=
  ENNReal.toReal_ofReal (Real.exp_nonneg _)

private theorem weight_tsum_toReal {k : ℕ} {v : Factors k}
    (A : Model v) (J : Finset Nat.Primes) (x : PositiveRecord k) :
    (∑' a : smoothScales J, weight A a.val x).toReal =
      ∑' a : smoothScales J, exponentialWeight A x a.val := by
  rw [ENNReal.tsum_toReal_eq]
  · simp only [weight_toReal]
  · exact fun _ => ENNReal.ofReal_ne_top

theorem denominator : denominatorStatement := by
  intro k v A J x
  obtain ⟨hpos, hfin⟩ := ShiftLimits.Coding.Orbit.weightSum A J x
  refine ⟨?_, ?_⟩
  · simpa only [weight_toReal] using ENNReal.summable_toReal hfin.ne
  · rw [← weight_tsum_toReal]
    exact ENNReal.toReal_pos hpos.ne' hfin.ne

theorem orbitFormula : orbitFormulaStatement := by
  intro k v A J 𝕜 _ F hF hbound
  have hsum : ∀ᵐ y ∂completedReference A,
      Summable fun a : smoothScales J =>
        ‖(weight A a.val (OrdinaryV89.AffineStrataSpec.orbitBase A J y)).toReal •
          F (A.prefixModel.D a.val (OrdinaryV89.AffineStrataSpec.orbitBase A J y))‖ :=
    ShiftLimits.Coding.Orbit.numeratorSummable A J F hbound
  filter_upwards [hsum, ShiftLimits.Coding.Orbit.orbitFormula A J F hF hbound] with y hs he
  exact ⟨by simpa only [weight_toReal] using hs,
    by simpa only [orbitAverage, weight_tsum_toReal, weight_toReal] using he⟩

theorem orbitConvergence : orbitConvergenceStatement := ShiftLimits.Coding.Orbit.orbitConvergence

end ComplexShiftLimits.Companion.DilationOrbit
