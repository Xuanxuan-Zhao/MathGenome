import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Real

namespace FourVolumes.EQ01

/-- EQ01-C05-06. Endpoint values of integrable data are immaterial for Lebesgue
measure. The two L¹ norms are written as integrals of absolute values. -/
def gronwallDissipationStatement : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ (E D a b : ℝ → ℝ),
    AbsolutelyContinuousOnInterval E 0 T →
    (∀ t ∈ Icc 0 T, 0 ≤ E t) →
    IntegrableOn D (Ioc 0 T) → IntegrableOn a (Ioc 0 T) → IntegrableOn b (Ioc 0 T) →
    (∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ D s ∧ 0 ≤ a s ∧ 0 ≤ b s ∧
      deriv E s + D s ≤ a s * E s + b s) →
    let A := fun t => ∫ s in (0 : ℝ)..t, a s
    let C := exp (∫ s in Ioc 0 T, |a s|) * (E 0 + ∫ s in Ioc 0 T, |b s|)
    (∀ t ∈ Icc 0 T,
      E t + (∫ s in (0 : ℝ)..t, exp (A t - A s) * D s) ≤
      exp (A t) * E 0 + ∫ s in (0 : ℝ)..t, exp (A t - A s) * b s) ∧
    sSup (E '' Icc 0 T) ≤ C ∧
    (∫ s in Ioc 0 T, D s) ≤ C ∧
    (E 0 = 0 → (∀ᵐ s ∂volume.restrict (Ioc 0 T), b s = 0) →
      ∀ t ∈ Icc 0 T, E t = 0)

end FourVolumes.EQ01
