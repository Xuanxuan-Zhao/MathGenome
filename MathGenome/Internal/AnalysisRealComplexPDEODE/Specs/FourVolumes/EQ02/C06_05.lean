import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open Set MeasureTheory
namespace Specs.FourVolumes.EQ02

def movingAllowanceType : Prop :=
  ∀ {s T : ℝ} {u a b : ℝ → ℝ},
    ContinuousOn u (Icc s T) → ContinuousOn a (Icc s T) →
    IntegrableOn b (Icc s T) → (∀ᵐ r ∂volume.restrict (Icc s T), 0 ≤ b r) →
    (∀ r ∈ Icc s T, u r ≤ a r + ∫ x in s..r, b x * u x) →
    ∀ t ∈ Icc s T,
      u t ≤ a t + (∫ r in s..t, Real.exp (∫ x in r..t, b x) * (b r * a r)) ∧
      (MonotoneOn a (Icc s T) → u t ≤ a t * Real.exp (∫ x in s..t, b x)) ∧
      (∀ (A : ℝ) (c : ℝ → ℝ), IntegrableOn c (Icc s T) →
        (∀ r ∈ Icc s T, a r = A + ∫ x in s..r, c x) →
        u t ≤ A * Real.exp (∫ x in s..t, b x) +
          ∫ r in s..t, Real.exp (∫ x in r..t, b x) * c r)

def constantSourceType : Prop :=
  ∀ {s t L c : ℝ}, s ≤ t → 0 ≤ L →
    (∫ r in s..t, Real.exp (∫ _x in r..t, L) * c) =
      if L = 0 then c * (t - s) else c * (Real.exp (L * (t - s)) - 1) / L

end Specs.FourVolumes.EQ02
