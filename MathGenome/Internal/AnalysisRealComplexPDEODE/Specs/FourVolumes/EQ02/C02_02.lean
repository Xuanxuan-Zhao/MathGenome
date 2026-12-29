import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open Set MeasureTheory
namespace Specs.FourVolumes.EQ02

def gronwallSourceForwardType : Prop :=
  ∀ {s T A : ℝ} {u b c : ℝ → ℝ},
    ContinuousOn u (Icc s T) → IntegrableOn b (Icc s T) →
    IntegrableOn c (Icc s T) → (∀ᵐ r ∂volume.restrict (Icc s T), 0 ≤ b r) →
    (∀ r ∈ Icc s T, u r ≤ A + ∫ x in s..r, b x * u x + c x) →
    ∀ t ∈ Icc s T, u t ≤ A * Real.exp (∫ x in s..t, b x) +
      ∫ r in s..t, Real.exp (∫ x in r..t, b x) * c r

def gronwallAllowanceForwardType : Prop :=
  ∀ {s T : ℝ} {u a b : ℝ → ℝ},
    ContinuousOn u (Icc s T) → ContinuousOn a (Icc s T) →
    IntegrableOn b (Icc s T) → (∀ᵐ r ∂volume.restrict (Icc s T), 0 ≤ b r) →
    (∀ r ∈ Icc s T, u r ≤ a r + ∫ x in s..r, b x * u x) →
    ∀ t ∈ Icc s T,
      u t ≤ a t + (∫ r in s..t, Real.exp (∫ x in r..t, b x) * (b r * a r)) ∧
      (MonotoneOn a (Icc s T) →
        a t + (∫ r in s..t, Real.exp (∫ x in r..t, b x) * (b r * a r)) ≤
          a t * Real.exp (∫ x in s..t, b x))

def gronwallSourceBackwardType : Prop :=
  ∀ {s T A : ℝ} {u b c : ℝ → ℝ},
    ContinuousOn u (Icc s T) → IntegrableOn b (Icc s T) →
    IntegrableOn c (Icc s T) → (∀ᵐ r ∂volume.restrict (Icc s T), 0 ≤ b r) →
    (∀ r ∈ Icc s T, u r ≤ A + ∫ x in r..T, b x * u x + c x) →
    ∀ t ∈ Icc s T, u t ≤ A * Real.exp (∫ x in t..T, b x) +
      ∫ r in t..T, Real.exp (∫ x in t..r, b x) * c r

def gronwallAllowanceBackwardType : Prop :=
  ∀ {s T : ℝ} {u a b : ℝ → ℝ},
    ContinuousOn u (Icc s T) → ContinuousOn a (Icc s T) →
    IntegrableOn b (Icc s T) → (∀ᵐ r ∂volume.restrict (Icc s T), 0 ≤ b r) →
    (∀ r ∈ Icc s T, u r ≤ a r + ∫ x in r..T, b x * u x) →
    ∀ t ∈ Icc s T,
      u t ≤ a t + (∫ r in t..T, Real.exp (∫ x in t..r, b x) * (b r * a r)) ∧
      (AntitoneOn a (Icc s T) →
        a t + (∫ r in t..T, Real.exp (∫ x in t..r, b x) * (b r * a r)) ≤
          a t * Real.exp (∫ x in t..T, b x))

end Specs.FourVolumes.EQ02
