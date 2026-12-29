import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set MeasureTheory
namespace Specs.FourVolumes.EQ02.Factor

def forwardType : Prop :=
  ∀ {s T : ℝ} {v b c : ℝ → ℝ},
    AbsolutelyContinuousOnInterval v s T →
    IntegrableOn b (Icc s T) → IntegrableOn c (Icc s T) →
    (∀ᵐ r ∂volume.restrict (Icc s T), deriv v r ≤ b r * v r + c r) →
    ∀ t ∈ Icc s T, v t ≤ Real.exp (∫ u in s..t, b u) * v s +
      ∫ r in s..t, Real.exp (∫ u in r..t, b u) * c r

def backwardType : Prop :=
  ∀ {s T : ℝ} {v b c : ℝ → ℝ},
    AbsolutelyContinuousOnInterval v s T →
    IntegrableOn b (Icc s T) → IntegrableOn c (Icc s T) →
    (∀ᵐ r ∂volume.restrict (Icc s T), -deriv v r ≤ b r * v r + c r) →
    ∀ t ∈ Icc s T, v t ≤ Real.exp (∫ u in t..T, b u) * v T +
      ∫ r in t..T, Real.exp (∫ u in t..r, b u) * c r

end Specs.FourVolumes.EQ02.Factor
