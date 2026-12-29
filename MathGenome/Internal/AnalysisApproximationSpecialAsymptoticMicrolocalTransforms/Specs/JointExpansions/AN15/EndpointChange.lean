import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN15

def EndpointChangeSpec : Prop :=
  ∀ (m : ℕ) (ν r : ℝ) (q : ℝ → ℝ) (A : ℝ → ℂ),
    0 < m → 0 < ν → 0 < r → 0 < q 0 →
    ContDiffOn ℝ ∞ q (Icc 0 r) → ContDiffOn ℝ ∞ A (Icc 0 r) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ ε ∈ Ioc 0 δ,
      let U := fun x => x * q x ^ (1 / (m : ℝ))
      let S := Icc 0 ε
      let T := Icc 0 (U ε)
      (∀ x ∈ S, 0 < q x ∧ U x ^ m = x ^ m * q x) ∧
      ContDiffOn ℝ ∞ U S ∧ StrictMonoOn U S ∧ 0 < U ε ∧
      ∃ (X R : ℝ → ℝ) (B : ℝ → ℂ),
        MapsTo X T S ∧ MapsTo U S T ∧ LeftInvOn X U S ∧ LeftInvOn U X T ∧
        X 0 = 0 ∧ StrictMonoOn X T ∧ ContDiffOn ℝ ∞ X T ∧
        ContDiffOn ℝ ∞ R T ∧ (∀ u ∈ T, 0 < R u ∧ X u = u * R u) ∧
        ContDiffOn ℝ ∞ B T ∧
        (∀ u ∈ T, B u = (R u ^ (ν - 1) * derivWithin X T u / m : ℝ) • A (X u)) ∧
        B 0 = (q 0 ^ (-ν / (m : ℝ)) / m : ℝ) • A 0 ∧
        ∀ w : ℝ → ℂ, Continuous w →
          let f := fun x => x ^ (ν - 1) • (A x * w (x ^ m * q x))
          let g := fun t : ℝ => t ^ (ν / m - 1) • (B (t ^ (1 / (m : ℝ))) * w t)
          IntegrableOn f S ∧ IntegrableOn g (Icc 0 (U ε ^ m)) ∧
          (∫ x in S, f x) = ∫ t in Icc 0 (U ε ^ m), g t

end JointExpansions.AN15
