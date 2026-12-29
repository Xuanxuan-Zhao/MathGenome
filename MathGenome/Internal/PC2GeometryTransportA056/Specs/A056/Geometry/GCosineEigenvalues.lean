import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GZonalAverage

noncomputable section
open MeasureTheory
namespace A056.Geometry.GCosineEigenvaluesSpec

/-- Multiplier for degree 2k with ordinary surface area. -/
def mu (n k : ℕ) : ℝ :=
  2 * (σ (n-1)).real Set.univ * ((-1 : ℝ)^k *
    ∏ j ∈ Finset.range k, (2*(j : ℝ)+1) / (n + 2*(j : ℝ) - 1)) /
      ((n : ℝ)-1-2*k*(2*k+n-2))

def eigenvalues : Prop :=
  ∀ {n : ℕ}, 2 ≤ n →
    (∀ (k : ℕ) (Y : UnitSphere n → ℝ), Y ∈ sphericalHarmonics n (2*k) →
      ∀ u, cosineTransform Y u = mu n k * Y u) ∧
    (∀ (l : ℕ), Odd l → ∀ Y ∈ sphericalHarmonics n l, ∀ u, cosineTransform Y u = 0) ∧
    (∀ k, mu n k ≠ 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |(mu n k)⁻¹| ≤ C * (1 + 2*(k : ℝ))^n

end A056.Geometry.GCosineEigenvaluesSpec
