import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff
namespace A056.HalfSpaceRigiditySpec

/-- The distributional identity is tested against scalar tests in every
constant direction v. Order of axial coordinates includes equality, so
the convolution comparison gives constancy on every transverse plane. -/
def rigidity : Prop :=
  ∀ {n : ℕ} (s : Set (E n)) (e : E n) (μ : Measure (E n)),
    NullMeasurableSet s volume → ‖e‖ = 1 → IsLocallyFiniteMeasure μ →
    (∀ (v : E n) (φ : E n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      -(∫ x, characteristic s x * fderiv ℝ φ x v) = -⟪v, e⟫ * ∫ x, φ x ∂μ) →
    (∀ t : ℝ, 0 < t → ∀ x y : E n, ⟪x, e⟫ ≤ ⟪y, e⟫ →
      Smoothing.smooth (Smoothing.byFunction Set.univ (characteristic s)) t y ≤
      Smoothing.smooth (Smoothing.byFunction Set.univ (characteristic s)) t x) ∧
    ((∀ᵐ x ∂volume, x ∈ s) ∨ (∀ᵐ x ∂volume, x ∉ s) ∨
      ∃ a : ℝ, s =ᵐ[volume] {x | ⟪x, e⟫ < a}) ∧
    ((∀ r : ℝ, 0 < r → 0 < volume (ball 0 r ∩ s) ∧ 0 < volume (ball 0 r ∩ sᶜ)) →
      s =ᵐ[volume] {x | ⟪x, e⟫ < 0})

end A056.HalfSpaceRigiditySpec
