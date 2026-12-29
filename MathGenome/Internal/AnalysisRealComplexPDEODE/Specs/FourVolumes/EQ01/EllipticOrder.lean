import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialTrace
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.WeakComparison

noncomputable section
open MeasureTheory P201Specs
open scoped Matrix.Norms.Elementwise ENNReal

namespace FourVolumes.EQ01.EllipticOrder.Spec

/-- The equation on compact smooth tests. The source acts on the corresponding
zero-boundary Sobolev class. No boundary condition is imposed on u. -/
def Solves {n : ℕ} (Ω : Domain n) (A : Dirichlet.MatrixField n)
    (c : Space n → ℝ) (u : H ℝ Ω 1) (f : H10 ℝ Ω → ℝ) : Prop :=
  ∀ (φ : Test ℝ Ω) (w : H10 ℝ Ω), w.val = Truncation.testToH Ω φ →
    WeakComparison.testEnergy Ω A c u φ = f w

/-- EQ01-C05-13, elliptic case. Only source values on the test cone
are compared, so in particular the assertion applies to H⁻¹ loads. -/
def comparison : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m + 1)) (hΩ : IsBoundedLipschitzOpen Ω),
    (∃ T : H ℝ Ω 1 →L[ℝ] Hhalf Ω hΩ, Trace.AgreesWithSmooth T) ∧
    ∀ T : H ℝ Ω 1 →L[ℝ] Hhalf Ω hΩ, Trace.AgreesWithSmooth T →
    ∀ A : Dirichlet.MatrixField (m + 1), MemLp A ∞ (domainMeasure Ω) →
    ∀ ν : ℝ, 0 < ν → Dirichlet.Elliptic Ω A ν →
    ∀ c : Space (m + 1) → ℝ, MemLp c ∞ (domainMeasure Ω) →
    (∀ᵐ x ∂domainMeasure Ω, 0 ≤ c x) →
    ∀ (u v : H ℝ Ω 1) (f g : H10 ℝ Ω → ℝ),
    Solves Ω A c u f → Solves Ω A c v g →
    (∀ w : H10 ℝ Ω, (∀ᵐ x ∂domainMeasure Ω, 0 ≤ hZeroUnderlying Ω w x) → f w ≤ g w) →
    (∀ᵐ x ∂boundaryMeasure Ω,
      Trace.inclusion Ω hΩ (T u) x ≤ Trace.inclusion Ω hΩ (T v) x) →
    ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 u x ≤ hUnderlying Ω 1 v x

end FourVolumes.EQ01.EllipticOrder.Spec
