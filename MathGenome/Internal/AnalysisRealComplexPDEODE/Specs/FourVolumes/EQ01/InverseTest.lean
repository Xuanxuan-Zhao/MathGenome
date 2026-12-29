import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Regularity
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.NormalAgreement

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace
namespace FourVolumes.EQ01.InverseTest.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-- The two Sobolev realizations of R have the same underlying class.
The graph uses the distributional Laplacian, and G gives the H¹ classes
of all first derivatives for computing the physical normal trace. -/
def inverse : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)),
    Bornology.IsBounded (Ω : Set (Space (m+1))) → HasCkBoundary Ω 2 →
    ∃ (T : Lp ℝ Ω 2 →L[ℝ] H10 ℝ Ω) (R : Lp ℝ Ω 2 →L[ℝ] H ℝ Ω 2)
      (G : Fin (m+1) → Lp ℝ Ω 2 →L[ℝ] H ℝ Ω 1),
      (∀ f, hUnderlying Ω 2 (R f) = hZeroUnderlying Ω (T f)) ∧
      (∀ i f, hUnderlying Ω 1 (G i f) = hFirstDerivative (T f).val i) ∧
      (∀ f (u : H10 ℝ Ω), HasLaplacian Ω u.val (-f) ↔ u = T f) ∧
      (∀ (u : H10 ℝ Ω) (w : H ℝ Ω 2), hUnderlying Ω 2 w = hZeroUnderlying Ω u →
        ∃! f, T f = u ∧ R f = w) ∧
      ∀ (h : IsBoundedLipschitzOpen Ω) (D : TraceData Ω h),
        ∃ C : ℝ, 0 < C ∧ ∀ ν, SmoothFlux.IsGeometricNormalField Ω ν →
          ∀ f, ∃ b : Trace.BoundaryL2 Ω, ‖b‖ ≤ C * ‖f‖ ∧
            ⇑b =ᵐ[boundaryMeasure Ω] fun x =>
              ∑ i, Trace.inclusion Ω h (D.trace (G i f)) x * ν x i

end FourVolumes.EQ01.InverseTest.Spec
