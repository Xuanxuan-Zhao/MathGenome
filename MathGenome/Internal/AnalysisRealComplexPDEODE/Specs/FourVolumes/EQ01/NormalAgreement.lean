import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialTrace

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace
namespace FourVolumes.EQ01.NormalAgreement.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- Componentwise H¹ representatives determine both the L² divergence and
the density of the weak normal trace, with one geometric normal per domain. -/
def agreement : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m + 1)) (h : IsBoundedLipschitzOpen Ω),
    ∃ ν : Space (m + 1) → Space (m + 1),
      SmoothFlux.IsGeometricNormalField Ω ν ∧
      ∀ (D : TraceData Ω h) (F : VectorL2 Ω) (u : Fin (m + 1) → H ℝ Ω 1),
        (∀ i, hUnderlying Ω 1 (u i) =ᵐ[domainMeasure Ω] fun x => F x i) →
        HasDivergence Ω F (∑ i, hFirstDerivative (u i) i) ∧
        ∀ d : Lp ℝ Ω 2, HasDivergence Ω F d →
          ∃ τ : HminusHalf Ω h, Pairing D F d τ ∧
            (∀ σ, Pairing D F d σ → σ = τ) ∧
            ∀ g : Hhalf Ω h,
              Integrable (fun x => Trace.inclusion Ω h g x *
                ∑ i, Trace.inclusion Ω h (D.trace (u i)) x * ν x i) (boundaryMeasure Ω) ∧
              τ g = ∫ x, Trace.inclusion Ω h g x *
                ∑ i, Trace.inclusion Ω h (D.trace (u i)) x * ν x i ∂boundaryMeasure Ω

def endpoint : Prop := Trace.EndpointSpaceStatement ∧ Trace.EndpointAffineStatement

end FourVolumes.EQ01.NormalAgreement.Spec
