import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.NormalAgreement

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace Filter Set
open scoped Topology
namespace FourVolumes.EQ01.C02_04.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def normalTrace : Prop := ExistenceStatement ∧ ForEveryTraceStatement

def neumann : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω)
    (D : TraceData Ω h) (F : VectorL2 Ω) (d : P201Specs.Lp ℝ Ω 2)
    (τ : HminusHalf Ω h), HasDivergence Ω F d → Pairing D F d τ →
    ∀ (f : P201Specs.Lp ℝ Ω 2) (g : HminusHalf Ω h),
      (-d = f ∧ τ = g) ↔ ∀ v : H ℝ Ω 1,
        (∫ x in Ω, inner ℝ (F x) (hGradient v x)) =
          (∫ x in Ω, f x * hUnderlying Ω 1 v x) + g (D.trace v)

def green : Prop := GreenStatement ∧ SmoothAgreementStatement ∧
  NormalAgreement.Spec.agreement ∧ EndpointStatement

def extensions : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω)
    (D : TraceData Ω h) (f : Hminus1 ℝ Ω),
    (∃ L : H ℝ Ω 1 →L[ℝ] ℝ, ∀ w : H10 ℝ Ω, L w.val = f w) ∧
    ∀ L : H ℝ Ω 1 →L[ℝ] ℝ, (∀ w : H10 ℝ Ω, L w.val = f w) →
      (∀ g : HminusHalf Ω h, ∀ w : H10 ℝ Ω, (L + g.comp D.trace) w.val = f w) ∧
      ∀ v : H ℝ Ω 1, D.trace v ≠ 0 → ∃ g : HminusHalf Ω h, (L + g.comp D.trace) v ≠ L v

/-- Both one-dimensional Euclidean spaces in real coordinates. -/
def badFlux : Prop :=
  0 < Measure.count.restrict (frontier (Ioo (0 : ℝ) 1)) {0} ∧
  ∃ F : MeasureTheory.Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
    ∀ G : ℝ → ℝ, G =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] F →
      (¬ ∃ a : ℝ, Tendsto G (𝓝[>] 0) (𝓝 a)) ∧
      (¬ ∃ a : ℝ, Tendsto (fun ε : ℝ => ε⁻¹ * ∫ t in Ioo 0 ε, G t) (𝓝[>] 0) (𝓝 a))

end FourVolumes.EQ01.C02_04.Spec
