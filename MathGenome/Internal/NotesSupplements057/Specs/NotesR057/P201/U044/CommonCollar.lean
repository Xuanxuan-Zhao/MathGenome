import MathGenome.Internal.LinearPDE.P201Specs.Potential.GreenCollarLocalization

/-! R057-P2-01-044. One real normal trace for all boundary data at a fixed pole. -/
open Set MeasureTheory Metric P201Specs
open P201Specs.GreenConstruction P201Specs.GreenCollarLocalization

namespace NotesR057.P201.U044.Specs

def commonCollar : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m + 1)), Bornology.IsBounded (Ω : Set (Space (m + 1))) →
    HasCkBoundary Ω 2 → ∀ x ∈ Ω, ∀ g : Space (m + 1) → ℝ,
    IsGreenFunction Ω x g → HasCollarNormalTrace Ω x g →
    ∃ r : ℝ, 0 < r ∧ closedBall x (2 * r) ⊆ (Ω : Set _) ∧
    ∃ (hC : IsBoundedLipschitzOpen (collar Ω x r))
      (w : H ℝ (collar Ω x r) 1)
      (D : NormalTrace.TraceData (collar Ω x r) hC)
      (τ : HminusHalf (collar Ω x r) hC)
      (vi : Fin (m + 1) → H ℝ (collar Ω x r) 1)
      (ν : Space (m + 1) → Space (m + 1)),
      (hUnderlying (collar Ω x r) 1 w : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure (collar Ω x r)] g ∧
      NormalTrace.HasLaplacian (collar Ω x r) w 0 ∧
      NormalTrace.Pairing D (hGradient w) 0 τ ∧
      (∀ i, (hUnderlying (collar Ω x r) 1 (vi i) : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure (collar Ω x r)] fun y => hGradient w y i) ∧
      SmoothFlux.IsGeometricNormalField Ω ν ∧
      ∀ u : Space (m + 1) → ℝ, ContDiffOn ℝ 2 u (closure (Ω : Set _)) →
      ∃ b : Hhalf (collar Ω x r) hC,
        (Trace.inclusion (collar Ω x r) hC b : Space (m + 1) → ℝ)
          =ᵐ[boundaryMeasure (collar Ω x r)] outerValues Ω u ∧
        IntegrableOn (fun y => g y * (-laplacian u y)) (Ω : Set _) volume ∧
        Integrable (fun y => u y * ∑ i,
          Trace.inclusion (collar Ω x r) hC (D.trace (vi i)) y * ν y i) (boundaryMeasure Ω) ∧
        u x = (∫ y in Ω, g y * (-laplacian u y)) - τ b ∧
        τ b = ∫ y, u y * ∑ i,
          Trace.inclusion (collar Ω x r) hC (D.trace (vi i)) y * ν y i ∂boundaryMeasure Ω

end NotesR057.P201.U044.Specs
