import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U044.Closure
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U044.CommonCollar
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U044.Interval
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U116.Main

/-! R057-P2-01-044. Complex Green representation with one real normal trace. -/
open Set MeasureTheory Metric P201Specs
open P201Specs.GreenConstruction P201Specs.GreenCollarLocalization

namespace NotesR057.P201.U044.Specs

def representation : Prop :=
  IntervalStatement ∧ U116.Specs.realRow ∧ U116.Specs.complexRow ∧
  ∀ {m : ℕ} (Ω : Domain (m + 1)), Bornology.IsBounded (Ω : Set (Space (m + 1))) →
    HasCkBoundary Ω 2 →
    ∃ G : Space (m + 1) → Space (m + 1) → ℝ,
      (∀ x ∈ Ω, IsGreenFunction Ω x (G x) ∧ UniqueGreenFunction Ω x (G x) ∧
        HasCollarNormalTrace Ω x (G x)) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → G x y = G y x) ∧
      (∀ x ∈ Ω, ∀ y ∈ connectedComponentIn (Ω : Set _) x, x ≠ y → 0 < G x y) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, y ∉ connectedComponentIn (Ω : Set _) x → G x y = 0) ∧
      (1 ≤ m → ∀ x ∈ Ω, HasHarmonicCorrection Ω x (G x)) ∧
      IntervalClause Ω G ∧
      ∀ x ∈ Ω,
    ∃ r : ℝ, 0 < r ∧ closedBall x (2 * r) ⊆ (Ω : Set _) ∧
    ∃ (hC : IsBoundedLipschitzOpen (collar Ω x r))
      (w : H ℝ (collar Ω x r) 1)
      (D : NormalTrace.TraceData (collar Ω x r) hC)
      (τ : HminusHalf (collar Ω x r) hC)
      (vi : Fin (m + 1) → H ℝ (collar Ω x r) 1)
      (ν : Space (m + 1) → Space (m + 1)),
      (hUnderlying (collar Ω x r) 1 w : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure (collar Ω x r)] G x ∧
      NormalTrace.HasLaplacian (collar Ω x r) w 0 ∧
      NormalTrace.Pairing D (hGradient w) 0 τ ∧
      (∀ i, (hUnderlying (collar Ω x r) 1 (vi i) : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure (collar Ω x r)] fun y => hGradient w y i) ∧
      SmoothFlux.IsGeometricNormalField Ω ν ∧
      let N := fun y : Space (m + 1) => ∑ i,
        Trace.inclusion (collar Ω x r) hC (D.trace (vi i)) y * ν y i
      ∀ u : Space (m + 1) → ℂ, InteriorC2OnClosure Ω u →
      ∃ bR bI : Hhalf (collar Ω x r) hC,
        (Trace.inclusion (collar Ω x r) hC bR : Space (m + 1) → ℝ)
          =ᵐ[boundaryMeasure (collar Ω x r)] outerValues Ω (Complex.re ∘ u) ∧
        (Trace.inclusion (collar Ω x r) hC bI : Space (m + 1) → ℝ)
          =ᵐ[boundaryMeasure (collar Ω x r)] outerValues Ω (Complex.im ∘ u) ∧
        IntegrableOn (fun y => (G x y : ℂ) * (-laplacian u y)) (Ω : Set _) volume ∧
        Integrable (fun y => u y * (N y : ℂ)) (boundaryMeasure Ω) ∧
        (∫ y, u y * (N y : ℂ) ∂boundaryMeasure Ω) = (τ bR : ℂ) + Complex.I * (τ bI : ℂ) ∧
        u x = (∫ y in Ω, (G x y : ℂ) * (-laplacian u y)) -
          (∫ y, u y * (N y : ℂ) ∂boundaryMeasure Ω)

end NotesR057.P201.U044.Specs
