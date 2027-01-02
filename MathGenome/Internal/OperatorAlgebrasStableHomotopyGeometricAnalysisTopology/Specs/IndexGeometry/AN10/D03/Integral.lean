import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ScalarStripIntegral

noncomputable section
open Complex MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
namespace IndexGeometry.AN10.D03
open PositivePowers FormEquation.Spec ScalarStripIntegral
universe u

def conjugationKernel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
    (θ : ℝ) (X : H →L[ℂ] H) (x : H) (t : ℝ) :=
  (weight θ t : ℂ) • C.integral (symbol (-(I*t))) (X (C.integral (symbol (I*t)) x))

/-- In (9.3) the bounded spectral function is d ↦ √d / (d + exp(iθ)). -/
def Spec.spectralIntegral : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H}
    (D : Operator ℂ H H) (C : BoundedRealization E) (θ : ℝ),
    Admissible D C θ →
    Integrable (weight θ) ∧
    (∀ X Y : H →L[ℂ] H, Holds C θ X Y →
      ‖Y‖ ≤ ‖X‖ * (∫ t, weight θ t) ∧
      ∀ x : H, Integrable (conjugationKernel C θ X x) ∧
        Y x = exp (-I * θ / 2) • ∫ t, conjugationKernel C θ X x t) ∧
    ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (multiplier θ) ∧
    ‖C.integral (multiplier θ)‖ ≤ ∫ t, weight θ t ∧
    ∀ x : H, Integrable (vectorKernel C θ x) ∧
      C.integral (multiplier θ) x = exp (-I * θ / 2) • ∫ t, vectorKernel C θ x t

end IndexGeometry.AN10.D03
