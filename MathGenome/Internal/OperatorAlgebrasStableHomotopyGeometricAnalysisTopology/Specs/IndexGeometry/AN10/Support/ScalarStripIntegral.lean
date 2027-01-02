import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StripIntegral

noncomputable section
open Complex MeasureTheory ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
namespace IndexGeometry.AN10.ScalarStripIntegral
open PositivePowers FormEquation.Spec
universe u

def multiplier (θ d : ℝ) : ℂ := (Real.sqrt d : ℂ) / (d + exp (I * θ))

def scalarKernel (θ d t : ℝ) : ℂ := weight θ t * symbol (-(I*t)) d

def vectorKernel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)
    (θ : ℝ) (x : H) (t : ℝ) := (weight θ t : ℂ) • C.integral (symbol (-(I*t))) x

def Spec.scalar : Prop :=
  ∀ θ : ℝ, |θ| < Real.pi → Integrable (weight θ) ∧
    ∀ d : ℝ, 0 < d → Integrable (scalarKernel θ d) ∧
      exp (-I * θ / 2) * (∫ t, scalarKernel θ d t) = multiplier θ d

def Spec.vector : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H}
    (D : Operator ℂ H H) (C : BoundedRealization E) (θ : ℝ),
    Admissible D C θ →
    ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (multiplier θ) ∧
    ‖C.integral (multiplier θ)‖ ≤ ∫ t, weight θ t ∧
    ∀ x : H, Integrable (vectorKernel C θ x) ∧
      C.integral (multiplier θ) x = exp (-I * θ / 2) • ∫ t, vectorKernel C θ x t

end IndexGeometry.AN10.ScalarStripIntegral
