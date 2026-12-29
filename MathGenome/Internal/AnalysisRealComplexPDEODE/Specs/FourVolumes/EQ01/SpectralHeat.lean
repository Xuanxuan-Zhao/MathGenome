import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PositiveSpectrum
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SemigroupFacts

noncomputable section
open ExpandedFA ExpandedFA.Semigroups ExpandedFA.Unbounded
open OperatorDomainsSpec MeasurableSpectralCalculus
open scoped NNReal
namespace FourVolumes.EQ01.SpectralHeat.Expected
open PositiveOperators.Expected
universe u

def Conclusion {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A : Operator 𝕜 H H)
    (B : (ℝ≥0 → ℝ) → H →L[𝕜] H) : Prop :=
  (∃ T, IsHeatSemigroupValue A T ∧ T.operators = heatValue A) ∧
  (∀ T : C0Semigroup 𝕜 H, Evolution.Expected.GeneratorValue T = -A →
    T.operators = heatValue A) ∧
  (∀ t : ℝ≥0, heatValue A t = B (fun s => Real.exp (-(t : ℝ) * s))) ∧
  ∀ r : ℝ, 0 < r →
    let z := algebraMap ℝ 𝕜 r
    z ∈ resolventSetValue (-A) ∧
    resolventValue z (-A) = B (fun s => (r + (s : ℝ))⁻¹) ∧
    ∃ R : ResolventInverse (-A) z, R.inverse = B (fun s => (r + (s : ℝ))⁻¹)

def realHeat : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : Operator ℝ H H), NonnegativeSelfAdjointValue A →
    ∀ C : RealNonnegativeSpectralCalculus.Calculus (H := H),
      C.integral RealNonnegativeSpectralCalculus.coordinate = A → Conclusion A C.bounded

def complexHeat : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), NonnegativeSelfAdjointValue A →
    ∀ {E : SpectralMeasure.ProjectionValuedMeasure ℝ≥0 H} (C : BoundedRealization E),
      measurableIntegral C (fun s => ((s : ℝ) : ℂ)) = A →
      Conclusion A (fun f => C.integral (fun s => (f s : ℂ)))

end FourVolumes.EQ01.SpectralHeat.Expected
