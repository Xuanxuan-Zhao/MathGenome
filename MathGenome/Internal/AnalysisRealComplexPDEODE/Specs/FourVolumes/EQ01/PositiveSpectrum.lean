import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PositiveOperators
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Unbounded.RealNonnegativeSpectralCalculus

noncomputable section
open ExpandedFA ExpandedFA.Unbounded MeasureTheory Filter
open scoped NNReal Topology
namespace FourVolumes.EQ01.PositiveSpectrum.Expected
universe u

/-- The real calculus includes maximal moment domains, norm identities, exact
product domains, bounded Borel calculus and diagonal-a.e. strong convergence.
The square root belongs to this same calculus. -/
def realSpectrum : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : Operator ℝ H H), PositiveOperators.Expected.NonnegativeSelfAdjointValue A →
    ∃ C : RealNonnegativeSpectralCalculus.Calculus (H := H),
      C.integral RealNonnegativeSpectralCalculus.coordinate = A ∧
      RealNonnegativeSpectralCalculus.WaveLaws C A

open MeasurableSpectralCalculus

/-- Complex symbols include every real multiplier by the usual embedding.
The bounded realization carries the sup bound and scalar spectral measures.
MeasurableCalculus includes the exact square-integrability equivalence. -/
def complexSpectrum : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Operator ℂ H H), PositiveOperators.Expected.NonnegativeSelfAdjointValue A →
    ∃ (E : SpectralMeasure.ProjectionValuedMeasure ℝ≥0 H) (C : BoundedRealization E),
      measurableIntegral C (fun s => ((s : ℝ) : ℂ)) = A ∧
      MeasurableSpectralCalculus.Spec.MeasurableCalculus C ∧
      (∀ f : ℝ≥0 → ℂ, Measurable f → ∀ x : (measurableIntegral C f).domain,
        ‖measurableIntegral C f x‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂C.measure x) ∧
      (∀ f g : ℝ≥0 → ℂ, Measurable f → Measurable g →
        (OperatorDomainsSpec.productValue (measurableIntegral C f) (measurableIntegral C g)).domain =
          (measurableIntegral C g).domain ⊓ (measurableIntegral C (f * g)).domain ∧
        OperatorDomainsSpec.productValue (measurableIntegral C f) (measurableIntegral C g) ≤
          measurableIntegral C (f * g)) ∧
      (∀ f, SpectralMeasure.Spec.IsBoundedMeasurable f →
        measurableIntegral C f = (C.integral f).toLinearMap.toPMap ⊤) ∧
      (∀ f (a : ℕ → ℝ≥0 → ℂ), SpectralMeasure.Spec.IsBoundedMeasurable f →
        (∀ n, SpectralMeasure.Spec.IsBoundedMeasurable (a n)) →
        (∃ M : ℝ, ∀ n s, ‖a n s‖ ≤ M) →
        (∀ x, ∀ᵐ s ∂C.measure x, Tendsto (fun n => a n s) atTop (𝓝 (f s))) →
        ∀ x, Tendsto (fun n => C.integral (a n) x) atTop (𝓝 (C.integral f x)))

end FourVolumes.EQ01.PositiveSpectrum.Expected
