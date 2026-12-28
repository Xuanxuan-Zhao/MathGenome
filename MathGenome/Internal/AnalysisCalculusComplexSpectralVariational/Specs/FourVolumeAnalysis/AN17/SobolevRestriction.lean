import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

open TopologicalSpace VariationalNotes.Sobolev MeasureTheory
namespace FourVolumeAnalysis.AN17.SobolevRestriction.Spec

/-- Restriction is characterized on both Lp classes by equality almost everywhere
on the smaller open set. This also works at the finite endpoint p = 1. -/
def Restriction : Prop :=
  ∀ {d m : ℕ} {Ω V : Opens (Domain d)}, V ≤ Ω → ∀ p : Exponent,
    ∃ R : W1p Ω m p →L[ℝ] W1p V m p,
      (∀ u, value V m p (R u) =ᵐ[domainMeasure V] value Ω m p u) ∧
      (∀ u, gradient V m p (R u) =ᵐ[domainMeasure V] gradient Ω m p u) ∧
      Continuous (fun u : WeakSpace ℝ (W1p Ω m p) =>
        toWeakSpace ℝ _ (R ((toWeakSpace ℝ _).symm u)))

end FourVolumeAnalysis.AN17.SobolevRestriction.Spec
