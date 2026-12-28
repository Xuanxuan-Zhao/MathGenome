import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev

open TopologicalSpace MeasureTheory VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Sobolev.Spec

/-- Compact essential support in the interior suffices for zero boundary values.
The graph norm closure statement also holds at p = 1. -/
def CompactSupportZero : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent) (u : W1p Ω m p)
    {K : Set (Domain d)}, IsCompact K → K ⊆ (Ω : Set (Domain d)) →
    (∀ᵐ x ∂domainMeasure Ω, x ∉ K → value Ω m p u x = 0) →
    u ∈ zeroSubmodule Ω m p

end FourVolumeAnalysis.AN17.Sobolev.Spec
