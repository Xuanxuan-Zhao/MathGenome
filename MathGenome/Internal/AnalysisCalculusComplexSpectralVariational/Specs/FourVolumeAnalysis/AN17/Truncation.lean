import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev

open TopologicalSpace MeasureTheory VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Truncation.Spec

/-- The positive part retains zero boundary data and its full weak gradient
is cut off on the strict positivity set. -/
def PositivePart : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)) (v : H1Zero Ω 1),
    ∃ z : H1Zero Ω 1, ∀ᵐ x ∂domainMeasure Ω,
      value Ω 1 Exponent.two z.val x 0 = max (value Ω 1 Exponent.two v.val x 0) 0 ∧
      gradient Ω 1 Exponent.two z.val x =
        if 0 < value Ω 1 Exponent.two v.val x 0 then gradient Ω 1 Exponent.two v.val x else 0

end FourVolumeAnalysis.AN17.Truncation.Spec
