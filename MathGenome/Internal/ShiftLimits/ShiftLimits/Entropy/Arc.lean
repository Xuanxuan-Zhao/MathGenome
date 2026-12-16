import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc

open MeasureTheory Set

namespace ShiftLimits

noncomputable section

-- Share the canonical definitions with downstream independent Specs.
abbrev IsArcLength := @ArcSpec.IsArcLength
abbrev angularDistance := @ArcSpec.angularDistance
abbrev halfOpenArc := @ArcSpec.halfOpenArc
abbrev translatedArc := @ArcSpec.translatedArc
abbrev arcProbability := @ArcSpec.arcProbability
abbrev arcEntropy := @ArcSpec.arcEntropy
abbrev arcDistance := @ArcSpec.arcDistance
abbrev arcWordBits := @ArcSpec.arcWordBits
abbrev arcWordHaar := @ArcSpec.arcWordHaar
abbrev arcWordEntropy := @ArcSpec.arcWordEntropy
abbrev arcBlockEntropy := @ArcSpec.arcBlockEntropy
abbrev arcEntropyRate := @ArcSpec.arcEntropyRate
abbrev barycentre := @ArcSpec.barycentre

theorem barycentre_apply {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) (Λ : Ω → ProbabilityMeasure E)
    (hΛ : AEMeasurable Λ (P : Measure Ω)) {s : Set E} (hs : MeasurableSet s) :
    (barycentre P Λ hΛ : Measure E) s = ∫⁻ ω, (Λ ω : Measure E) s ∂(P : Measure Ω) := by
  have hcoe : Measurable (fun ν : ProbabilityMeasure E => (ν : Measure E)) :=
    measurable_subtype_coe
  exact Measure.bind_apply hs (hcoe.comp_aemeasurable hΛ)

end

end ShiftLimits
