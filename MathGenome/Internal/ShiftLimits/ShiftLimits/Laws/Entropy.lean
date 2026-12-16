import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Entropy

open MeasureTheory

namespace ShiftLimits

noncomputable section

abbrev entropyBits := @EntropySpec.entropyBits
abbrev letterEntropyBits := @EntropySpec.letterEntropyBits
abbrev conditionalEntropyBits := @EntropySpec.conditionalEntropyBits
abbrev conditionalEntropyGivenBits := @EntropySpec.conditionalEntropyGivenBits
abbrev mutualInformationBits := @EntropySpec.mutualInformationBits
abbrev conditionalMutualInformationBits := @EntropySpec.conditionalMutualInformationBits
abbrev conditionalMutualInformationGivenBits := @EntropySpec.conditionalMutualInformationGivenBits
abbrev binaryEntropy := @EntropySpec.binaryEntropy
abbrev entropyRate := @EntropySpec.entropyRate
abbrev symbolCoding := @EntropySpec.symbolCoding
abbrev pathCoding := @EntropySpec.pathCoding
abbrev processEntropy := @EntropySpec.processEntropy
abbrev shiftEntropy := @EntropySpec.shiftEntropy

variable {E A : Type*}

theorem pathCoding_eval_zero (Q : E → A) :
    pathCoding (fun x => Q (x 0)) = symbolCoding Q := by
  funext x i
  change Q (x (0 + i)) = Q (x i)
  rw [zero_add]

variable [MeasurableSpace E] [MeasurableSpace A]

@[fun_prop]
theorem measurable_symbolCoding {Q : E → A} (hQ : Measurable Q) :
    Measurable (symbolCoding Q) :=
  measurable_pi_iff.mpr fun i => hQ.comp (measurable_pi_apply i)

@[fun_prop]
theorem measurable_pathCoding {P : Path E → A} (hP : Measurable P) :
    Measurable (pathCoding P) :=
  measurable_pi_iff.mpr fun i =>
    hP.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (j + i))

private theorem stationary_map_of_semiconj {μ : ProcessLaw E} (hμ : Stationary μ)
    {f : Path E → Path A} (hf : Measurable f) (h : Function.Semiconj f shift shift) :
    Stationary (μ.map f) := by
  have hmap : MeasurePreserving f (μ : Measure (Path E))
      (μ.map f : Measure (Path A)) := ⟨hf, rfl⟩
  exact (stationary_iff_measurePreserving (μ.map f)).2
    (hmap.of_semiconj ((stationary_iff_measurePreserving μ).1 hμ) h measurable_shift)

theorem stationary_symbolCoding {μ : ProcessLaw E} (hμ : Stationary μ)
    {Q : E → A} (hQ : Measurable Q) : Stationary (μ.map (symbolCoding Q)) :=
  stationary_map_of_semiconj hμ (measurable_symbolCoding hQ) fun _ => rfl

theorem stationary_pathCoding {μ : ProcessLaw E} (hμ : Stationary μ)
    {P : Path E → A} (hP : Measurable P) : Stationary (μ.map (pathCoding P)) :=
  stationary_map_of_semiconj hμ (measurable_pathCoding hP) fun x => by
    funext i
    change P (fun j => x ((j + i) + 1)) = P (fun j => x (j + (i + 1)))
    simp only [add_assoc]

end

end ShiftLimits
