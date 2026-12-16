import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

open MeasureTheory ProbabilityTheory

namespace ShiftLimits

noncomputable section

abbrev productRealization := @StructureSpec.productRealization
abbrev multiplyPaths := @StructureSpec.multiplyPaths
abbrev representedLaw := @StructureSpec.representedLaw
abbrev IsNoiseRepresentation := @StructureSpec.IsNoiseRepresentation
abbrev HasNoiseRepresentation := @StructureSpec.HasNoiseRepresentation
abbrev observedPath := @StructureSpec.observedPath
abbrev observationField := @StructureSpec.observationField
abbrev pastField := @StructureSpec.pastField
abbrev otherField := @StructureSpec.otherField
abbrev siteConditionalLaw := @StructureSpec.siteConditionalLaw
abbrev siteConditionalExpectation := @StructureSpec.siteConditionalExpectation

@[fun_prop]
theorem measurable_multiplyPaths : Measurable multiplyPaths :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)

theorem IsNoiseRepresentation.stationary {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) : Stationary X := by
  rcases h with ⟨hY, _, rfl⟩
  have hshiftY := (stationary_iff_measurePreserving Y).mp hY
  have hshiftNoise := (stationary_iff_measurePreserving (iid ν)).mp (stationary_iid ν)
  have hmap : MeasurePreserving multiplyPaths
      (productRealization Y ν : Measure _) (representedLaw Y ν : Measure _) :=
    ⟨measurable_multiplyPaths, rfl⟩
  exact (stationary_iff_measurePreserving _).mpr
    (hmap.of_semiconj (hshiftY.prod hshiftNoise) (fun _ => rfl) measurable_shift)

@[fun_prop]
theorem measurable_observedPath {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {I : Set ℤ} {X : Ω → Path E} (hX : Measurable X) : Measurable (observedPath I X) :=
  measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp hX

theorem pastField_le_otherField {Ω E : Type*} [MeasurableSpace E] (X : Ω → Path E)
    (i : ℤ) : pastField X i ≤ otherField X i := by
  let restrict (x : {j : ℤ // j ≠ i} → E) (j : {j : ℤ // j < i}) : E :=
    x ⟨j.val, ne_of_lt j.property⟩
  have hrestrict : Measurable restrict :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨j.val, ne_of_lt j.property⟩ : {k : ℤ // k ≠ i})
  exact MeasurableSpace.comap_le_comap_of_eq_comp restrict hrestrict rfl

theorem siteConditionalExpectation_ae_eq_integral {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (I : Set ℤ) {X : Ω → Path E} (i : ℤ) {f : E → F}
    (hX : Measurable X) (hf : StronglyMeasurable f) (hint : Integrable (fun ω => f (X ω i)) μ) :
    siteConditionalExpectation μ I X i f =ᵐ[μ] fun ω =>
      ∫ z, f z ∂(siteConditionalLaw μ I X i (observedPath I X ω)) :=
  condExp_ae_eq_integral_condDistrib (measurable_observedPath hX)
    ((measurable_pi_apply i).comp hX).aemeasurable hf hint

end

end ShiftLimits
