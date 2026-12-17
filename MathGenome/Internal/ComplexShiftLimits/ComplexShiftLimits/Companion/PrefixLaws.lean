import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Prefix

open Filter MeasureTheory Set

namespace ComplexShiftLimits.Companion.PrefixLaws

open OrdinaryV89 OrdinaryV89.CodingModelSpec OrdinaryV89.CodingRawSpec
open OrdinaryV89.CodingObservableSpec

noncomputable section

universe v w k

theorem prefixDensity : PrefixLawsSpec.prefixDensity.{v} := CodingRaw.prefixDensity
theorem restrictRaw : PrefixLawsSpec.restrictRaw.{v} := CodingRaw.restrictRaw
theorem uniqueRaw : PrefixLawsSpec.uniqueRaw.{v} := CodingRaw.uniqueRaw
theorem rawMarginal : PrefixLawsSpec.rawMarginal.{v} := CodingRaw.rawMarginal
theorem nullEquivalence : PrefixLawsSpec.nullEquivalence.{v} := CodingRaw.nullEquivalence
theorem shiftRaw : PrefixLawsSpec.shiftRaw.{v} := CodingRaw.shiftRaw

theorem dilationLaw : PrefixLawsSpec.dilationLaw.{v} := CodingRaw.dilationLaw
theorem dilationNonsingular : PrefixLawsSpec.dilationNonsingular.{v} :=
  CodingRaw.dilationNonsingular
theorem inverseNonsingular : PrefixLawsSpec.inverseNonsingular.{v} := CodingRaw.inverseNonsingular
theorem changeOfVariables : PrefixLawsSpec.changeOfVariables.{v, w} := CodingRaw.changeOfVariables

theorem invariantTime : PrefixLawsSpec.invariantTime.{v} := CodingInvariant.invariantTime
theorem invariantHaar : PrefixLawsSpec.invariantHaar.{v} := CodingInvariant.invariantHaar
theorem remainingCoordinates : PrefixLawsSpec.remainingCoordinates.{v} :=
  CodingInvariant.remainingCoordinates
theorem coprimeCoordinates : PrefixLawsSpec.coprimeCoordinates.{v} :=
  CodingInvariant.coprimeCoordinates
theorem coprimePhases : PrefixLawsSpec.coprimePhases.{v} := CodingInvariant.coprimePhases

theorem commonVersions : PrefixLawsSpec.commonVersions.{v, w, k} :=
  ShiftLimits.Coding.Prefix.commonVersions
theorem readableVersions : PrefixLawsSpec.readableVersions.{v, w, k} :=
  ShiftLimits.Coding.Prefix.readableVersions
theorem signedObservableVersions : PrefixLawsSpec.signedObservableVersions.{v} :=
  ⟨CodingObservable.dilation_identities, CodingObservable.borel_observable_version⟩

theorem shiftStability : PrefixLawsSpec.shiftStability.{v} := CodingTransport.shiftInformation
theorem phaseInvariant : PrefixLawsSpec.phaseInvariant.{v} := CodingTransport.phaseInvariant
theorem dilationTrace : PrefixLawsSpec.dilationTrace.{v} := ShiftLimits.Coding.Prefix.dilationTrace
theorem rescaling : PrefixLawsSpec.rescaling.{v} := CodingScale.rescale

private theorem stableConull {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type w} [Countable ι] (operation : ι → Ω → Ω)
    (hMeasurable : ∀ i, Measurable (operation i))
    (hOperationAE : ∀ (i) {p : Ω → Prop}, (∀ᵐ x ∂μ, p x) → ∀ᵐ x ∂μ, p (operation i x))
    {C : Set Ω} (hmC : MeasurableSet C) (hC : ∀ᵐ x ∂μ, x ∈ C) :
    ∃ B : Set Ω, MeasurableSet B ∧ (∀ᵐ x ∂μ, x ∈ B) ∧ B ⊆ C ∧
      ∀ i, MapsTo (operation i) B B := by
  let evaluate (steps : List ι) : Ω → Ω :=
    steps.foldr (fun i f => f ∘ operation i) id
  have hEvalMeasurable (steps : List ι) : Measurable (evaluate steps) := by
    induction steps with
    | nil => exact measurable_id
    | cons i next ih => exact ih.comp (hMeasurable i)
  have hEvalAE (steps : List ι) : ∀ᵐ x ∂μ, evaluate steps x ∈ C := by
    induction steps with
    | nil => exact hC
    | cons i next ih => exact hOperationAE i ih
  let B := ⋂ steps, evaluate steps ⁻¹' C
  have hB : ∀ᵐ x ∂μ, x ∈ B := (ae_all_iff.mpr hEvalAE).mono
    fun _ hx => mem_iInter.mpr hx
  refine ⟨B, MeasurableSet.iInter (fun steps => hEvalMeasurable steps hmC), hB,
    fun x hx => mem_iInter.mp hx [], ?_⟩
  intro i x hx
  exact mem_iInter.mpr fun steps => mem_iInter.mp hx (i :: steps)

theorem simultaneousConull : PrefixLawsSpec.simultaneousConull.{v, w} := by
  classical
  intro Ω mΩ P ι _ A hA
  let Q := P.toPrefixData
  let μ := Q.reference
  let reverseDilation (a : ℕ+) := inverse Q a (P.dilationInverse a)
  have hInverse (a : ℕ+) := (CodingRaw.inverseNonsingular Q a (P.dilation_law a)
    (P.dilationInverse a)).2
  have hInverseAE (a : ℕ+) {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) :
      ∀ᵐ x ∂μ, p (reverseDilation a x) := by
    apply ae_of_ae_restrict_of_ae_restrict_compl (Q.phase a)
    · exact (hInverse a).ae hp
    · refine ((ae_restrict_iff' (CodingModel.measurable_phase Q a).compl).mpr ?_)
      filter_upwards [hp] with x hx hphase
      simpa only [reverseDilation, inverse, dite_eq_right hphase] using hx
  let operation : ℤ ⊕ (ℕ+ ⊕ ℕ+) → Ω → Ω
    | .inl i => shift P i
    | .inr (.inl a) => Q.D a
    | .inr (.inr a) => reverseDilation a
  have hMeasurable (i) : Measurable (operation i) := by
    rcases i with i | (a | a)
    · exact (CodingObservable.shift_preserves P i).2.measurable
    · exact Q.measurable_D a
    · exact (hInverse a).measurable
  have hOperationAE (i) {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) :
      ∀ᵐ x ∂μ, p (operation i x) := by
    rcases i with i | (a | a)
    · exact (CodingObservable.shift_preserves P i).2.quasiMeasurePreserving.ae hp
    · exact (CodingRaw.dilationNonsingular Q a (P.dilation_law a)).2.ae hp
    · exact hInverseAE a hp
  have hAll : ∀ᵐ x ∂μ, ∀ j, x ∈ A j := ae_all_iff.mpr hA
  obtain ⟨C, hC, hmC, hCA⟩ := hAll.exists_measurable_mem
  obtain ⟨B, hmB, hB, hBC, hStable⟩ := stableConull operation hMeasurable hOperationAE hmC hC
  refine ⟨B, hmB, hB, fun t => (CodingModel.prefix_absolutelyContinuous Q t).ae_le hB,
    fun j x hx => hCA x (hBC hx) j,
    fun i => hStable (.inl i), fun a => hStable (.inr (.inl a)), ?_⟩
  intro a x hx
  exact hStable (.inr (.inr a)) hx.1

end
end ComplexShiftLimits.Companion.PrefixLaws
