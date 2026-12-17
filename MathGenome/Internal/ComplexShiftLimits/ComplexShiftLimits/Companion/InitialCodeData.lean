import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScale

open MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.InitialCodeData

open InitialCodeDataSpec

noncomputable section

abbrev completedPrefix : completedPrefixType := @CodingSeedSpec.completedPrefix
abbrev decoderInformation : decoderInformationType := @CodingSeedSpec.decoderInformation
abbrev messageEntropy : messageEntropyType := @CodingSeedSpec.messageEntropy
abbrev weightedError : weightedErrorType := @CodingSeedSpec.weightedError
abbrev Seed : seedType := @CodingSeedSpec.Seed
abbrev Seed.rho : rhoType := @CodingSeedSpec.Seed.rho
abbrev Seed.K₀ : entropyType := @CodingSeedSpec.Seed.K₀
abbrev HasSeeds : hasSeedsType := @CodingSeedSpec.HasSeeds

theorem completedPrefix_apply : completedPrefixApply :=
  CodingSeed.completedPrefix_apply

theorem completedPrefix_probability : completedPrefixProbability :=
  CodingSeed.completedPrefix_probability

theorem decoderInformation_le_completed : decoderInformationLeCompleted :=
  CodingSeed.decoderInformation_le_completed

private theorem extendBoundedWord {Ω : Type*} [MeasurableSpace Ω]
    {A : Set Ω} (hA : MeasurableSet A) {n : ℕ} {Y : A → Fin n → ℝ}
    (hY : Measurable Y) (hbound : ∀ x i, |Y x i| ≤ 1) :
    ∃ Z : Ω → Fin n → ℝ, Measurable Z ∧
      (∀ x : A, Z x = Y x) ∧ (∀ x i, |Z x i| ≤ 1) := by
  classical
  let coePrefix : A → Ω := Subtype.val
  have hemb : MeasurableEmbedding coePrefix := MeasurableEmbedding.subtype_coe hA
  let zeroWord : Ω → Fin n → ℝ := fun _ _ => 0
  let Z := Function.extend coePrefix Y zeroWord
  have hZ : Measurable Z := hemb.measurable_extend hY measurable_const
  have hagree (x : A) : Z (coePrefix x) = Y x :=
    hemb.injective.extend_apply _ _ x
  refine ⟨Z, hZ, hagree, ?_⟩
  intro x i
  by_cases hx : x ∈ A
  · change |Z (coePrefix ⟨x, hx⟩) i| ≤ 1
    rw [hagree]
    exact hbound ⟨x, hx⟩ i
  · have hzero : Z x = zeroWord x :=
      Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ => hx (hy ▸ y.property))
    rw [hzero]
    simp [zeroWord]

theorem extendPrefixDecoder : InitialCodeDataSpec.extendPrefixDecoder := by
  intro Ω mΩ P t F k n C Y hY hbound
  let A := P.cutoffEvent t
  have htInvariant : MeasurableSet[P.invariant] A := by
    change MeasurableSet[P.invariant] (P.u ⁻¹' Set.Iic t.val)
    exact (CodingInvariant.invariantTime P) measurableSet_Iic
  have ht : MeasurableSet[CodingSeedSpec.decoderInformation P F C] A := by
    have hle : P.invariant ≤ CodingSeedSpec.decoderInformation P F C :=
      le_sup_left.trans le_sup_left
    exact hle _ htInvariant
  obtain ⟨Z, hZ, hagree, hZbound⟩ :=
    @extendBoundedWord Ω (CodingSeedSpec.decoderInformation P F C) A ht n Y hY hbound
  exact ⟨Z, Measurable.eventuallyMeasurable hZ, hagree, hZbound⟩

theorem normalizeSeedPrefix : InitialCodeDataSpec.normalizeSeedPrefix := by
  intro Ω mΩ P O η s
  exact CodingScale.rescale P s.T₀.val s.T₀.property

end

end ComplexShiftLimits.Companion.InitialCodeData
