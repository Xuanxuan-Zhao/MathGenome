import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedCodeData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

open Filter MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.WeightedCodeData

open CodingCodeSpec (blockType blockWeightType blockRealType errorType absoluteErrorType
  entropySavingType asymptoticDataType codeType)

noncomputable section

abbrev Block : blockType := @CodingCodeSpec.Block
abbrev blockWeight : blockWeightType := @CodingCodeSpec.blockWeight
abbrev cutoffMass : blockRealType := @CodingCodeSpec.cutoffMass
abbrev messageEntropy : blockRealType := @CodingCodeSpec.messageEntropy
abbrev error : errorType := @CodingCodeSpec.error
abbrev absoluteError : absoluteErrorType := @CodingCodeSpec.absoluteError
abbrev entropySaving : entropySavingType := @CodingCodeSpec.entropySaving
abbrev asymptoticData : asymptoticDataType := @CodingCodeSpec.asymptoticData
abbrev squaredCode : codeType := @CodingCodeSpec.squaredCode
abbrev absoluteCode : codeType := @CodingCodeSpec.absoluteCode

theorem prefixBorelVersion : WeightedCodeDataSpec.prefixBorelVersionStatement := by
  classical
  intro Ω _ P T β _ _ b f hf
  have hcut : MeasurableSet (P.cutoffEvent T) :=
    measurableSet_Iic.preimage P.measurable_u
  have hprefix : ∀ᵐ x ∂P.M T, x ∈ P.cutoffEvent T := by
    have hr := CodingRaw.prefixDensity P T T le_rfl
    rw [div_self T.property.ne', ENNReal.ofReal_one, one_smul] at hr
    rw [hr]
    exact ae_restrict_mem hcut
  obtain ⟨g, hg, hfg⟩ := hf.aemeasurable
  refine ⟨(P.cutoffEvent T).piecewise g (fun _ => b),
    hg.piecewise hcut measurable_const, ?_, ?_⟩
  · filter_upwards [hfg, hprefix] with x hx hxt
    simpa only [Set.piecewise, ite_eq_left hxt] using hx
  · intro x hx
    have hxt : x ∉ P.cutoffEvent T := not_le_of_gt hx
    simp [Set.piecewise, hxt]

private theorem readable_of_ae_eq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {m : MeasurableSpace Ω}
    {C C' : Ω → α} {B B' : Ω → β} (hC : C =ᵐ[μ] C') (hB : B =ᵐ[μ] B')
    (h : EventuallyMeasurable (m ⊔ MeasurableSpace.comap C inferInstance) (ae μ) B) :
    EventuallyMeasurable (m ⊔ MeasurableSpace.comap C' inferInstance) (ae μ) B' := by
  have hle : m ⊔ MeasurableSpace.comap C inferInstance ≤
      eventuallyMeasurableSpace (m ⊔ MeasurableSpace.comap C' inferInstance) (ae μ) := by
    apply sup_le
    · exact le_sup_left.trans le_eventuallyMeasurableSpace
    · exact measurable_iff_comap_le.mp
        ((measurable_iff_comap_le.mpr le_sup_right).eventuallyMeasurable_of_eventuallyEq hC)
  have hB₀ : EventuallyMeasurable (m ⊔ MeasurableSpace.comap C' inferInstance) (ae μ) B :=
    fun _ hs => by
      obtain ⟨t, ht, heq⟩ := h hs
      exact EventuallyMeasurableSet.congr (hle t ht) heq
  exact hB₀.congr hB.symm

theorem blockBorelVersions : WeightedCodeDataSpec.blockBorelVersionsStatement := by
  classical
  intro Ω _ P N D
  let : IsProbabilityMeasure (P.M D.T) := P.probability D.T
  have hΩ : Nonempty Ω := by
    by_contra! h
    have hEmpty : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    exact one_ne_zero ((measure_univ (μ := P.M D.T)).symm.trans (by rw [hEmpty, measure_empty]))
  obtain ⟨C, hC, hCC, _⟩ := prefixBorelVersion P.toPrefixData D.T
    (D.C (Classical.choice hΩ)) D.C
    (fun _ hs => (D.measurable_C hs).mono_ac
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData D.T))
  obtain ⟨g, hg, hBg, _⟩ := prefixBorelVersion P.toPrefixData D.T
    (fun _ => 0) D.B (CodingCode.word_nullMeasurable D)
  let s : Set Ω := {x | ∀ i, |g x i| ≤ 1}
  have hs : MeasurableSet s := by
    have heq : s = ⋂ i : Fin (N : ℕ), (fun x => |g x i|) ⁻¹' Set.Iic 1 := by
      ext x
      simp [s]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_Iic.preimage (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hg)))
  let B := s.piecewise g (fun _ _ => 0)
  have hBB : D.B =ᵐ[P.M D.T] B := by
    filter_upwards [hBg] with x hx
    have hxs : x ∈ s := by
      change ∀ i, |g x i| ≤ 1
      rw [← hx]
      exact D.bounded_B x
    simpa only [B, Set.piecewise, ite_eq_left hxs] using hx
  refine ⟨C, B, hC, hg.piecewise hs measurable_const, hCC, hBB, ?_,
    readable_of_ae_eq hCC hBB D.readable_B⟩
  intro x i
  by_cases hx : x ∈ s
  · simpa only [B, Set.piecewise, ite_eq_left hx] using hx i
  · simp [B, hx]

end

end ComplexShiftLimits.Companion.WeightedCodeData
