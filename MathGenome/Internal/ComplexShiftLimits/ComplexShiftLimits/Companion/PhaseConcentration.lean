import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PhaseConcentration
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.UnknownPhases
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits.Companion.PhaseConcentration

open Filter MeasureTheory
open OrdinaryV89
open CodingBackgroundSpec CodingModelSpec CodingObservableSpec CodingPhaseSpec
open CodingPhaseSingleSpec CodingTableSpec CodingTestsSpec

noncomputable section

universe u

theorem backgroundLaw : PhaseConcentrationSpec.backgroundLawStatement.{u} :=
  ShiftLimits.Coding.UnknownPhases.backgroundLaw

theorem first : PhaseConcentrationSpec.firstStatement.{u} :=
  ShiftLimits.Coding.UnknownPhases.first

theorem pair : PhaseConcentrationSpec.pairStatement.{u} :=
  ShiftLimits.Coding.UnknownPhases.pair

theorem cross : PhaseConcentrationSpec.crossStatement.{u} := by
  intro Ω _ M V κ hk hk' B hB E hE ε hε
  filter_upwards [ShiftLimits.Coding.UnknownPhases.cross V κ hk hk' B hB E hE ε hε,
    CodingFamilies.nonempty κ hk hk' B hB] with N hcross hfamilies
  intro hN a T A A' hne d hd hdE
  exact ⟨hfamilies.2 a (.inr (.inr A')), hcross hN a T A A' hne d hd hdE _⟩

open private final_eq lastLevel_ne from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhase in
theorem weighted : PhaseConcentrationSpec.weightedStatement.{u} := by
  intro Ω _ M V κ hk hk' B hB ε hε
  filter_upwards [ShiftLimits.Coding.UnknownPhases.weighted V κ hk hk' B hB ε hε,
    CodingFamilies.nonempty κ hk hk' B hB] with N hweighted hfamilies
  intro hN a C A
  dsimp only
  rw [show CodingTableSpec.D a (CodingPropagationSpec.lastLevel hk) = finalFamily a
    from final_eq hk hk' a]
  have hA : (FamilyAt B a A).Nonempty := hfamilies.2 a (.inr (.inr A))
  have hD : (finalFamily a).Nonempty := by
    rw [← show CodingTableSpec.D a (CodingPropagationSpec.lastLevel hk) = finalFamily a
      from final_eq hk hk' a]
    exact hfamilies.2 a (.inr (.inl ⟨CodingPropagationSpec.lastLevel hk,
      lastLevel_ne κ hk hk'⟩))
  exact ⟨hA, hD, hweighted hN a C A hA hD⟩

theorem firstLarge : PhaseConcentrationSpec.firstLargeStatement.{u} := by
  intro Ω _ M V κ hk hk' B hB E hE H hH ε hε
  filter_upwards [CodingPhaseSingle.singlePhase V κ hk hk' B hB E hE H hH ε hε] with N h
  intro hN a T A d hd hdE f hf hb
  exact h hN a T A ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _) d hd hdE f
    (fun v i => (hf v i).mono (sup_le_sup le_sup_left le_rfl) le_rfl) hb

theorem fixedTail : PhaseConcentrationSpec.fixedTailStatement :=
  CodingPhaseSingle.fixedTail

open private phases_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhaseSingle in
theorem backgroundTail : PhaseConcentrationSpec.backgroundTailStatement.{u} := by
  intro κ hk hk' B hB E hE H hH
  obtain ⟨c, hc, htail⟩ := CodingPhaseSingle.fixedTail κ hk hk' B hB E hE H hH
  refine ⟨c, hc, ?_⟩
  filter_upwards [htail, CodingPhaseSingle.revealedLaw κ hk hk' B hB] with N ht hl
  intro a A d hdE β f hf Ω mΩ P T S hS
  dsimp only
  let F := FamilyAt B a A
  let μ := P.M (longCutoff a T)
  let K : Set (Values F) := {α |
    (N : ℝ) ^ (-1 / 8 : ℝ) < |(∑ v : ↥F, phaseDifference β (α v) (f v)) / (F.card : ℝ)|}
  have hK : MeasurableSet K := MeasurableSet.of_discrete
  have hbg : initialInformation P a ≤ background P a ∅ := le_sup_left
  have hS' : MeasurableSet[background P a ∅] S := hbg _ hS
  have hmap := hl a A ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _) P T S hS'
  have hprob : phaseLaw F K ≤
      ENNReal.ofReal (2 * Real.exp (-c * (scale a : ℝ) / ((N : ℝ) * Real.log (scale a : ℝ)))) := by
    have : IsProbabilityMeasure (phaseLaw F) := by
      unfold phaseLaw
      have (v : ↥F) : Nonempty (Fin v.val.val) := ⟨⟨0, v.val.property.pos⟩⟩
      infer_instance
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top (phaseLaw F) K)]
    exact ENNReal.ofReal_le_ofReal (ht a A d hdE β f hf)
  calc
    μ (S ∩ phases P F ⁻¹' K) = μ S * phaseLaw F K := by
      have he := congrArg (fun ν : Measure (Values F) => ν K) hmap
      change (Measure.map (phases P F) (μ.restrict S)) K = (μ S • phaseLaw F) K at he
      rw [Measure.map_apply (phases_measurable P F) hK,
        Measure.restrict_apply ((phases_measurable P F) hK), Measure.smul_apply] at he
      simpa [Set.inter_comm, smul_eq_mul] using he
    _ ≤ _ := mul_le_mul' le_rfl hprob

end

end ComplexShiftLimits.Companion.PhaseConcentration
