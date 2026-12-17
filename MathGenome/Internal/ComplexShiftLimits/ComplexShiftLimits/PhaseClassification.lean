import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseClassification
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingRealization

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

open ShiftSpec PhaseModelSpec PhaseClassificationSpec

theorem phaseClassificationMarkedNecessity : phaseClassificationMarkedNecessityStatement := by
  intro f N X hX
  simp only [ShiftSpec.IsOrdinaryShiftLimitAlong, phaseExtension f] at hX
  obtain ⟨σ, a, hσ, _, ha, hXeq, hmarked, _⟩ := phaseNecessity f N X hX
  exact ⟨σ, a, hσ, ha, hXeq, hmarked⟩

theorem phaseClassificationMarkedRealization : phaseClassificationMarkedRealizationStatement := by
  classical
  intro a ha
  cases a with
  | haar =>
    let : IsProbabilityMeasure (RandomRootsSpec.law none) := by
      unfold RandomRootsSpec.law
      infer_instance
    obtain ⟨x, hx⟩ := almostSureHaar.exists
    let N : ℕ → Positive := fun j => ⟨j + 1, Nat.succ_pos j⟩
    have hN : Tendsto N atTop atTop :=
      tendsto_atTop.2 fun B =>
        (eventually_ge_atTop (B : ℕ)).mono fun j hj => hj.trans (Nat.le_succ j)
    exact ⟨ShiftSpec.ofPrimeValues x, N, tendsto_PNat_val_atTop_atTop.comp hN, hx.comp hN⟩
  | fixed r χ w t η =>
    obtain ⟨hw, N, hN, hcentre⟩ := ha
    obtain ⟨f, _, hmarked⟩ := fixedRealization r χ w t η N hw hN hcentre
    exact ⟨f, N, hmarked⟩
  | moving r χ w d β ρ =>
    have hS (B : Positive) : ∃ N ∈ (Set.univ : Set Positive), B < N :=
      ⟨⟨(B : ℕ) + 1, Nat.succ_pos _⟩, Set.mem_univ _, Nat.lt_succ_self _⟩
    obtain ⟨f, N, _, _, _, hmarked⟩ :=
      MovingRealization.realization r χ w d β ρ ha Set.univ hS ∅ (fun _ => 1)
    exact ⟨f, N, hmarked⟩

theorem phaseClassificationAllFixedCentres : phaseClassificationAllFixedCentresStatement :=
  allFixedCentres

theorem phaseClassification : phaseClassificationStatement := by
  ext X
  constructor
  · rintro ⟨f, N, hX⟩
    obtain ⟨_, a, _, ha, heq, _⟩ := phaseClassificationMarkedNecessity f N X hX
    exact ⟨a, ha, heq⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨f, N, hmarked⟩ := phaseClassificationMarkedRealization a ha
    refine ⟨f, N, ?_⟩
    simp only [ShiftSpec.IsOrdinaryShiftLimitAlong, phaseExtension f]
    refine ⟨hmarked.1, ?_⟩
    change Tendsto (fun j => ShiftSpec.empiricalLaw f.circleExtend (N j))
      atTop (𝓝 (phaseModelLaw a))
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hmarked.2 continuous_snd.snd
    change Tendsto (fun j => (markedEmpiricalLaw f.circleExtend (N j)).map (fun x => x.2.2))
      atTop (𝓝 (phaseModelLaw a)) at h
    have hm (j : ℕ) := markedMarginal f.circleExtend (N j)
    simpa only [hm] using h

end ComplexShiftLimits
