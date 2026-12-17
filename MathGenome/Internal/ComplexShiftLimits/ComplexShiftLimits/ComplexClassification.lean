import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexClassification
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexRealization

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

open ComplexClassificationSpec
open PhaseModelSpec (MarkedPhaseSample PhasePath)
open ComplexNecessitySpec (badPrimeSet goodPrimeLogs)

set_option backward.isDefEq.respectTransparency false in
private theorem poweredPhaseResidue (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle) :
    (poweredPhaseMarkedLaw χ w ν ρ : Measure MarkedPhaseSample).map Prod.fst =
      residueHaar := by
  unfold poweredPhaseMarkedLaw PhaseModelSpec.poweredPhaseMarkedLaw
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst (measurablePoweredPhaseSample χ w)]
  change (residueHaar.prod ((ν : Measure (ℝ × PhasePath)).prod
    (ShiftLimits.ProcessSpec.iid ρ : Measure PhasePath))).map Prod.fst = residueHaar
  simp

private theorem liftPhaseResidue (r : Positive) (μ : MarkedLaw Circle) :
    (liftMarkedPhase r μ : Measure MarkedPhaseSample).map Prod.fst =
      (μ : Measure MarkedPhaseSample).map Prod.fst := by
  have h := congrArg (fun ν : ProbabilityMeasure (ProfiniteInt × ℝ) =>
    (ν : Measure (ProfiniteInt × ℝ)).map Prod.fst) (liftMarkedPhaseMarks r μ)
  have hm : Measurable (fun x : MarkedPhaseSample => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hm, Function.comp_def] using h

set_option backward.isDefEq.respectTransparency false in
private theorem phaseModelResidue (phase : PhaseModelData) :
    (phaseModelMarkedLaw phase : Measure MarkedPhaseSample).map Prod.fst = residueHaar := by
  cases phase with
  | haar => simp [PhaseModelSpec.phaseModelMarkedLaw]
  | fixed =>
      unfold phaseModelMarkedLaw PhaseModelSpec.phaseModelMarkedLaw
      rw [liftPhaseResidue, poweredPhaseResidue]
  | moving =>
      unfold phaseModelMarkedLaw PhaseModelSpec.phaseModelMarkedLaw
      rw [liftPhaseResidue, poweredPhaseResidue]


theorem complexClassificationNecessity : complexClassificationNecessityStatement := by
  intro f N X hf hlim hX
  obtain ⟨ha, hmass, hpos, ℓ, phase, raw, σ, hℓ, hσ, hp, hraw, heq, hmarked, hmodel⟩ :=
    complexNecessity f N X hf hlim hX
  exact ⟨ha, hmass, hpos, ℓ, phase, hℓ, hp, hmodel⟩

theorem complexModelLiveProbability : complexModelLiveProbabilityStatement := by
  intro B a ℓ phase hadm
  obtain ⟨hd, hp⟩ := RadialSeries.liveDensity B hadm.1.1
  refine ⟨?_, hp⟩
  rw [← hd]
  let μ := phaseModelMarkedLaw phase
  let read : MarkedPhaseSample → Path ℂ := fun x => complexWord B a ℓ x.1 x.2.2
  have hm : Measurable read :=
    (measurable_snd.comp measurable_snd).comp (measurableComplexMarkedWord B a ℓ)
  have hset : MeasurableSet {x : Path ℂ | x 0 ≠ 0} :=
    ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton 0)).compl
  have hevent : read ⁻¹' {x : Path ℂ | x 0 ≠ 0} = Prod.fst ⁻¹' radialLiveSet B := by
    ext x
    change complexWord B a ℓ x.1 x.2.2 0 ≠ 0 ↔ x.1 ∈ radialLiveSet B
    rw [complexWordNeZeroIff]
    simp [ResidueSpec.translate, ResidueSpec.diagonal]
  change (((μ : Measure MarkedPhaseSample).map (ComplexModelSpec.complexMarkedWord B a ℓ)).map
    (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.2)).real {x | x 0 ≠ 0} = _
  have hproj : Measurable (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.2) :=
    measurable_snd.comp measurable_snd
  rw [measureReal_def, measureReal_def, Measure.map_map hproj (measurableComplexMarkedWord B a ℓ)]
  change ((μ : Measure MarkedPhaseSample).map read {x | x 0 ≠ 0}).toReal = _
  rw [Measure.map_apply hm hset, hevent, ← Measure.map_apply measurable_fst
    (measurableRadialLiveSet B), phaseModelResidue]

theorem complexClassificationRealization : complexClassificationRealizationStatement := by
  intro B a ℓ phase hadm
  obtain ⟨f, N, hf, hdata, hN, hmarked⟩ := complexRealization B a ℓ phase hadm
  refine ⟨f, N, hf, hdata, hN, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmarked continuous_snd.snd
  exact h.congr (fun j => markedMarginal (extend f) (N j))

theorem complexClassification : complexClassificationStatement := by
  intro X
  constructor
  · rintro ⟨f, N, hf, hlim⟩
    by_cases hX : X = zeroComplexLaw
    · exact ⟨.zero, trivial, hX⟩
    obtain ⟨ha, hmass, hpos, ℓ, phase, hℓ, hp, hmodel⟩ :=
      complexClassificationNecessity f N X hf hlim hX
    exact ⟨.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ phase, ⟨ha, hp⟩, hmodel⟩
  · rintro ⟨model, hadm, rfl⟩
    cases model with
    | zero =>
        let N (j : ℕ) : Positive := ⟨j + 1, Nat.succ_pos j⟩
        have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop := tendsto_add_atTop_nat 1
        have hN' : Tendsto N atTop atTop :=
          tendsto_atTop.2 fun K => hN.eventually_ge_atTop K.val
        exact ⟨fun _ => 0, N, fun _ _ => by simp, hN, zeroComplexRealization.comp hN'⟩
    | nonzero B a ℓ phase =>
        obtain ⟨f, N, hf, hdata, hlim⟩ := complexClassificationRealization B a ℓ phase hadm
        exact ⟨f, N, hf, hlim⟩

end ComplexShiftLimits
