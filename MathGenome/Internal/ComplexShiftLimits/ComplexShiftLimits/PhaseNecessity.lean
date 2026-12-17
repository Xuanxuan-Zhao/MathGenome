import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftWithResidues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseRepresentation
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ComplexShiftLimits

noncomputable section

open ShiftSpec (Positive Path Phase ProcessLaw MarkedLaw IsShiftLimitAlong IsMarkedShiftLimitAlong
  markedEmpiricalLaw extend uniformPrefix)
open ShiftLimits.ProcessSpec (Stationary shiftedRow iid circleHaar pairPaths)
open PhaseModelSpec (PhaseModelData phaseModelRootOrder IsAdmissiblePhaseModel fixedPhaseCentre
  phaseModelLaw phaseModelMarkedLaw poweredPhaseMarkedLaw liftMarkedPhase)
open ResidueSpec (ProfiniteInt ModelCharacter AdmissiblePhase characterStar localFactor
  localFactorPath centreRotation residueHaar)
open ApproximationSpec (IsExactPretence IsFixedCharacterApproximation movingResidual)
open PolynomialSpec (fixedPhasePositionLaw polynomialPhasePositionLaw HasPolynomialScale)
open PowerIndexSpec (powerIndex)
open PowerLiftSpec (powerPath)
open BackgroundJoiningSpec (Marks)
open LiftWithResiduesSpec (markedSample)
open private continuous_collect continuous_expand collect_expandedEmpiricalLaw
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private stationary_image from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftWithResidues
open private probabilityMapComp probabilityMapId probabilityMapAssoc from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
open private positionMeasure_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
open private prefix_initial_tendsto weak_map_with_boundary from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

local instance : BorelSpace Marks := Prod.borelSpace
local instance : BorelSpace (Path (Circle × Unit)) := Pi.borelSpace
local instance : BorelSpace (Path (Circle × (Unit × Marks))) := Pi.borelSpace
local instance : BorelSpace (Path (Circle × Circle)) := Pi.borelSpace
local instance : BorelSpace (Path (Circle × (Circle × Circle))) := Pi.borelSpace
local instance : BorelSpace (Path (Circle × ((Circle × Circle) × Marks))) := Pi.borelSpace
local instance : BorelSpace (Path (Circle × (Circle × (Circle × Marks)))) := Pi.borelSpace
local instance : BorelSpace (Path (Circle × Marks)) := Pi.borelSpace
local instance : BorelSpace (Path (Unit × Marks)) := Pi.borelSpace

private theorem measurable_markedSampleMap {F : Type} [MeasurableSpace F] :
    Measurable (fun p : Path (F × Marks) × Path Circle => markedSample p.1 p.2) := by
  unfold markedSample
  fun_prop

private theorem markedSubsequence {E F : Type} [TopologicalSpace E] [PolishSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [CompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : ℕ → Path (E × F)) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ (σ : ℕ → ℕ) (μ : MarkedLaw (E × F)), StrictMono σ ∧
      IsMarkedShiftLimitAlong (a ∘ σ) (N ∘ σ) μ := by
  let : BorelSpace Marks := Prod.borelSpace
  let : BorelSpace (E × (F × Marks)) := Prod.borelSpace
  obtain ⟨ν, σ, hσ, hν⟩ := probabilityMeasureSubsequence
    (fun j => BackgroundJoining.expandedEmpiricalLaw (a j) (N j))
  refine ⟨σ, ν.map BackgroundJoining.collect, hσ, hN.comp hσ.tendsto_atTop, ?_⟩
  simpa only [Function.comp_apply, collect_expandedEmpiricalLaw] using
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν continuous_collect)

private def mapMarked {E F : Type} (f : E → F) :
    (ProfiniteInt × ℝ × Path E) → (ProfiniteInt × ℝ × Path F) :=
  fun x => (x.1, x.2.1, f ∘ x.2.2)

private theorem continuous_mapMarked {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} (hf : Continuous f) : Continuous (mapMarked f) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun i => hf.comp ((continuous_apply i).comp continuous_snd.snd)))

private theorem markedMap {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (a : Path E) (N : Positive) {f : E → F} (hf : Measurable f) :
    (markedEmpiricalLaw a N).map (mapMarked f) = markedEmpiricalLaw (f ∘ a) N :=
  probabilityMapComp _ (measurable_of_countable _)
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (Measurable.of_eval fun i => hf.comp ((measurable_pi_apply i).comp measurable_snd.snd))))

private theorem markedObservation (a : ℕ → Path Circle) (N : ℕ → Positive)
    (μ : MarkedLaw Circle) (X : ProcessLaw Circle)
    (hμ : IsMarkedShiftLimitAlong a N μ) (hX : IsShiftLimitAlong a N X) :
    μ.map (fun x => x.2.2) = X := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 continuous_snd.snd
  change Tendsto (fun j => (markedEmpiricalLaw (a j) (N j)).map (fun x => x.2.2)) atTop _ at h
  have hm (j : ℕ) := ComplexShiftLimits.markedMarginal (a j) (N j)
  simp only [hm] at h
  exact tendsto_nhds_unique h hX.2

private theorem retainOrdinary {a : ℕ → Path Circle} {N : ℕ → Positive}
    {X : ProcessLaw Circle} (h : IsShiftLimitAlong a N X) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsShiftLimitAlong (a ∘ σ) (N ∘ σ) X :=
  ⟨h.1.comp hσ.tendsto_atTop, h.2.comp hσ.tendsto_atTop⟩

private theorem powerExtend (f : Phase) (r : ℕ) :
    powerPath r f.circleExtend = extend (fun m => (f ^ r) (m : ℕ)) := by
  rw [← ComplexShiftLimits.phaseExtension f]
  funext h
  by_cases hh : 0 < h <;> simp [PowerLiftSpec.powerPath, ShiftSpec.extend, hh]

private theorem markedResiduePosition (a : ℕ → Path Circle) (N : ℕ → Positive)
    (μ : MarkedLaw Circle) (h : IsMarkedShiftLimitAlong a N μ) :
    μ.map (fun x => (x.1, x.2.1)) = ResidueSamplingSpec.residuePositionLaw := by
  have hc : Continuous (fun x : PhaseModelSpec.MarkedPhaseSample => (x.1, x.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hc
  have he (j : ℕ) :
      (markedEmpiricalLaw (a j) (N j)).map (fun x => (x.1, x.2.1)) =
        ResidueSamplingSpec.residuePositionEmpirical (N j) :=
    probabilityMapComp _ (measurable_of_countable _) hc.measurable
  simp only [he] at ht
  exact tendsto_nhds_unique ht (ResidueSampling.residuePosition N h.1)

private theorem extractHaar (f : Phase) (N : ℕ → Positive) (X : ProcessLaw Circle)
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) N X) (hr : powerIndex X = 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ) (phaseModelMarkedLaw .haar) := by
  let a (_ : ℕ) (i : ℤ) := (f.circleExtend i, ())
  obtain ⟨σ, μ, hσ, hμ⟩ := markedSubsequence a N hX.1
  let joint := BackgroundJoining.expandedLaw μ
  let obs (x : Path (Circle × (Unit × Marks))) : Path Circle := fun i => (x i).1
  let bg (x : Path (Circle × (Unit × Marks))) : Path (Unit × Marks) := fun i => (x i).2
  let mark (x : PhaseModelSpec.MarkedPhaseSample) : ProfiniteInt × ℝ := (x.1, x.2.1)
  have ho : Continuous obs := by fun_prop
  have hb : Continuous bg := by fun_prop
  have hm : Continuous mark := by fun_prop
  have hlim : IsMarkedShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ)
      (μ.map (mapMarked Prod.fst)) :=
    ⟨hμ.1, by
      have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
        (continuous_mapMarked (E := Circle × Unit) continuous_fst)
      simpa only [markedMap _ _ measurable_fst, Function.comp_def, a] using h⟩
  have he : joint.map obs = X := by
    change (μ.map (BackgroundJoining.expand (E := Circle) (F := Unit))).map obs = X
    rw [probabilityMapComp _ continuous_expand.measurable ho.measurable]
    have eq := markedObservation _ _ _ X hlim (retainOrdinary hX hσ)
    rwa [probabilityMapComp _ (continuous_mapMarked (E := Circle × Unit) continuous_fst).measurable
      continuous_snd.snd.measurable] at eq
  have hz : EntropySpec.processEntropy (joint.map bg) = 0 := by
    apply BackgroundJoining.backgroundEntropyZero (a ∘ σ) (N ∘ σ) μ hμ
    have h := constantPathEntropyZero ((joint.map bg).map (fun x => (x 0).1))
    convert h using 2
    rw [probabilityMapComp _ (by fun_prop) (by fun_prop)]
    rfl
  obtain ⟨hstat, hcollect⟩ := BackgroundJoining.expandedStationary _ _ _ hμ
  have hhaar := (haarWithResidues (F := Unit) joint hstat hz (he.symm ▸ hr)).2
  have hmobs : joint.map (fun x => markedSample (bg x) (obs x)) = μ.map (mapMarked Prod.fst) := by
    rw [← hcollect, probabilityMapComp _ continuous_collect.measurable
      (continuous_mapMarked (E := Circle × Unit) continuous_fst).measurable]
    rfl
  change (joint.map (fun x => markedSample (bg x) (obs x))).toMeasure = _ at hhaar
  rw [hmobs] at hhaar
  let bm (b : Path (Unit × Marks)) : ProfiniteInt × ℝ := ((b 0).2.1, (b 0).2.2)
  have hbm : Measurable bm := by fun_prop
  have hmark : (joint.map bg).map bm = ResidueSamplingSpec.residuePositionLaw := by
    rw [probabilityMapComp _ hb.measurable hbm]
    have h := markedResiduePosition _ _ _ hlim
    rw [← hmobs] at h
    have hh : Measurable (fun x => markedSample (bg x) (obs x)) :=
      measurable_markedSampleMap.comp (hb.prodMk ho).measurable
    rw [probabilityMapComp _ hh (show Measurable (fun x : PhaseModelSpec.MarkedPhaseSample =>
      (x.1, x.2.1)) from hm.measurable)] at h
    exact h
  have hmodel : μ.map (mapMarked Prod.fst) = phaseModelMarkedLaw .haar := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hhaar]
    change ((iid circleHaar : Measure (Path Circle)).prod (joint.map bg).toMeasure).map
      ((MeasurableEquiv.prodAssoc : (ProfiniteInt × ℝ) × Path Circle ≃ᵐ _) ∘
        Prod.map bm id ∘ Prod.swap) = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hbm.prodMap measurable_id).comp measurable_swap),
      ← Measure.map_map (hbm.prodMap measurable_id) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ hbm measurable_id, Measure.map_id,
      ← ProbabilityMeasure.toMeasure_map, hmark]
    change Measure.map (⇑MeasurableEquiv.prodAssoc)
      ((residueHaar.prod ResidueSamplingSpec.positionMeasure).prod _) = _
    rw [positionMeasure_eq, Measure.prodAssoc_prod]
    rfl
  exact ⟨σ, hσ, hmodel ▸ hlim⟩


private abbrev PhasePath := Path Circle
private abbrev BackgroundPath := Path (Circle × Marks)
private abbrev phaseResidues : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩

private def modelParts (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle) :
    MarkedLaw (Circle × Circle) :=
  (phaseResidues.prod (ν.prod (iid ρ))).map fun x =>
    (x.1, x.2.1.1, fun i => (x.2.2 i, localFactorPath χ w x.1 i * x.2.1.2 i))

private theorem markedParts_measurable (χ : ModelCharacter) (w : Phase) :
    Measurable (fun x : ProfiniteInt × ((ℝ × PhasePath) × PhasePath) =>
      (x.1, x.2.1.1, fun i => (x.2.2 i, localFactorPath χ w x.1 i * x.2.1.2 i))) := by
  refine measurable_fst.prodMk (measurable_snd.fst.fst.prodMk (Measurable.of_eval fun i => ?_))
  exact ((measurable_pi_apply i).comp measurable_snd.snd).prodMk
    (((measurable_pi_apply i).comp ((measurableLocalFactorPath χ w).comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd.fst.snd))

private def modelBackground (χ : ModelCharacter) (w : Phase)
    (x : ProfiniteInt × (ℝ × PhasePath)) : BackgroundPath :=
  fun i => (localFactorPath χ w x.1 i * x.2.2 i, ResidueSpec.translate i x.1,
    Set.projIcc 0 1 zero_le_one x.2.1)

private theorem measurable_modelBackground (χ : ModelCharacter) (w : Phase) :
    Measurable (modelBackground χ w) := by
  refine Measurable.of_eval fun i => ?_
  exact (((measurable_pi_apply i).comp ((measurableLocalFactorPath χ w).comp measurable_fst)).mul
    ((measurable_pi_apply i).comp measurable_snd.snd)).prodMk
    (((show Continuous (ResidueSpec.translate i) from continuous_id.add continuous_const).measurable.comp
      measurable_fst).prodMk (continuous_projIcc.measurable.comp measurable_snd.fst))

private theorem partsExpanded (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle) :
    (modelParts χ w ν ρ).map (fun x =>
      ((fun i => ((x.2.2 i).2, ResidueSpec.translate i x.1,
        Set.projIcc 0 1 zero_le_one x.2.1) : BackgroundPath), fun i => (x.2.2 i).1)) =
      ((phaseResidues.prod ν).map (modelBackground χ w)).prod (iid ρ) := by
  let F (x : ProfiniteInt × ℝ × Path (Circle × Circle)) : BackgroundPath × PhasePath :=
    (fun i => ((x.2.2 i).2, ResidueSpec.translate i x.1, Set.projIcc 0 1 zero_le_one x.2.1),
      fun i => (x.2.2 i).1)
  have hF : Continuous F := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact (((continuous_apply i).comp continuous_snd.snd).snd).prodMk
        (((show Continuous (ResidueSpec.translate i) from continuous_id.add continuous_const).comp
          continuous_fst).prodMk (continuous_projIcc.comp continuous_snd.fst))
    · fun_prop
  change ((phaseResidues.prod (ν.prod (iid ρ))).map _).map F = _
  rw [probabilityMapComp _ (markedParts_measurable χ w) hF.measurable,
    ← probabilityMapAssoc phaseResidues ν (iid ρ),
    probabilityMapComp _ MeasurableEquiv.prodAssoc.measurable
      (hF.measurable.comp (markedParts_measurable χ w))]
  change (((phaseResidues.prod ν).prod (iid ρ)).map (Prod.map (modelBackground χ w) id)) = _
  rw [← ProbabilityMeasure.map_prod_map _ _ (measurable_modelBackground χ w) measurable_id,
    probabilityMapId]

private theorem backgroundZero (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × PhasePath))
    (hν : (∃ t η, ν = fixedPhasePositionLaw t η) ∨
      (∃ d β, ν = polynomialPhasePositionLaw d β)) :
    EntropySpec.processEntropy ((phaseResidues.prod ν).map (modelBackground χ w)) = 0 := by
  let p (x : ProfiniteInt × (ℝ × PhasePath)) : Path ((ProfiniteInt × Circle) × ℝ) :=
    fun i => ((ResidueSpec.translate i x.1, x.2.2 i), x.2.1)
  let F (x : Path ((ProfiniteInt × Circle) × ℝ)) : BackgroundPath :=
    fun i => (localFactor χ w (x i).1.1 * (x i).1.2, (x i).1.1,
      Set.projIcc 0 1 zero_le_one (x i).2)
  have hp : Measurable p := by
    refine Measurable.of_eval fun i => ?_
    exact (((show Continuous (ResidueSpec.translate i) from continuous_id.add continuous_const).measurable.comp
      measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd.snd)).prodMk
      measurable_snd.fst
  have hlocal : Measurable (localFactor χ w) := by
    have h := (measurable_pi_apply (X := fun _ : ℤ => Circle) 0).comp
      (measurableLocalFactorPath χ w)
    simpa [Function.comp_def, ResidueSpec.localFactorPath, ResidueSpec.translate,
      ResidueSpec.diagonal] using h
  have hF : Measurable F := by
    refine Measurable.of_eval fun i => ?_
    have hi := measurable_pi_apply (X := fun _ : ℤ => (ProfiniteInt × Circle) × ℝ) i
    exact ((hlocal.comp hi.fst.fst).mul hi.fst.snd).prodMk
      (hi.fst.fst.prodMk (continuous_projIcc.measurable.comp hi.snd))
  obtain ⟨hstat, hz⟩ := markedResiduePhaseEntropyZero ν hν
  change Stationary ((phaseResidues.prod ν).map p) at hstat
  change EntropySpec.processEntropy ((phaseResidues.prod ν).map p) = 0 at hz
  have he : ((phaseResidues.prod ν).map p).map F =
      (phaseResidues.prod ν).map (modelBackground χ w) :=
    probabilityMapComp _ hp hF
  rw [← he]
  exact le_antisymm ((processEntropyFactorLe _ hstat F hF (ae_of_all _ fun _ => rfl)).trans_eq hz)
    bot_le

private theorem partsMultiply (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle) :
    (modelParts χ w ν ρ).map (mapMarked (fun p : Circle × Circle => p.2 * p.1)) =
      poweredPhaseMarkedLaw χ w ν ρ := by
  exact probabilityMapComp _ (markedParts_measurable χ w)
    (continuous_mapMarked (by fun_prop)).measurable

private theorem liftParts (f : Phase) (N : ℕ → Positive) (X : ProcessLaw Circle)
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) N X)
    (r : Positive) (hr : (r : ℕ) = powerIndex X) (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle)
    (hν : (∃ t η, ν = fixedPhasePositionLaw t η) ∨
      (∃ d β, ν = polynomialPhasePositionLaw d β))
    (a : ℕ → Path (Circle × Circle))
    (hparts : IsMarkedShiftLimitAlong a N (modelParts χ w ν ρ))
    (ha : ∀ j i, f.circleExtend i ^ (r : ℕ) = (a j i).2 * (a j i).1) :
    NoiseSpec.stabilizer ρ = {1} ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        IsMarkedShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ)
          (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ)) := by
  let rows j i := (f.circleExtend i, a j i)
  obtain ⟨σ, μ, hσ, hμ⟩ := markedSubsequence rows N hX.1
  let joint := BackgroundJoining.expandedLaw μ
  let O (x : Path (Circle × ((Circle × Circle) × Marks))) : PhasePath := fun i => (x i).1
  let G (x : Path (Circle × ((Circle × Circle) × Marks))) : PhasePath := fun i => (x i).2.1.1
  let B (x : Path (Circle × ((Circle × Circle) × Marks))) : BackgroundPath :=
    fun i => ((x i).2.1.2, (x i).2.2)
  let T (x : Path (Circle × ((Circle × Circle) × Marks))) :
      Path (Circle × (Circle × (Circle × Marks))) := fun i => (O x i, G x i, B x i)
  let τ := joint.map T
  have hO : Continuous O := by fun_prop
  have hG : Continuous G := by fun_prop
  have hB : Continuous B := by fun_prop
  have hT : Continuous T := by fun_prop
  have hin : μ.map (mapMarked Prod.snd) = modelParts χ w ν ρ := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
      (continuous_mapMarked (E := Circle × (Circle × Circle)) continuous_snd)
    simp only [markedMap _ _ measurable_snd] at h
    exact tendsto_nhds_unique h (hparts.2.comp hσ.tendsto_atTop)
  have hobs : IsMarkedShiftLimitAlong (fun _ => f.circleExtend) (N ∘ σ)
      (μ.map (mapMarked Prod.fst)) := by
    refine ⟨hμ.1, ?_⟩
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
      (continuous_mapMarked (E := Circle × (Circle × Circle)) continuous_fst)
    simpa only [markedMap _ _ measurable_fst, Function.comp_def, rows] using h
  obtain ⟨hstat, hcollect⟩ := BackgroundJoining.expandedStationary _ _ _ hμ
  have hτ : Stationary τ := stationary_image hstat hT.measurable (fun _ => rfl)
  have hBG : joint.map (fun x => (B x, G x)) =
      ((phaseResidues.prod ν).map (modelBackground χ w)).prod (iid ρ) := by
    let read (x : ProfiniteInt × ℝ × Path (Circle × Circle)) : BackgroundPath × PhasePath :=
      (fun i => ((x.2.2 i).2, ResidueSpec.translate i x.1, Set.projIcc 0 1 zero_le_one x.2.1),
        fun i => (x.2.2 i).1)
    have hread : Measurable read := by
      apply Measurable.prodMk
      · refine Measurable.of_eval fun i => ?_
        exact (((measurable_pi_apply i).comp measurable_snd.snd).snd).prodMk
          (((show Continuous (ResidueSpec.translate i) from continuous_id.add continuous_const).measurable.comp
            measurable_fst).prodMk (continuous_projIcc.measurable.comp measurable_snd.fst))
      · fun_prop
    change (μ.map (BackgroundJoining.expand (E := Circle) (F := Circle × Circle))).map
      (fun x => (B x, G x)) = _
    rw [probabilityMapComp _ continuous_expand.measurable (hB.prodMk hG).measurable,
      ← partsExpanded, ← hin]
    change _ = (μ.map (mapMarked Prod.snd)).map read
    rw [probabilityMapComp _ (continuous_mapMarked (E := Circle × (Circle × Circle))
      continuous_snd).measurable hread]
    rfl
  have hBg : joint.map B = (phaseResidues.prod ν).map (modelBackground χ w) := by
    have h := congrArg (fun m : ProbabilityMeasure (BackgroundPath × PhasePath) => m.map Prod.fst) hBG
    rwa [probabilityMapComp _ (hB.prodMk hG).measurable measurable_fst,
      ProbabilityMeasure.map_fst_prod] at h
  have hpow : μ.map (mapMarked fun x : Circle × (Circle × Circle) => x.1 ^ (r : ℕ)) =
      μ.map (mapMarked fun x : Circle × (Circle × Circle) => x.2.2 * x.2.1) := by
    have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
      (continuous_mapMarked (show Continuous (fun x : Circle × (Circle × Circle) =>
        x.1 ^ (r : ℕ)) by fun_prop))
    have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
      (continuous_mapMarked (show Continuous (fun x : Circle × (Circle × Circle) =>
        x.2.2 * x.2.1) by fun_prop))
    rw [show (fun j => (markedEmpiricalLaw ((rows ∘ σ) j) ((N ∘ σ) j)).map
        (mapMarked (fun x : Circle × (Circle × Circle) => x.1 ^ (r : ℕ)))) =
        (fun j => markedEmpiricalLaw ((fun x : Circle × (Circle × Circle) => x.1 ^ (r : ℕ)) ∘
          rows (σ j)) (N (σ j))) from funext fun j => markedMap _ _ (by fun_prop)] at h₁
    rw [show (fun j => (markedEmpiricalLaw ((rows ∘ σ) j) ((N ∘ σ) j)).map
        (mapMarked (fun x : Circle × (Circle × Circle) => x.2.2 * x.2.1))) =
        (fun j => markedEmpiricalLaw ((fun x : Circle × (Circle × Circle) => x.2.2 * x.2.1) ∘
          rows (σ j)) (N (σ j))) from funext fun j => markedMap _ _ (by fun_prop)] at h₂
    exact tendsto_nhds_unique (h₁.congr fun j => by
      congr 1
      funext i
      exact ha (σ j) i) h₂
  have hidentity : ∀ᵐ x ∂(joint : Measure _), powerPath (r : ℕ) (O x) =
      fun i => (B x i).1 * G x i := by
    -- The exact letter relation is closed, so it persists in the joint limit.
    let S : Set (ProfiniteInt × ℝ × Path (Circle × (Circle × Circle))) :=
      {x | (fun i => (x.2.2 i).1 ^ (r : ℕ)) = fun i => (x.2.2 i).2.2 * (x.2.2 i).2.1}
    have hs : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
    have hzero (j : ℕ) : (markedEmpiricalLaw (rows (σ j)) (N (σ j)) : Measure _) Sᶜ = 0 := by
      change ((uniformPrefix (N (σ j))).map (fun n : ℕ =>
        ((n : ProfiniteInt), (n : ℝ) / (N (σ j) : ℕ), shiftedRow (rows (σ j)) n))).toMeasure Sᶜ = 0
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (measurable_of_countable _) hs.measurableSet.compl]
      have : (fun n : ℕ => ((n : ProfiniteInt), (n : ℝ) / (N (σ j) : ℕ),
          shiftedRow (rows (σ j)) n)) ⁻¹' Sᶜ = (∅ : Set ℕ) := by
        ext n
        constructor
        · intro hn
          exact hn (funext (fun i => ha (σ j) ((n : ℤ) + i)))
        · exact False.elim
      rw [this, measure_empty]
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ.2 hs.isOpen_compl
    change (μ : Measure _) Sᶜ ≤ liminf
      (fun j => (markedEmpiricalLaw (rows (σ j)) (N (σ j)) : Measure _) Sᶜ) atTop at hlim
    simp only [hzero, liminf_const] at hlim
    change ∀ᵐ x ∂(μ.map (BackgroundJoining.expand (E := Circle) (F := Circle × Circle))).toMeasure,
      powerPath (r : ℕ) (O x) = fun i => (B x i).1 * G x i
    have hs' : IsClosed {x : Path (Circle × ((Circle × Circle) × Marks)) |
        powerPath (r : ℕ) (O x) = fun i => (B x i).1 * G x i} :=
      isClosed_eq (by unfold powerPath; fun_prop) (by fun_prop)
    rw [
      ProbabilityMeasure.toMeasure_map, ae_map_iff continuous_expand.measurable.aemeasurable
        hs'.measurableSet]
    exact ae_iff.mpr (nonpos_iff_eq_zero.mp hlim)
  have hrecovered (k : Circle → Circle) (hk : Measurable k) :
      joint.map (fun x => markedSample (B x) (k ∘ O x)) =
        μ.map (mapMarked (k ∘ Prod.fst)) := by
    have hm : Measurable (mapMarked (k ∘ Prod.fst) :
        (ProfiniteInt × ℝ × Path (Circle × (Circle × Circle))) → _) := by
      exact measurable_fst.prodMk (measurable_snd.fst.prodMk
        (Measurable.of_eval fun i =>
          hk.comp (((measurable_pi_apply i).comp measurable_snd.snd).fst)))
    calc
      _ = (joint.map BackgroundJoining.collect).map (mapMarked (k ∘ Prod.fst)) :=
        (probabilityMapComp _ continuous_collect.measurable hm).symm
      _ = _ := by rw [show joint.map BackgroundJoining.collect = μ from hcollect]
  have hObsLaw : joint.map O = X := by
    have hm : Measurable (fun x => markedSample (B x) (id ∘ O x)) :=
      measurable_markedSampleMap.comp (hB.prodMk hO).measurable
    have he := probabilityMapComp joint hm
      (show Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2) from measurable_snd.snd)
    change (joint.map (fun x => markedSample (B x) (id ∘ O x))).map (fun x => x.2.2) =
      joint.map O at he
    rw [← he, hrecovered id measurable_id]
    exact markedObservation _ _ _ X hobs (retainOrdinary hX hσ)
  have hMarkedPower : joint.map (fun x => markedSample (B x) (powerPath (r : ℕ) (O x))) =
      poweredPhaseMarkedLaw χ w ν ρ := by
    rw [show (fun x => markedSample (B x) (powerPath (r : ℕ) (O x))) =
      (fun x => markedSample (B x) ((fun c : Circle => c ^ (r : ℕ)) ∘ O x)) from rfl,
      hrecovered _ (by fun_prop)]
    change μ.map (mapMarked fun x : Circle × (Circle × Circle) => x.1 ^ (r : ℕ)) = _
    rw [hpow, ← partsMultiply, ← hin,
      probabilityMapComp _ (continuous_mapMarked (E := Circle × (Circle × Circle))
        continuous_snd).measurable (continuous_mapMarked (by fun_prop)).measurable]
    rfl
  let o (x : Path (Circle × (Circle × (Circle × Marks)))) : PhasePath := fun i => (x i).1
  let g (x : Path (Circle × (Circle × (Circle × Marks)))) : PhasePath := fun i => (x i).2.1
  let b (x : Path (Circle × (Circle × (Circle × Marks)))) : BackgroundPath := fun i => (x i).2.2
  have hτB : τ.map b = (phaseResidues.prod ν).map (modelBackground χ w) :=
    (probabilityMapComp _ hT.measurable (by fun_prop)).trans hBg
  have hτO : τ.map o = X :=
    (probabilityMapComp _ hT.measurable (by fun_prop)).trans hObsLaw
  have hτBG : τ.toMeasure.map (fun x => (b x, g x)) =
      (τ.map b).toMeasure.prod (iid ρ : Measure PhasePath) := by
    have hbg : Measurable (fun x => (b x, g x)) := by fun_prop
    rw [hτB, ← ProbabilityMeasure.toMeasure_prod, show τ = joint.map T from rfl,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hbg hT.measurable]
    exact congrArg ProbabilityMeasure.toMeasure hBG
  have hτeq : ∀ᵐ x ∂(τ : Measure _), powerPath (r : ℕ) (o x) = fun i => (b x i).1 * g x i := by
    have hs : IsClosed {x | powerPath (r : ℕ) (o x) = fun i => (b x i).1 * g x i} :=
      isClosed_eq (by unfold powerPath; fun_prop) (by fun_prop)
    rw [show τ = joint.map T from rfl, ProbabilityMeasure.toMeasure_map,
      ae_map_iff hT.measurable.aemeasurable hs.measurableSet]
    exact hidentity
  obtain ⟨htriv, _, _, hlift⟩ := movingLift (F := Circle) τ Prod.fst measurable_fst r ρ
    hτ (hτB.symm ▸ backgroundZero χ w ν hν) (hτO.symm ▸ hr) hτBG hτeq
  change τ.map (fun x => markedSample (b x) (o x)) =
    liftMarkedPhase r (τ.map (fun x => markedSample (b x) (powerPath (r : ℕ) (o x)))) at hlift
  have hb : Measurable b := by fun_prop
  have ho : Measurable o := by fun_prop
  have hbo : Measurable (fun x => markedSample (b x) (o x)) :=
    measurable_markedSampleMap.comp (hb.prodMk ho)
  have hbw : Measurable (fun x => markedSample (b x) (powerPath (r : ℕ) (o x))) :=
    measurable_markedSampleMap.comp (hb.prodMk ((PowerLift.measurable_powerPath _).comp ho))
  rw [show τ = joint.map T from rfl, probabilityMapComp _ hT.measurable hbo,
    probabilityMapComp _ hT.measurable hbw] at hlift
  change joint.map (fun x => markedSample (B x) (id ∘ O x)) =
    liftMarkedPhase r (joint.map (fun x => markedSample (B x) (powerPath (r : ℕ) (O x)))) at hlift
  rw [hrecovered id measurable_id, hMarkedPower] at hlift
  exact ⟨htriv, σ, hσ, hlift ▸ hobs⟩


open private posPhaseRotate rawSample rawLaw jointResidualRaw rotatedPolynomial iidDiracOne phaseMarginalPrefix
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord

private def movingParts (v : Phase) (χ : ModelCharacter) (w : Phase) (t : ℕ → ℝ) :
    ℕ → Path (Circle × Circle) :=
  fun j i => ((movingResidual v χ w t j).circleExtend i,
    v.circleExtend i / (movingResidual v χ w t j).circleExtend i)

private theorem movingPartsLimit (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter)
    (w : Phase) (t : ℕ → ℝ) (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle) (c : Circle)
    (ha : IsFixedCharacterApproximation v N χ t)
    (hscale : HasPolynomialScale d β N t) (hw : AdmissiblePhase w)
    (hc : Tendsto (fun j => centreRotation w (N j : ℕ)) atTop (𝓝 c))
    (hg : IsShiftLimitAlong (fun j => (movingResidual v χ w t j).circleExtend) N (iid ρ)) :
    IsMarkedShiftLimitAlong (movingParts v χ w t) N
      (modelParts χ w (polynomialPhasePositionLaw d β) ρ) := by
  let : PolishSpace PhasePath := inferInstanceAs (PolishSpace (ℤ → Circle))
  let : BorelSpace PhasePath := Pi.borelSpace
  let g := movingResidual v χ w t
  let ν := polynomialPhasePositionLaw d β
  obtain ⟨C, hC⟩ := ha.2
  let s j := if |t j| ≤ ((N j : ℕ) : ℝ) ^ C then t j else 0
  have he : s =ᶠ[atTop] t := hC.mono fun j hj => ite_eq_left hj.2
  have hh : TwistLimitsSpec.HasPolynomialHeight N s C := by
    intro j
    unfold s
    split
    · assumption
    · simp only [abs_zero]
      positivity
  have hs : HasPolynomialScale d β N s :=
    ⟨hscale.1.congr' (he.symm.mono fun j hj => by rw [hj]),
      hscale.2.congr' (he.symm.mono fun j hj => by rw [hj])⟩
  have ht := (polynomialTwistLimit N s C d β ha.1 hh hs).congr'
    (he.mono fun j hj => by rw [hj])
  have hraw := jointResidualRaw N t g d β ρ ha.1 ht (by
    rw [show (fun j => ShiftSpec.extend (fun n => g j (n : ℕ))) =
      (fun j => (g j).circleExtend) from funext fun j => ComplexShiftLimits.phaseExtension (g j)]
    exact hg)
  let L := localFactorPath χ w
  let raw (j n : ℕ) : ((ℝ × PhasePath) × PhasePath) × ProfiniteInt := rawSample (N j) (t j) (extend (fun m => g j (m : ℕ))) n
  let A (j n : ℕ) : (((ℝ × PhasePath) × PhasePath) × ProfiniteInt) × PhasePath := (raw j n, shiftedRow (CentredLocalSpec.integerLocalFactor χ w (N j)) n)
  let D : ProbabilityMeasure ((((ℝ × PhasePath) × PhasePath) × ProfiniteInt) × PhasePath) := (rawLaw ν ρ).map (fun x => (x, L x.2))
  have hA : Tendsto (fun j => (uniformPrefix (N j)).map (A j)) atTop (𝓝 D) :=
    CentredLocal.adjoinLocalFactor N (fun j n => (raw j n).1) (rawLaw ν ρ) χ w hw ha.1 hraw
  let a := movingParts v χ w t
  let re (x : ProfiniteInt × ℝ × Path (Circle × Circle)) := ((x.1, x.2.1), x.2.2)
  let un (x : (ProfiniteInt × ℝ) × Path (Circle × Circle)) := (x.1.1, x.1.2, x.2)
  have hre : Continuous re := by fun_prop
  have hun : Continuous un := by fun_prop
  refine ⟨ha.1, ?_⟩
  suffices helim : Tendsto (fun j => (markedEmpiricalLaw (a j) (N j)).map re) atTop
      (𝓝 ((modelParts χ w ν ρ).map re)) by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ helim hun
    have he (m : MarkedLaw (Circle × Circle)) : (m.map re).map un = m :=
      (probabilityMapComp _ hre.measurable hun.measurable).trans (probabilityMapId m)
    simpa only [he] using h
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let F (x : Circle × ((((ℝ × PhasePath) × PhasePath) × ProfiniteInt) × PhasePath)) : (ProfiniteInt × ℝ) × (H → Circle × Circle) :=
    ((x.2.1.2, x.2.1.1.1.1), fun i =>
      (x.2.1.1.2 i, x.2.2 i * (x.1 * x.2.1.1.1.2 i)))
  have hF : Continuous F := by fun_prop
  let e j n := (centreRotation w (N j : ℕ), A j n)
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp hc).prodMk_nhds hA)
  have heq j : (uniformPrefix (N j)).map (e j) =
      (diracProba (centreRotation w (N j : ℕ))).prod ((uniformPrefix (N j)).map (A j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change _ = (Measure.dirac _).prod (Measure.map _ _)
    rw [Measure.dirac_prod, Measure.map_map measurable_prodMk_left (measurable_of_countable _)]
    rfl
  have hel : Tendsto (fun j => (uniformPrefix (N j)).map (e j)) atTop
      (𝓝 ((diracProba c).prod D)) := by
    change Tendsto (fun j => (diracProba (centreRotation w (N j : ℕ))).prod
      ((uniformPrefix (N j)).map (A j))) atTop (𝓝 ((diracProba c).prod D)) at hprod
    simp only [heq]
    exact hprod
  let B := H.sup fun i => (-i).toNat
  let Y j (n : ℕ) := (((n : ProfiniteInt), (n : ℝ) / (N j : ℕ)),
    fun i : H => a j ((n : ℤ) + i.val))
  have hY : ∀ j n, B < n → Y j n = F (e j n) := by
    intro j n hn
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    have hi : (-i.val).toNat ≤ B := Finset.le_sup (f := fun i : ℤ => (-i).toNat) i.property
    have hm : 0 < (n : ℤ) + i.val := by omega
    let m := ((n : ℤ) + i.val).toNat
    change (g j ((n : ℤ) + i.val).toNat, v m / g j m) =
      (extend (fun k => g j (k : ℕ)) ((n : ℤ) + i.val),
        CentredLocalSpec.integerLocalFactor χ w (N j) ((n : ℤ) + i.val) *
          (centreRotation w (N j) *
            extend (fun k => ShiftSpec.twist (t j) (k : ℕ)) ((n : ℤ) + i.val)))
    simp only [ShiftSpec.extend, CentredLocalSpec.integerLocalFactor, dite_eq_left hm]
    congr 1
    change v m / (v m / (characterStar χ m * w m * ShiftSpec.twist (t j) m)) =
      characterStar χ m * w m / centreRotation w (N j) *
        (centreRotation w (N j) * ShiftSpec.twist (t j) m)
    rw [div_div_cancel]
    simp [div_eq_mul_inv, mul_assoc]
  have hweak := weak_map_with_boundary _ _ e Y F hF.measurable (G := Set.univ)
    (fun _ _ => hF.continuousAt) (ae_of_all _ fun _ => Set.mem_univ _)
    hel B (prefix_initial_tendsto N ha.1 B) hY
  let proj (x : (ProfiniteInt × ℝ) × Path (Circle × Circle)) :=
    (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)
  have hp : Continuous proj := by
    exact continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.val).comp continuous_snd)
  have hrows j : ((markedEmpiricalLaw (a j) (N j)).map re).map proj =
      (uniformPrefix (N j)).map (Y j) := by
    rw [probabilityMapComp _ hre.measurable hp.measurable]
    exact probabilityMapComp _ (measurable_of_countable _) (hp.measurable.comp hre.measurable)
  rw [show (fun j => ((markedEmpiricalLaw (a j) (N j)).map re).map proj) =
    (fun j => (uniformPrefix (N j)).map (Y j)) from funext hrows]
  convert hweak using 2
  let rot (x : ℝ × PhasePath) := (x.1, fun i => c * x.2 i)
  have hrot : Measurable rot := by fun_prop
  have hrotLaw : ν.map rot = ν := rotatedPolynomial d β c
  have hL : Measurable (fun x : ((ℝ × PhasePath) × PhasePath) × ProfiniteInt => (x, L x.2)) :=
    measurable_id.prodMk ((measurableLocalFactorPath χ w).comp measurable_snd)
  have hdirac : ((diracProba c).prod D).map F = D.map (fun x => F (c, x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map F ((Measure.dirac c).prod D.toMeasure) = _
    rw [Measure.dirac_prod, Measure.map_map hF.measurable measurable_prodMk_left]
    rfl
  change ((modelParts χ w ν ρ).map re).map proj = _
  have hFc : Measurable (fun x => F (c, x)) := hF.measurable.comp measurable_prodMk_left
  rw [hdirac, show D = (rawLaw ν ρ).map (fun x => (x, L x.2)) from rfl,
    probabilityMapComp _ hL hFc]
  have hswap : (rawLaw ν ρ).map Prod.swap = phaseResidues.prod (ν.prod (iid ρ)) :=
    ProbabilityMeasure.prod_swap _ _
  let R := Prod.map (id : ProfiniteInt → ProfiniteInt) (Prod.map rot (id : PhasePath → PhasePath))
  have hR : Measurable R := measurable_id.prodMap (hrot.prodMap measurable_id)
  have hRlaw : (phaseResidues.prod (ν.prod (iid ρ))).map R = phaseResidues.prod (ν.prod (iid ρ)) := by
    rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id (hrot.prodMap measurable_id),
      ← ProbabilityMeasure.map_prod_map _ _ hrot measurable_id, probabilityMapId, probabilityMapId,
      hrotLaw]
  let pp (x : ProfiniteInt × ((ℝ × PhasePath) × PhasePath)) :=
    (x.1, x.2.1.1, fun i => (x.2.2 i, localFactorPath χ w x.1 i * x.2.1.2 i))
  have hpp : Measurable pp := markedParts_measurable χ w
  rw [probabilityMapComp _ hre.measurable hp.measurable,
    show modelParts χ w ν ρ = (phaseResidues.prod (ν.prod (iid ρ))).map pp from rfl,
    probabilityMapComp _ hpp (hp.measurable.comp hre.measurable)]
  calc
    _ = ((phaseResidues.prod (ν.prod (iid ρ))).map R).map (proj ∘ re ∘ pp) :=
      congrArg (fun μ => μ.map (proj ∘ re ∘ pp)) hRlaw.symm
    _ = _ := by
      rw [← hswap, probabilityMapComp _ hR (hp.measurable.comp (hre.measurable.comp hpp)),
        probabilityMapComp _ measurable_swap
          ((hp.measurable.comp (hre.measurable.comp hpp)).comp hR)]
      rfl


private theorem fixedPartsLimit (v : Phase) (N : ℕ → Positive) (χ : ModelCharacter)
    (w : Phase) (t : ℝ) (η : Circle) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hv : IsExactPretence v χ w t)
    (hη : Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)) :
    IsMarkedShiftLimitAlong (fun _ i => ((1 : Circle), v.circleExtend i)) N
      (modelParts χ w (fixedPhasePositionLaw t η) (diracProba 1)) := by
  have h := fixedPoweredWordLimit v N χ w t η hN hv hη
  let k (x : Circle) : Circle × Circle := (1, x)
  have hk : Continuous k := by fun_prop
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2
    (continuous_mapMarked hk)
  simp only [markedMap _ _ hk.measurable] at hl
  refine ⟨hN, ?_⟩
  change Tendsto (fun j => (markedEmpiricalLaw (k ∘ ShiftSpec.extend (fun n => v (n : ℕ))) (N j)))
    atTop _ at hl
  rw [ComplexShiftLimits.phaseExtension v] at hl
  suffices e : modelParts χ w (fixedPhasePositionLaw t η) (diracProba 1) =
      (poweredPhaseMarkedLaw χ w (fixedPhasePositionLaw t η) (diracProba 1)).map (mapMarked k) by
    rw [e]
    exact hl
  let ν := fixedPhasePositionLaw t η
  let S := phaseResidues.prod (ν.prod (iid (diracProba (1 : Circle))))
  let a (x : ProfiniteInt × ((ℝ × PhasePath) × PhasePath)) :=
    (x.1, x.2.1.1, PhaseModelSpec.poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)
  change S.map _ = (S.map a).map (mapMarked k)
  rw [probabilityMapComp _ (measurablePoweredPhaseSample χ w) (continuous_mapMarked hk).measurable]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  have hg : ∀ᵐ x ∂S.toMeasure, x.2.2 = (fun _ => (1 : Circle)) := by
    dsimp only [S]
    rw [iidDiracOne, ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod]
    have hm := measurableSet_singleton (fun _ : ℤ => (1 : Circle))
    exact (Measure.ae_prod_iff_ae_ae (hm.preimage measurable_snd.snd)).2
      (ae_of_all _ fun _ => (Measure.ae_prod_iff_ae_ae (hm.preimage measurable_snd)).2
        (ae_of_all _ fun _ => (ae_dirac_iff hm).2 rfl))
  filter_upwards [hg] with x hx
  simp [mapMarked, k, PhaseModelSpec.poweredPhaseWord, hx, Function.comp_def]

theorem phaseNecessity : PhaseNecessitySpec.necessity := by
  intro f N X hX
  by_cases hzero : powerIndex X = 0
  · obtain ⟨σ, hσ, h⟩ := extractHaar f N X hX hzero
    exact ⟨σ, .haar, hσ, hzero.symm, trivial,
      (markedObservation _ _ _ X h (retainOrdinary hX hσ)).symm, h, trivial⟩
  let r : Positive := ⟨powerIndex X, Nat.pos_of_ne_zero hzero⟩
  let v := f ^ (r : ℕ)
  obtain ⟨σ, χ, t, C, hσ, hXσ, hC, _⟩ := powerApproximation.{0} f N X hX r.pos
  let K := N ∘ σ
  have ha : IsFixedCharacterApproximation v K χ t :=
    ⟨hXσ.1, C, Eventually.of_forall hC⟩
  obtain ⟨φ, hφ, haφ, hcase⟩ := extractPrimeData v K χ t ha
  let M := K ∘ φ
  have hXM : IsShiftLimitAlong (fun _ => f.circleExtend) M X := retainOrdinary hXσ hφ
  have hpow (i : ℤ) : f.circleExtend i ^ (r : ℕ) = v.circleExtend i := by
    exact (congrFun (powerExtend f (r : ℕ)) i).trans
      (congrFun (ComplexShiftLimits.phaseExtension v) i)
  rcases hcase with hfixed | hmoving
  · obtain ⟨s, w, η, _, hv, hη⟩ := hfixed
    have hp := fixedPartsLimit v M χ w s η hXM.1 hv hη
    obtain ⟨_, ψ, hψ, hl⟩ :=
      liftParts f M X hXM r rfl χ w (fixedPhasePositionLaw s η) (diracProba 1)
        (Or.inl ⟨s, η, rfl⟩) _ hp (fun _ i => by simpa only [mul_one] using hpow i)
    exact ⟨σ ∘ φ ∘ ψ, .fixed r χ w s η, hσ.comp (hφ.comp hψ), rfl,
      ⟨hv.1, ⟨M, hXM.1, hη⟩⟩,
      (markedObservation _ _ _ X hl (retainOrdinary hXM hψ)).symm,
      hl, hv, hη.comp hψ.tendsto_atTop⟩
  · obtain ⟨d, β, w, c, hscale, hw, hratios, hrow, hc⟩ := hmoving
    let u := t ∘ φ
    let g := movingResidual v χ w u
    obtain ⟨ρ, ψ, hψ, hρ⟩ := probabilityMeasureSubsequence
      (fun j => (uniformPrefix (M j)).map (fun n => g j n))
    have hnoise := noiseRepresentationMemCircleNoise ρ
      (primeNoiseRepresentation M g haφ.1 hrow.2.2.1 hrow.2.2.2 ρ ψ hψ hρ)
    let J := M ∘ ψ
    let z := u ∘ ψ
    have hJ : IsFixedCharacterApproximation v J χ z :=
      ⟨haφ.1.comp hψ.tendsto_atTop, by
        obtain ⟨D, hD⟩ := haφ.2
        exact ⟨D, hψ.tendsto_atTop.eventually hD⟩⟩
    have hs : HasPolynomialScale d β J z :=
      ⟨hscale.1.comp hψ.tendsto_atTop, hscale.2.comp hψ.tendsto_atTop⟩
    have hg := MixedResidual.shiftLimitOfMarginal (g ∘ ψ) J ρ hJ.1
      (fun p hp => (hrow.2.2.1 p hp).comp hψ.tendsto_atTop)
      (by obtain ⟨D, hD⟩ := hrow.2.2.2; exact ⟨D, fun j => hD (ψ j)⟩) (by
        simp only [phaseMarginalPrefix]
        exact hρ)
    have hgc : IsShiftLimitAlong (fun j => (movingResidual v χ w z j).circleExtend) J (iid ρ) := by
      have he : (fun j => ShiftSpec.extend (fun n => (g ∘ ψ) j (n : ℕ))) =
          (fun j => (movingResidual v χ w z j).circleExtend) :=
        funext fun j => ComplexShiftLimits.phaseExtension ((g ∘ ψ) j)
      change IsShiftLimitAlong (fun j => ShiftSpec.extend (fun n => (g ∘ ψ) j (n : ℕ))) J
        (iid ρ) at hg
      rwa [he] at hg
    have hparts := movingPartsLimit v J χ w z d β ρ c hJ hs hw
      (hc.comp hψ.tendsto_atTop) hgc
    have hXJ := retainOrdinary hXM hψ
    obtain ⟨htriv, ξ, hξ, hl⟩ := liftParts f J X hXJ r rfl χ w
      (polynomialPhasePositionLaw d β) ρ (Or.inr ⟨d, β, rfl⟩) _ hparts
      (fun j i => by rw [hpow]; exact (div_mul_cancel _ _).symm)
    have hsub := (hψ.comp hξ).tendsto_atTop
    refine ⟨σ ∘ φ ∘ ψ ∘ ξ, .moving r χ w d β ρ, hσ.comp (hφ.comp (hψ.comp hξ)), rfl,
      ⟨hw, hnoise, htriv⟩,
      (markedObservation _ _ _ X hl (retainOrdinary hXJ hξ)).symm, hl, z ∘ ξ, ?_, ?_, ?_, ?_⟩
    · refine ⟨hJ.1.comp hξ.tendsto_atTop, ?_⟩
      obtain ⟨D, hD⟩ := hJ.2
      exact ⟨D, hξ.tendsto_atTop.eventually hD⟩
    · exact ⟨hs.1.comp hξ.tendsto_atTop, hs.2.comp hξ.tendsto_atTop⟩
    · exact fun p => (hratios p).comp hsub
    · refine ⟨fun j => (J (ξ j)).pos, hJ.1.comp hξ.tendsto_atTop,
        fun p hp => (hrow.2.2.1 p hp).comp hsub, ?_⟩
      obtain ⟨D, hD⟩ := hrow.2.2.2
      exact ⟨D, fun j => hD (ψ (ξ j))⟩

end
end ComplexShiftLimits
