import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MovingStage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.OldPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPartitions
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace ComplexShiftLimits.MovingStage

open ShiftSpec ResidueSpec PolynomialSpec NoiseSpec LargeFactorsSpec CentredLocalSpec
open TwistLimitsSpec (Observation observation sampleLaw withResidues localSampleLaw
  withLocalFactor CutoffsDiverge HasPolynomialHeight)
open ShiftLimits.ProcessSpec (iid shiftedRow secondProcessMarginal pairPaths)
open BackgroundJoiningSpec (Marks expand collect expandedEmpiricalLaw)

noncomputable section

abbrev idealPhase := MovingStageSpec.idealPhase
abbrev modelInput := MovingStageSpec.modelInput
abbrev modelLaw := MovingStageSpec.modelLaw

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private lowerAnglesExp measurable_evaluateLowerPhases from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary
open private cutoff_tendsto cutoff_error integral_prefix from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LargeFactors
open private eventually_stepPhase_prime_eq_one mapLimit_of_agree from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointPartitions
open private continuous_expand continuous_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private map_prod_dirac map_sample_with_constant map_with_constant probabilityMap_id from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

private def rotateWord (c : Circle) (x : Path Circle) : Path Circle :=
  fun h => c * x h

private theorem continuous_rotateWord (c : Circle) : Continuous (rotateWord c) :=
  continuous_pi fun h => continuous_const.mul (continuous_apply h)

private theorem rotate_polynomial (d : Positive) (β : ℝ) (c : Circle) :
    MeasurePreserving (fun x : ℝ × Path Circle => (x.1, rotateWord c x.2))
      (polynomialPhasePositionLaw d β : Measure _) (polynomialPhasePositionLaw d β : Measure _) := by
  classical
  let a₀ : Fin (d : ℕ) := ⟨0, d.pos⟩
  let v : Fin (d : ℕ) → Circle := fun a => if a = a₀ then c else 1
  let ν := (unitIntervalUniform : Measure ℝ).prod (lowerPhaseHaar d)
  let F (x : ℝ × (Fin (d : ℕ) → Circle)) : ℝ × Path Circle :=
    (x.1, evaluateLowerPhases d β x.1 x.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_evaluateLowerPhases d β)
  have hν : Measure.map F ν = (polynomialPhasePositionLaw d β : Measure _) := by
    have hmap := (MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).prod (lowerAnglesExp d)
    change Measure.map F ((unitIntervalUniform : Measure ℝ).prod (lowerPhaseHaar d)) =
      Measure.map _ (polynomialInputLaw d).toMeasure
    rw [← hmap.map_eq, Measure.map_map hF hmap.measurable]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun h => evaluateLowerPhasesExp d β x.1 x.2 h)
  let haar := (PolynomialStationarySpec.circleHaar : Measure Circle)
  let : Measure.IsHaarMeasure haar := by
    change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  have hm : MeasurePreserving (fun z : Fin (d : ℕ) → Circle => v * z)
      (lowerPhaseHaar d) (lowerPhaseHaar d) :=
    measurePreserving_pi _ _ fun a => measurePreserving_mul_left haar (v a)
  have hv (h : ℤ) : (∏ a : Fin (d : ℕ), v a ^ h ^ (a : ℕ)) = c := by
    rw [Finset.prod_eq_single a₀]
    · simp [v, a₀]
    · intro a _ ha
      simp [v, ha]
    · simp
  let : SFinite (lowerPhaseHaar d) := inferInstanceAs (SFinite (Measure.pi (fun _ : Fin (d : ℕ) => haar)))
  rw [← hν]
  refine (hF.measurePreserving ν).of_semiconj
    ((MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).prod hm) ?_
    (measurable_fst.prodMk ((continuous_rotateWord c).measurable.comp measurable_snd))
  intro x
  refine Prod.ext (by rfl) ?_
  funext h
  change evaluateLowerPhases d β x.1 (v * x.2) h =
    c * evaluateLowerPhases d β x.1 x.2 h
  simp only [evaluateLowerPhases, PolynomialStationarySpec.evaluateLowerPhases, Pi.mul_apply,
    mul_zpow, Finset.prod_mul_distrib, hv, mul_assoc]

private def modelRead (χ : ModelCharacter) (w : Phase)
    (x : Path Circle × Observation) : ProfiniteInt × ℝ × Path Circle :=
  (x.2.2, x.2.1.1, fun h => localFactorPath χ w x.2.2 h * x.2.1.2 h * x.1 h)

private theorem measurable_modelRead (χ : ModelCharacter) (w : Phase) :
    Measurable (modelRead χ w) := by
  refine measurable_snd.snd.prodMk (measurable_snd.fst.fst.prodMk ?_)
  exact measurable_pi_iff.mpr fun h =>
    (((measurable_pi_apply h).comp ((ComplexShiftLimits.measurableLocalFactorPath χ w).comp
      measurable_snd.snd)).mul ((measurable_pi_apply h).comp measurable_snd.fst.snd)).mul
      ((measurable_pi_apply h).comp measurable_fst)

private def rotateMarked (c : Circle) (x : ProfiniteInt × ℝ × Path Circle) :
    ProfiniteInt × ℝ × Path Circle :=
  (x.1, x.2.1, rotateWord c x.2.2)

private theorem continuous_rotateMarked (c : Circle) : Continuous (rotateMarked c) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((continuous_rotateWord c).comp continuous_snd.snd))

theorem rotation : MovingStageSpec.rotationStatement := by
  intro K χ w d β c
  have hc := ((rotate_polynomial d β c).prod (MeasurePreserving.id residueHaar))
  have hm := ((MeasurePreserving.id ((iid (stepNoiseLaw K)) : Measure (Path Circle))).prod hc)
  change MeasurePreserving _ (↑(modelInput K d β) : Measure (Path Circle × Observation))
    (↑(modelInput K d β) : Measure (Path Circle × Observation)) at hm
  change ((modelInput K d β).map (modelRead χ w)).map (rotateMarked c) =
    (modelInput K d β).map (modelRead χ w)
  rw [probability_map_comp _ (measurable_modelRead χ w) (continuous_rotateMarked c).measurable]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  conv_rhs => rw [← hm.map_eq, Measure.map_map (measurable_modelRead χ w) hm.measurable]
  congr 1
  funext x
  refine Prod.ext rfl (Prod.ext rfl (funext fun h => ?_))
  change c * (localFactorPath χ w x.2.2 h * x.2.1.2 h * x.1 h) =
    localFactorPath χ w x.2.2 h * (c * x.2.1.2 h) * x.1 h
  ac_rfl

private abbrev Background := Circle × Circle
private abbrev Joint := ProfiniteInt × ℝ × Path (Circle × Background)
private abbrev BareBackground := (Observation × Path Circle)

local instance : BorelSpace Marks := Prod.borelSpace
local instance : BorelSpace (Background × Marks) := Prod.borelSpace
local instance : BorelSpace (Circle × (Background × Marks)) := Prod.borelSpace
local instance : BorelSpace (Path (Background × Marks)) := Pi.borelSpace
local instance : BorelSpace (Path (Circle × (Background × Marks))) := Pi.borelSpace
local instance : OpensMeasurableSpace (Path (Background × Marks)) := BorelSpace.opensMeasurable

private def backgroundPath (x : BareBackground) : Path (Background × Marks) :=
  fun h => ((x.1.1.2 h, x.2 h), ZeroBackgroundSpec.profiniteResiduePath x.1.2 h,
    projIcc 0 1 (by norm_num) x.1.1.1)

private theorem continuous_backgroundPath : Continuous backgroundPath := by
  apply continuous_pi
  intro h
  exact (((continuous_apply h).comp continuous_fst.fst.snd).prodMk
    ((continuous_apply h).comp continuous_snd)).prodMk
    (((continuous_translate h).comp continuous_fst.snd).prodMk
      (continuous_projIcc.comp continuous_fst.fst.fst))

private def backgroundModel (d : Positive) (β : ℝ) (χ : ModelCharacter) (w : Phase) :
    ProcessLaw (Background × Marks) :=
  (withLocalFactor (withResidues (polynomialPhasePositionLaw d β)) χ w).map backgroundPath

private def localRow (χ : ModelCharacter) (w : Phase) (K : PartSize → Circle)
    (N : Positive) (t : ℝ) : Path (Circle × Background) :=
  fun h => ((stepPhase K N).circleExtend h,
    extend (fun m => twist t (m : ℕ)) h, integerLocalFactor χ w (N : ℕ) h)

private theorem marked_eq_sample {E : Type*} [MeasurableSpace E] (a : Path E) (N : Positive) :
    markedEmpiricalLaw a N = (uniformPrefix N).map (fun n : ℕ =>
      ((n : ProfiniteInt), (n : ℝ) / (N : ℕ), shiftedRow a n)) := rfl

private theorem second_expanded (χ : ModelCharacter) (w : Phase) (K : PartSize → Circle)
    (N : Positive) (t : ℝ) :
    secondProcessMarginal (expandedEmpiricalLaw (localRow χ w K N t) N) =
      (localSampleLaw N t χ w).map backgroundPath := by
  let sndPath (x : Path (Circle × (Background × Marks))) : Path (Background × Marks) :=
    fun h => (x h).2
  have hs : Measurable sndPath :=
    measurable_pi_iff.mpr fun h => measurable_snd.comp (measurable_pi_apply h)
  change (((markedEmpiricalLaw (localRow χ w K N t) N).map expand).map sndPath) = _
  rw [probability_map_comp _ continuous_expand.measurable hs]
  rw [marked_eq_sample]
  unfold localSampleLaw
  rw [probability_map_comp _ (measurable_of_countable _) (hs.comp continuous_expand.measurable),
    probability_map_comp _ (measurable_of_countable _) continuous_backgroundPath.measurable]
  rfl

private def restorePosition (x : Path (Background × Marks)) : BareBackground :=
  (((((x 0).2.2 : ℝ), fun h => (x h).1.1), (x 0).2.1), fun h => (x h).1.2)

private theorem continuous_restorePosition : Continuous restorePosition := by
  have he (h : ℤ) : Continuous (fun x : Path (Background × Marks) => x h) :=
    continuous_apply h
  exact (((continuous_subtype_val.comp (he 0).snd.snd).prodMk
    (continuous_pi fun h => (he h).fst.fst)).prodMk (he 0).snd.fst).prodMk
    (continuous_pi fun h => (he h).fst.snd)

private theorem recover_localSample (N : Positive) (t : ℝ) (χ : ModelCharacter) (w : Phase) :
    ((localSampleLaw N t χ w).map backgroundPath).map restorePosition =
      localSampleLaw N t χ w := by
  rw [probability_map_comp _ continuous_backgroundPath.measurable continuous_restorePosition.measurable]
  unfold localSampleLaw
  rw [probability_map_comp _ (measurable_of_countable _)
    (continuous_restorePosition.measurable.comp continuous_backgroundPath.measurable)]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  apply ProbabilityTheory.ae_cond_of_forall_mem (measurableSet_Icc (a := (1 : ℕ)) (b := (N : ℕ)))
  intro n hn
  have hu : (n : ℝ) / ((N : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by exact_mod_cast N.pos)).mpr (by exact_mod_cast hn.2)⟩
  simp [restorePosition, backgroundPath, observation, ZeroBackgroundSpec.profiniteResiduePath,
    ResidueSpec.translate, ResidueSpec.diagonal, projIcc_of_mem _ hu]

set_option maxHeartbeats 600000 in
private theorem backgroundModel_zero (d : Positive) (β : ℝ) (χ : ModelCharacter) (w : Phase) :
    EntropySpec.processEntropy (backgroundModel d β χ w) = 0 := by
  let input : ProbabilityMeasure (ProfiniteInt × (ℝ × Path Circle)) :=
    ⟨residueHaar.prod (polynomialPhasePositionLaw d β : Measure _), inferInstance⟩
  let p (x : ProfiniteInt × (ℝ × Path Circle)) : Path ((ProfiniteInt × Circle) × ℝ) :=
    fun h => ((ZeroBackgroundSpec.profiniteResiduePath x.1 h, x.2.2 h), x.2.1)
  let μ := input.map p
  have hz : ShiftLimits.ProcessSpec.Stationary μ ∧ EntropySpec.processEntropy μ = 0 :=
    markedResiduePhaseEntropyZero _ (Or.inr ⟨d, β, rfl⟩)
  let F (x : Path ((ProfiniteInt × Circle) × ℝ)) : Path (Background × Marks) :=
    fun h => (((x h).1.2, localFactor χ w (x h).1.1), (x h).1.1,
      projIcc 0 1 (by norm_num) (x h).2)
  have hl : Measurable (localFactor χ w) := by
    have h := (measurable_pi_apply (0 : ℤ)).comp
      (ComplexShiftLimits.measurableLocalFactorPath χ w)
    change Measurable (fun z : ProfiniteInt => localFactor χ w (translate 0 z)) at h
    have hz0 (z : ProfiniteInt) : translate 0 z = z := by
      simp [ResidueSpec.translate, ResidueSpec.diagonal]
    simpa only [hz0] using h
  have hF : Measurable F := measurable_pi_iff.mpr fun h =>
    (((measurable_pi_apply h).fst.snd).prodMk (hl.comp (measurable_pi_apply h).fst.fst)).prodMk
      (((measurable_pi_apply h).fst.fst).prodMk
        (continuous_projIcc.measurable.comp (measurable_pi_apply h).snd))
  have hp : Measurable p := measurable_pi_iff.mpr fun h =>
    (((continuous_translate h).measurable.comp measurable_fst).prodMk
        ((measurable_pi_apply h).comp measurable_snd.snd)).prodMk measurable_snd.fst
  have hswap : input.map Prod.swap = withResidues (polynomialPhasePositionLaw d β) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.prod_swap
  have he : μ.map F = backgroundModel d β χ w := by
    change (input.map p).map F = _
    unfold backgroundModel withLocalFactor
    have hloc : Measurable (fun y : Observation => (y, localFactorPath χ w y.2)) :=
      measurable_id.prodMk ((ComplexShiftLimits.measurableLocalFactorPath χ w).comp measurable_snd)
    rw [← hswap, probability_map_comp _ hp hF, probability_map_comp _ measurable_swap hloc,
      probability_map_comp _ (hloc.comp measurable_swap) continuous_backgroundPath.measurable]
    rfl
  have hb := processEntropyFactorLe μ hz.1 F hF (Eventually.of_forall fun _ => rfl)
  rw [he, hz.2] at hb
  exact le_antisymm hb bot_le

private def readProduct (x : Joint) : ProfiniteInt × ℝ × Path Circle :=
  (x.1, x.2.1, fun h => (x.2.2 h).2.2 * (x.2.2 h).2.1 * (x.2.2 h).1)

private theorem continuous_readProduct : Continuous readProduct :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun h =>
      (((continuous_apply h).comp continuous_snd.snd).snd.snd.mul
        ((continuous_apply h).comp continuous_snd.snd).snd.fst).mul
        ((continuous_apply h).comp continuous_snd.snd).fst))

private theorem centred_product_limit (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (N : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (hN : CutoffsDiverge N) (ht : HasPolynomialHeight N t C) (hs : HasPolynomialScale d β N t) :
    Tendsto (fun j => (markedEmpiricalLaw (localRow χ w K (N j) (t j)) (N j)).map readProduct)
      atTop (𝓝 (modelLaw K χ w d β)) := by
  let ρ := backgroundModel d β χ w
  let a j := localRow χ w K (N j) (t j)
  let ν := withLocalFactor (withResidues (polynomialPhasePositionLaw d β)) χ w
  have hloc := polynomialTwistLocalLimit N t C d β χ w hN ht hs hw
  have hρ : Tendsto (fun j => secondProcessMarginal (expandedEmpiricalLaw (a j) (N j)))
      atTop (𝓝 ρ) := by
    simp only [a, second_expanded]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hloc continuous_backgroundPath
  have hrec : ρ.map restorePosition = ν := by
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hρ continuous_restorePosition
    simp only [a, second_expanded, recover_localSample] at hmap
    exact tendsto_nhds_unique hmap hloc
  have hnoise : Tendsto
      (fun j => ShiftLimits.ProcessSpec.firstProcessMarginal (expandedEmpiricalLaw (a j) (N j)))
      atTop (𝓝 (iid (stepNoiseLaw K))) := by
    simp only [BackgroundJoining.firstExpandedEmpiricalLaw, a, localRow]
    have hn : Tendsto N atTop atTop := by
      apply tendsto_atTop.mpr
      intro M
      exact hN.eventually (eventually_ge_atTop (M : ℕ))
    exact (JointPartitions.scalarStepIid K hK).comp hn
  have hj := (BackgroundJoining.iidConvergence a N (stepNoiseLaw K) ρ hN hnoise hρ
    (backgroundModel_zero d β χ w)).2
  let prodρ : ProbabilityMeasure (Path Circle × Path (Background × Marks)) :=
    ⟨((iid (stepNoiseLaw K)) : Measure (Path Circle)).prod (ρ : Measure _), inferInstance⟩
  let F (x : Path Circle × Path (Background × Marks)) : Joint :=
    collect (pairPaths x.1 x.2)
  have hF : Measurable F := by
    apply Continuous.measurable
    exact ((continuous_apply (0 : ℤ)).comp continuous_snd).snd.fst.prodMk
      (((continuous_subtype_val.comp (((continuous_apply (0 : ℤ)).comp continuous_snd).snd.snd))).prodMk
        (continuous_pi fun h =>
          ((continuous_apply h).comp continuous_fst).prodMk
            ((continuous_apply h).comp continuous_snd).fst))
  change Tendsto (fun j => markedEmpiricalLaw (a j) (N j)) atTop (𝓝 (prodρ.map F)) at hj
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hj continuous_readProduct
  have he : (prodρ.map F).map readProduct = modelLaw K χ w d β := by
    have hp : Measurable (fun (x : Observation) => (x, localFactorPath χ w x.2)) :=
      measurable_id.prodMk ((ComplexShiftLimits.measurableLocalFactorPath χ w).comp measurable_snd)
    let G := Prod.map (id : Path Circle → Path Circle)
      (fun x : Observation => (x, localFactorPath χ w x.2))
    have hG : Measurable G := measurable_fst.prodMk (hp.comp measurable_snd)
    let R := Prod.map (id : Path Circle → Path Circle) restorePosition
    have hR : Measurable R := measurable_fst.prodMk (continuous_restorePosition.measurable.comp measurable_snd)
    have hprod : prodρ.map R = (modelInput K d β).map G := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      let η := ((iid (stepNoiseLaw K)) : Measure (Path Circle))
      change Measure.map (Prod.map id restorePosition) (η.prod (ρ : Measure _)) =
        Measure.map (Prod.map id (fun x : Observation => (x, localFactorPath χ w x.2)))
          (η.prod (withResidues (polynomialPhasePositionLaw d β) : Measure _))
      rw [← Measure.map_prod_map _ _ measurable_id continuous_restorePosition.measurable,
        ← Measure.map_prod_map _ _ measurable_id hp, Measure.map_id]
      congr 1
      simpa only [ν, withLocalFactor, ProbabilityMeasure.toMeasure_map] using
        congrArg (fun (m : ProbabilityMeasure BareBackground) =>
          (↑m : Measure BareBackground)) hrec
    let eval (x : Path Circle × BareBackground) : ProfiniteInt × ℝ × Path Circle :=
      (x.2.1.2, x.2.1.1.1, fun h => x.2.2 h * x.2.1.1.2 h * x.1 h)
    have hEval : Measurable eval := by
      apply Continuous.measurable
      exact continuous_snd.fst.snd.prodMk (continuous_snd.fst.fst.fst.prodMk
        (continuous_pi fun h => (((continuous_apply h).comp continuous_snd.snd).mul
          ((continuous_apply h).comp continuous_snd.fst.fst.snd)).mul
            ((continuous_apply h).comp continuous_fst)))
    change (prodρ.map F).map readProduct = (modelInput K d β).map (modelRead χ w)
    rw [probability_map_comp _ hF continuous_readProduct.measurable]
    change prodρ.map (eval ∘ R) = (modelInput K d β).map (eval ∘ G)
    rw [← probability_map_comp _ hR hEval, ← probability_map_comp _ hG hEval, hprod]
  simpa only [he, a] using hmap

private theorem eventually_height (d : Positive) (β : ℝ) (N : ℕ → Positive) (t : ℕ → ℝ)
    (hN : CutoffsDiverge N) (hs : HasPolynomialScale d β N t) :
    ∀ᶠ j in atTop, |t j| ≤ ((N j : ℕ) : ℝ) ^ ((d : ℕ) + 1) := by
  have hb := hs.2.abs.eventually (gt_mem_nhds (lt_add_one |β|))
  have hn := (tendsto_natCast_atTop_atTop.comp hN).eventually (eventually_ge_atTop (|β| + 1))
  filter_upwards [hb, hn] with j hj hj'
  have hpos : (0 : ℝ) < (N j : ℕ) := by exact_mod_cast (N j).pos
  rw [abs_div, abs_of_pos (pow_pos hpos _)] at hj
  rw [pow_succ, mul_comm]
  exact (div_le_iff₀ (pow_pos hpos _)).mp (hj.le.trans hj')

private theorem centred_limit (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    (χ : ModelCharacter) (w : Phase) (hw : AdmissiblePhase w)
    (d : Positive) (β : ℝ) (N : ℕ → Positive) (t : ℕ → ℝ)
    (hN : CutoffsDiverge N) (hs : HasPolynomialScale d β N t) :
    Tendsto (fun j => (markedEmpiricalLaw (localRow χ w K (N j) (t j)) (N j)).map readProduct)
      atTop (𝓝 (modelLaw K χ w d β)) := by
  let C : ℝ := ((d : ℕ) + 1 : ℕ)
  let s j := if |t j| ≤ ((N j : ℕ) : ℝ) ^ C then t j else 0
  have he : s =ᶠ[atTop] t := by
    filter_upwards [eventually_height d β N t hN hs] with j hj
    rw [← Real.rpow_natCast] at hj
    simp [s, show |t j| ≤ ((N j : ℕ) : ℝ) ^ C from hj]
  have hh : HasPolynomialHeight N s C := by
    intro j
    dsimp [s]
    split
    · assumption
    · rw [abs_zero]
      positivity
  have hscale : HasPolynomialScale d β N s :=
    ⟨hs.1.congr' (he.mono fun _ hj => by simp only [hj]),
      hs.2.congr' (he.mono fun _ hj => by simp only [hj])⟩
  exact (centred_product_limit K hK χ w hw d β N s C hN hh hscale).congr'
    (he.mono fun _ hj => by simp only [hj])

private def rotatePair (x : (ProfiniteInt × ℝ × Path Circle) × Circle) :
    ProfiniteInt × ℝ × Path Circle :=
  rotateMarked x.2 x.1

private theorem continuous_rotatePair : Continuous rotatePair :=
  continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk (continuous_pi fun h =>
    continuous_snd.mul ((continuous_apply h).comp continuous_fst.snd.snd)))

private def centredSample (K : PartSize → Circle) (χ : ModelCharacter) (w : Phase)
    (N : Positive) (t : ℝ) (n : ℕ) : ProfiniteInt × ℝ × Path Circle :=
  readProduct ((n : ProfiniteInt), (n : ℝ) / (N : ℕ), shiftedRow (localRow χ w K N t) n)

private theorem centredSample_law (K : PartSize → Circle) (χ : ModelCharacter) (w : Phase)
    (N : Positive) (t : ℝ) :
    (markedEmpiricalLaw (localRow χ w K N t) N).map readProduct =
      (uniformPrefix N).map (centredSample K χ w N t) := by
  rw [marked_eq_sample]
  rw [probability_map_comp _ (measurable_of_countable _) continuous_readProduct.measurable]
  rfl

private theorem extend_pos {E : Type*} [One E] (f : Positive → E) (h : ℤ) (hh : 0 < h) :
    extend f h = f ⟨h.toNat, by omega⟩ := dite_eq_left hh

private theorem tendsto_marked_of_windows (laws : ℕ → MarkedLaw Circle)
    (μ : MarkedLaw Circle)
    (hw : ∀ H : Finset ℤ,
      let win (x : ProfiniteInt × ℝ × Path Circle) := ((x.1, x.2.1), fun h : H => x.2.2 h)
      Tendsto (fun j => (laws j).map win) atTop (𝓝 (μ.map win))) :
    Tendsto laws atTop (𝓝 μ) := by
  let F (x : ProfiniteInt × ℝ × Path Circle) := ((x.1, x.2.1), x.2.2)
  let G (x : (ProfiniteInt × ℝ) × Path Circle) := (x.1.1, x.1.2, x.2)
  have hF : Continuous F := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hG : Continuous G := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hh : Tendsto (fun j => (laws j).map F) atTop (𝓝 (μ.map F)) := by
    apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
    intro H
    have hc : Continuous (fun x : (ProfiniteInt × ℝ) × Path Circle =>
        (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) :=
      continuous_fst.prodMk (continuous_pi fun h : H => (continuous_apply (h : ℤ)).comp continuous_snd)
    rw [show (fun j => ((laws j).map F).map _) = (fun j => (laws j).map (_ ∘ F)) from
      funext fun j => probability_map_comp _ hF.measurable hc.measurable,
      probability_map_comp _ hF.measurable hc.measurable]
    exact hw H
  have hn := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hG
  simpa only [probability_map_comp _ hF.measurable hG.measurable,
    show G ∘ F = id from rfl, probabilityMap_id] using hn

theorem convergence : MovingStageSpec.convergenceStatement := by
  intro K hK χ w hw d β N t hN hs
  refine ⟨hN, ?_⟩
  let μ := modelLaw K χ w d β
  let c j := centreRotation w (N j : ℕ)
  have hcentred := centred_limit K hK χ w hw d β N t hN hs
  simp only [centredSample_law] at hcentred
  have hrot : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => rotateMarked (c j) (centredSample K χ w (N j) (t j) n))) atTop (𝓝 μ) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨γ, σ, hσ, hγ⟩ := CompactSpace.tendsto_subseq (c ∘ ns)
    have hsub := hns.comp hσ.tendsto_atTop
    have hp := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((hcentred.comp hsub).prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hγ))
    have hg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_rotatePair
    refine ⟨σ, ?_⟩
    have hsample (j : ℕ) :
        ((uniformPrefix (N j)).map (centredSample K χ w (N j) (t j))).map (rotateMarked (c j)) =
          (uniformPrefix (N j)).map (fun n => rotateMarked (c j) (centredSample K χ w (N j) (t j) n)) :=
      probability_map_comp _ (measurable_of_countable _) (continuous_rotateMarked (c j)).measurable
    have hγmodel : μ.map (rotateMarked γ) = μ := rotation K χ w d β γ
    let η j := (uniformPrefix (N j)).map (centredSample K χ w (N j) (t j))
    change Tendsto (fun i => ((η (ns (σ i))).prod (diracProba (c (ns (σ i))))).map rotatePair)
      atTop (𝓝 ((μ.prod (diracProba γ)).map rotatePair)) at hg
    simp only [map_prod_dirac, map_with_constant _ _ continuous_rotatePair.measurable] at hg
    change Tendsto (fun i => (η (ns (σ i))).map (rotateMarked (c (ns (σ i)))))
      atTop (𝓝 (μ.map (rotateMarked γ))) at hg
    dsimp only [η] at hg
    simpa only [hsample, hγmodel] using hg
  apply tendsto_marked_of_windows
  intro H
  let proj (x : ProfiniteInt × ℝ × Path Circle) :
      (ProfiniteInt × ℝ) × (H → Circle) := ((x.1, x.2.1), fun h => x.2.2 h)
  have hp : Continuous proj := (continuous_fst.prodMk continuous_snd.fst).prodMk
    (continuous_pi fun h => (continuous_apply (h : ℤ)).comp continuous_snd.snd)
  have hwindow := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hrot hp
  let B : ℕ := H.sup Int.natAbs
  let F (j n : ℕ) := proj ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ),
    shiftedRow (idealPhase K χ w (N j) (t j)).circleExtend n)
  let G (j n : ℕ) := proj (rotateMarked (c j) (centredSample K χ w (N j) (t j) n))
  have hG : Tendsto (fun j => (uniformPrefix (N j)).map (G j)) atTop (𝓝 (μ.map proj)) := by
    simpa only [probability_map_comp _ (measurable_of_countable _) hp.measurable, G, Function.comp_def]
      using hwindow
  have hag (j n : ℕ) (hn : B < n) : F j n = G j n := by
    refine Prod.ext rfl (funext fun h => ?_)
    have habs : (h : ℤ).natAbs ≤ B := Finset.le_sup h.property
    have hh : 0 < (n : ℤ) + (h : ℤ) := by
      have hh' : -((h : ℤ).natAbs : ℤ) ≤ (h : ℤ) := by omega
      omega
    change (idealPhase K χ w (N j) (t j)).circleExtend ((n : ℤ) + (h : ℤ)) =
      c j * (integerLocalFactor χ w (N j : ℕ) ((n : ℤ) + (h : ℤ)) *
        extend (fun m => twist (t j) (m : ℕ)) ((n : ℤ) + (h : ℤ)) *
        (stepPhase K (N j)).circleExtend ((n : ℤ) + (h : ℤ)))
    simp only [integerLocalFactor, extend_pos _ _ hh, idealPhase, c, ShiftLimits.Phase.circleExtend]
    let m := ((n : ℤ) + (h : ℤ)).toNat
    change characterStar χ m * w m * twist (t j) m * stepPhase K (N j) m =
      centreRotation w (N j : ℕ) *
        ((characterStar χ m * w m / centreRotation w (N j : ℕ)) * twist (t j) m *
          stepPhase K (N j) m)
    have hc : centreRotation w (N j : ℕ) *
        (characterStar χ m * w m / centreRotation w (N j : ℕ)) =
        characterStar χ m * w m := by
      rw [mul_comm, div_mul_cancel]
    rw [← mul_assoc, ← mul_assoc, hc]
  have hF := weak_map_with_boundary (fun j => uniformPrefix (N j)) (μ.map proj) G F id
    measurable_id (G := Set.univ) (fun _ _ => continuousAt_id) (ae_of_all _ fun _ => trivial)
    hG B (prefix_initial_tendsto N hN B) hag
  simpa only [probabilityMap_id, marked_eq_sample,
    probability_map_comp _ (measurable_of_countable _) hp.measurable, F, Function.comp_def, proj]
    using hF

private theorem restoration_test_bound
    (B : ℕ) (N : Positive) (actual ideal : Phase)
    (hag : ∀ p : ℕ, p.Prime → B < p → p ≤ (N : ℕ) → actual p = ideal p)
    (H : Finset ℤ)
    (g : BoundedContinuousFunction (ProfiniteInt × ℝ × Path Circle) ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hg : ∀ z u x y, |g (z, u, x) - g (z, u, y)| ≤
      A * ∑ h ∈ H, ‖(x h : ℂ) - (y h : ℂ)‖) :
    |(∫ x, g x ∂(markedEmpiricalLaw actual.circleExtend N : Measure _)) -
      ∫ x, g x ∂(markedEmpiricalLaw ideal.circleExtend N : Measure _)| ≤
      A * ∑ h ∈ H, (OldPrimesSpec.discrepancy B actual ideal +
        2 * (h.natAbs : ℝ) / ((N : ℕ) : ℝ)) := by
  classical
  let S := Finset.Icc 1 (N : ℕ)
  let sample (v : Phase) (n : ℕ) :=
    ((n : ProfiniteInt), (n : ℝ) / (N : ℕ), shiftedRow v.circleExtend n)
  let D (n : ℕ) (h : ℤ) :=
    ‖(actual.circleExtend ((n : ℤ) + h) : ℂ) - (ideal.circleExtend ((n : ℤ) + h) : ℂ)‖
  let R : ℝ := (N : ℕ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast N.pos
  have he (v : Phase) : (∫ x, g x ∂(markedEmpiricalLaw v.circleExtend N : Measure _)) =
      (∑ n ∈ S, g (sample v n)) / R := by
    rw [marked_eq_sample, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_of_countable _).aemeasurable g.continuous.measurable.aestronglyMeasurable]
    exact integral_prefix N _
  rw [he, he, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hR]
  calc
    _ ≤ (∑ n ∈ S, |g (sample actual n) - g (sample ideal n)|) / R :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hR.le
    _ ≤ (∑ n ∈ S, A * ∑ h ∈ H, D n h) / R := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) hR.le
      exact hg _ _ _ _
    _ = A * ∑ h ∈ H, (∑ n ∈ S, D n h) / R := by
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm (s := S), Finset.sum_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun h _ => OldPrimes.restorationCost B N actual ideal hag h) hA

theorem restoration : MovingStageSpec.restorationStatement := by
  classical
  intro K hK χ w hw d β B old H m g A hA hg ε η hε hη
  let budget := ε / (4 * (A + 1) * ((H.card : ℝ) + 1))
  have hbudget : 0 < budget := by dsimp [budget]; positivity
  let τ := min η budget
  have hτ : 0 < τ := lt_min hη hbudget
  obtain ⟨L, hL, hfit⟩ := OldPrimes.fitOldValues B τ hτ
  let N (j : ℕ) : Positive := ⟨j + 1, j.succ_pos⟩
  let T := OldPrimesSpec.targetTime d β (1 / 2)
  choose t ht₁ ht₂ ht₃ using (fun j : ℕ => hfit old χ w (T (N j)))
  have hN : CutoffsDiverge N := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hj.trans (Nat.le_succ _)
  have hs : HasPolynomialScale d β N t :=
    OldPrimes.boundedAdjustmentScale d β (1 / 2) (by norm_num) (by norm_num)
      N t hN ⟨L, fun j => abs_le.mpr ⟨by linarith [ht₁ j], by linarith [ht₂ j]⟩⟩
  have hconv := (convergence K hK χ w hw d β N t hN hs).2
  have htests : ∀ᶠ j in atTop, ∀ i,
      |(∫ x, g i x ∂(markedEmpiricalLaw (idealPhase K χ w (N j) (t j)).circleExtend
        (N j) : Measure _)) - ∫ x, g i x ∂(modelLaw K χ w d β : Measure _)| < ε / 2 := by
    apply eventually_all.mpr
    intro i
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv (g i)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h (ε / 2) (by positivity)
  have hsmall : ∀ᶠ M : Positive in atTop,
      ∀ p ∈ (Finset.Icc 1 B).filter Nat.Prime, stepPhase K M p = 1 := by
    apply (Finset.eventually_all _).mpr
    intro p hp
    exact eventually_stepPhase_prime_eq_one hK p (Finset.mem_filter.mp hp).2
  have hend : ∀ᶠ M : Positive in atTop, ∀ h ∈ H,
      2 * (h.natAbs : ℝ) / ((M : ℕ) : ℝ) < τ := by
    apply (Finset.eventually_all _).mpr
    intro h _
    exact (cutoff_error (2 * (h.natAbs : ℝ))).eventually (gt_mem_nhds hτ)
  have htests' : ∀ᶠ M : Positive in atTop, ∀ i,
      |(∫ x, g i x ∂(markedEmpiricalLaw
        (idealPhase K χ w M (t (M.val - 1))).circleExtend M : Measure _)) -
        ∫ x, g i x ∂(modelLaw K χ w d β : Measure _)| < ε / 2 := by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp htests
    filter_upwards [eventually_ge_atTop (N J)] with M hM
    have hj : J ≤ M.val - 1 := by
      change J + 1 ≤ M.val at hM
      omega
    have heq : N (M.val - 1) = M := by
      apply Subtype.ext
      change M.val - 1 + 1 = M.val
      have := M.pos
      omega
    simpa only [heq] using hJ _ hj
  refine ⟨τ, L, hτ, min_le_left _ _, hL, ?_⟩
  filter_upwards [cutoff_tendsto.eventually (eventually_ge_atTop B), hsmall, hend, htests']
    with M hBM hsmall hend htest
  let j := M.val - 1
  have heq : N j = M := by
    apply Subtype.ext
    change M.val - 1 + 1 = M.val
    have := M.pos
    omega
  refine ⟨hBM, t j, ?_, ?_, ht₃ j, ?_⟩
  · simpa only [← heq, T] using ht₁ j
  · simpa only [← heq, T] using ht₂ j
  intro future
  let ideal := idealPhase K χ w M (t j)
  obtain ⟨actual, hold, hag, hfuture⟩ := OldPrimes.restorePrimeValues B M.val hBM old future ideal
  refine ⟨actual, hold, hag, hfuture, fun i => ?_⟩
  have hc : OldPrimesSpec.discrepancy B actual ideal < τ := by
    have he : OldPrimesSpec.discrepancy B actual ideal = OldPrimesSpec.discrepancy B old
        (fun p => characterStar χ p * w p * twist (t j) p) := by
      unfold OldPrimesSpec.discrepancy
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hp
      rw [hold p hprime (Finset.mem_Icc.mp hp').2]
      have hmark := hsmall p hp
      change ‖(old p : ℂ) -
        (↑(characterStar χ p * w p * twist (t j) p * stepPhase K M p) : ℂ)‖ / _ = _
      rw [hmark, mul_one]
    rw [he]
    exact ht₃ j
  have hchange := restoration_test_bound B M actual ideal hag H (g i) A hA (hg i)
  have hsum : (∑ h ∈ H, (OldPrimesSpec.discrepancy B actual ideal +
        2 * (h.natAbs : ℝ) / ((M : ℕ) : ℝ))) ≤ (H.card : ℝ) * (2 * τ) := by
    calc
      _ ≤ ∑ _h ∈ H, 2 * τ := Finset.sum_le_sum fun h hh => by linarith [hend h hh]
      _ = _ := by simp
  have hcost : A * ((H.card : ℝ) * (2 * τ)) ≤ ε / 2 := by
    have hx : A * (H.card : ℝ) ≤ (A + 1) * ((H.card : ℝ) + 1) := by
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hle : A * ((H.card : ℝ) * (2 * τ)) ≤ A * ((H.card : ℝ) * (2 * budget)) := by
      have hb : τ ≤ budget := min_le_right _ _
      gcongr
    apply hle.trans
    dsimp [budget]
    have hp : 0 < 4 * (A + 1) * ((H.card : ℝ) + 1) := by positivity
    rw [show A * ((H.card : ℝ) * (2 * (ε / (4 * (A + 1) * ((H.card : ℝ) + 1))))) =
        (2 * ε * (A * (H.card : ℝ))) / (4 * (A + 1) * ((H.card : ℝ) + 1)) by ring,
      div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hx hε.le]
  have hchange' := hchange.trans ((mul_le_mul_of_nonneg_left hsum hA).trans hcost)
  have htst := htest i
  change |(∫ x, g i x ∂(markedEmpiricalLaw ideal.circleExtend M : Measure _)) -
    ∫ x, g i x ∂(modelLaw K χ w d β : Measure _)| < ε / 2 at htst
  calc
    _ ≤ _ := abs_sub_le _ (∫ x, g i x ∂(markedEmpiricalLaw ideal.circleExtend M : Measure _)) _
    _ < ε := by linarith

end
end ComplexShiftLimits.MovingStage
