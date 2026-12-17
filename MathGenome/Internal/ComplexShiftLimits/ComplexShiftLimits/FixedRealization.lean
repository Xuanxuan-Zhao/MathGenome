import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits

open ShiftSpec ResidueSpec PhaseModelSpec FixedRealizationSpec
open PolynomialSpec (unitIntervalUniform fixedPhasePath fixedPhasePositionLaw)
open ShiftLimits.ProcessSpec (circleHaar iid)

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private map_prod_dirac map_with_constant map_sample_with_constant positionMeasure_eq
  probabilityMap_id probability_map_prodAssoc fixedReading measurable_fixedReading
  continuousAt_fixedReading from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

private def residueProbability : ProbabilityMeasure ProfiniteInt :=
  ⟨residueHaar, inferInstance⟩

private def oneNoise : ProbabilityMeasure Circle := diracProba 1

private theorem powered_one_noise (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) :
    poweredPhaseMarkedLaw χ w ν oneNoise =
      (residueProbability.prod ν).map
        (fun x => (x.1, x.2.1, fun h => localFactorPath χ w x.1 h * x.2.2 h)) := by
  have hdirac : iid oneNoise = diracProba (1 : Path Circle) := by
    apply Subtype.ext
    change Measure.infinitePi (fun _ : ℤ => Measure.dirac (1 : Circle)) = Measure.dirac 1
    exact Measure.infinitePi_dirac _
  change (residueProbability.prod (ν.prod (iid oneNoise))).map _ = _
  rw [hdirac, ← probability_map_prodAssoc, probability_map_comp _]
  · rw [map_prod_dirac, map_with_constant]
    · simp only [MeasurableEquiv.prodAssoc]
      congr 1
      funext x
      exact Prod.ext rfl (Prod.ext rfl (funext fun h => mul_one _))
    · exact (measurablePoweredPhaseSample χ w).comp
        (MeasurableEquiv.prodAssoc : (ProfiniteInt × (ℝ × Path Circle)) × Path Circle ≃ᵐ _).measurable
  · exact (MeasurableEquiv.prodAssoc : (ProfiniteInt × (ℝ × Path Circle)) × Path Circle ≃ᵐ _).measurable
  · exact measurablePoweredPhaseSample χ w

private theorem powered_fixed_model (χ : ModelCharacter) (w : Phase) (t : ℝ) (η : Circle) :
    poweredPhaseMarkedLaw χ w (fixedPhasePositionLaw t η) oneNoise =
      (residueProbability.prod unitIntervalUniform).map
        (fun x => (x.1, x.2, fun h => localFactorPath χ w x.1 h * fixedPhasePath t η x.2 h)) := by
  rw [powered_one_noise]
  have hf : Measurable (fun u => (u, fixedPhasePath t η u)) :=
    measurable_id.prodMk (measurable_fixedPhasePath t η)
  have hp : residueProbability.prod (fixedPhasePositionLaw t η) =
      (residueProbability.prod unitIntervalUniform).map
        (fun x => (x.1, (x.2, fixedPhasePath t η x.2))) := by
    have he := ProbabilityMeasure.map_prod_map residueProbability unitIntervalUniform measurable_id hf
    rw [probabilityMap_id] at he
    exact he
  rw [hp]
  exact probability_map_comp _ (measurable_fst.prodMk (hf.comp measurable_snd))
    (measurable_fst.prodMk (measurable_snd.fst.prodMk <|
      Measurable.of_eval fun h =>
        ((measurable_pi_apply h).comp ((measurableLocalFactorPath χ w).comp measurable_fst)).mul
          ((measurable_pi_apply h).comp measurable_snd.snd)))

private abbrev LocalSample := (ℝ × ProfiniteInt) × Path Circle
private abbrev FixedSample := LocalSample × (ℝ × ℝ × Circle)

/-- Read each twist at the shifted position and multiply by the centred local factor. -/
private def readFixedWord (x : FixedSample) : MarkedPhaseSample :=
  let reading := fixedReading ((x.1.1.2, x.1.1.1), x.2)
  (reading.2, reading.1.1, fun h => x.1.2 h * reading.1.2 h)

private theorem measurable_readFixedWord : Measurable readFixedWord := by
  have h := measurable_fixedReading.comp
    ((measurable_fst.fst.snd.prodMk measurable_fst.fst.fst).prodMk measurable_snd :
      Measurable (fun x : FixedSample => ((x.1.1.2, x.1.1.1), x.2)))
  exact h.snd.prodMk (h.fst.fst.prodMk (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst.snd).mul
      ((measurable_pi_apply i).comp h.fst.snd)))

private theorem continuousAt_readFixedWord {x : FixedSample} (hu : 0 < x.1.1.1)
    (hz : x.2.1 = 0) : ContinuousAt readFixedWord x := by
  have h := (continuousAt_fixedReading hu hz).comp
    ((continuous_fst.fst.snd.prodMk continuous_fst.fst.fst).prodMk continuous_snd :
      Continuous (fun x : FixedSample => ((x.1.1.2, x.1.1.1), x.2))).continuousAt
  refine h.snd.prodMk (h.fst.fst.prodMk ?_)
  exact continuousAt_pi.mpr fun i =>
    ((continuous_apply i).comp continuous_fst.snd).continuousAt.mul
      ((continuous_apply i).continuousAt.comp h.fst.snd)

private theorem readFixedWord_sample (N : Positive) (χ : ModelCharacter) (w : Phase)
    (t : ℝ) (n : ℕ) :
    readFixedWord ((((n : ℝ) / (N : ℕ), (n : ProfiniteInt)),
      fun h => CentredLocalSpec.integerLocalFactor χ w N ((n : ℤ) + h)),
      ((((N : ℕ) : ℝ)⁻¹), t, fixedPhaseCentre w t N)) =
    ((n : ProfiniteInt), (n : ℝ) / (N : ℕ),
      ShiftLimits.ProcessSpec.shiftedRow (characterStar χ * w * twist t).circleExtend n) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext h
  let k : ℤ := (n : ℤ) + h
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.property
  have he : (n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹) =
      (k : ℝ) / (N : ℕ) := by push_cast [k]; simp [div_eq_mul_inv, add_mul]
  have hp : 0 < (k : ℝ) / (N : ℕ) ↔ 0 < k := by
    rw [div_pos_iff_of_pos_right hN, Int.cast_pos]
  change CentredLocalSpec.integerLocalFactor χ w N k *
    (if 0 < (n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹) then
      fixedPhaseCentre w t N *
        Circle.exp (t * Real.log ((n : ℝ) / (N : ℕ) + (h : ℝ) * (((N : ℕ) : ℝ)⁻¹)))
    else 1) = (characterStar χ * w * twist t).circleExtend k
  rw [he]
  by_cases hk : 0 < k
  · rw [ite_eq_left (hp.mpr hk)]
    have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk.le
    have ht : twist t (N : ℕ) * Circle.exp (t * Real.log ((k : ℝ) / (N : ℕ))) =
        twist t k.toNat := by
      change Circle.exp (t * Real.log (N : ℕ)) * Circle.exp (t * Real.log ((k : ℝ) / (N : ℕ))) =
        Circle.exp (t * Real.log (k.toNat : ℝ))
      rw [hcast, Real.log_div (by exact_mod_cast hk.ne') hN.ne', ← Circle.exp_add]
      congr 1
      ring
    have hcentre : fixedPhaseCentre w t N = centreRotation w N * twist t N := rfl
    rw [hcentre, mul_assoc (centreRotation w N), ht]
    simp only [CentredLocalSpec.integerLocalFactor, ShiftSpec.extend, dite_eq_left hk,
      ShiftLimits.Phase.circleExtend]
    change characterStar χ k.toNat * w k.toNat / centreRotation w N *
        (centreRotation w N * twist t k.toNat) =
      characterStar χ k.toNat * w k.toNat * twist t k.toNat
    simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left]
  · rw [ite_eq_right (hp.not.mpr hk)]
    have hk0 : k.toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hk)
    simp [CentredLocalSpec.integerLocalFactor, ShiftSpec.extend, hk, hk0,
      ShiftLimits.Phase.circleExtend]

private theorem fixed_power_limit (N : ℕ → Positive) (χ : ModelCharacter) (w : Phase)
    (t : ℝ) (η : Circle) (hw : AdmissiblePhase w)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hc : Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)) :
    IsMarkedShiftLimitAlong (fun _ => (characterStar χ * w * twist t).circleExtend) N
      (poweredPhaseMarkedLaw χ w (fixedPhasePositionLaw t η) oneNoise) := by
  refine ⟨hN, ?_⟩
  let base := unitIntervalUniform.prod residueProbability
  let attach : ℝ × ProfiniteInt → LocalSample := fun x => (x, localFactorPath χ w x.2)
  have ha : Measurable attach :=
    measurable_id.prodMk ((measurableLocalFactorPath χ w).comp measurable_snd)
  let L (j n : ℕ) : LocalSample :=
    (((n : ℝ) / (N j : ℕ), (n : ProfiniteInt)),
      fun h => CentredLocalSpec.integerLocalFactor χ w (N j) ((n : ℤ) + h))
  have hbase : ResidueSamplingSpec.residuePositionLaw =
      residueProbability.prod unitIntervalUniform := by
    apply Subtype.ext
    change residueHaar.prod ResidueSamplingSpec.positionMeasure = _
    rw [positionMeasure_eq]
    rfl
  have hp : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => ((n : ℝ) / (N j : ℕ), (n : ProfiniteInt)))) atTop (𝓝 base) := by
    have h := (ProbabilityMeasure.continuous_map continuous_swap).continuousAt.tendsto.comp
      (ResidueSampling.residuePosition N hN)
    simpa only [Function.comp_def, ResidueSamplingSpec.residuePositionEmpirical, hbase,
      ProbabilityMeasure.prod_swap, probability_map_comp _ (measurable_of_countable _)
        measurable_swap, Prod.swap_prod_mk, base] using h
  have hL : Tendsto (fun j => (uniformPrefix (N j)).map (L j)) atTop (𝓝 (base.map attach)) :=
    CentredLocal.adjoinLocalFactor N _ base χ w hw hN hp
  -- Only the product of the centre and the cutoff twist needs to converge.
  let c (j : ℕ) : ℝ × ℝ × Circle :=
    ((((N j : ℕ) : ℝ))⁻¹, t, fixedPhaseCentre w t (N j))
  let c₀ : ℝ × ℝ × Circle := (0, t, η)
  have hct : Tendsto c atTop (𝓝 c₀) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds hc)
  let μ : ProbabilityMeasure FixedSample := (base.map attach).prod (diracProba c₀)
  let X (j n : ℕ) : FixedSample := (L j n, c j)
  have hX : Tendsto (fun j => (uniformPrefix (N j)).map (X j)) atTop (𝓝 μ) := by
    have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hL.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hct))
    simpa only [Function.comp_def, map_prod_dirac, map_sample_with_constant, X, μ] using h
  let G : Set FixedSample := {x | 0 < x.1.1.1 ∧ x.2.1 = 0}
  have hG : MeasurableSet G :=
    (measurableSet_lt measurable_const measurable_fst.fst.fst).inter
      (measurableSet_eq_fun measurable_snd.fst measurable_const)
  let put : LocalSample → FixedSample := fun a => (a, c₀)
  have hput : Measurable put := measurable_id.prodMk measurable_const
  have hμmap : μ = base.map (fun x => put (attach x)) :=
    (map_prod_dirac _ _).trans (probability_map_comp _ ha hput)
  have hfull : ∀ᵐ x ∂(μ : Measure FixedSample), x ∈ G := by
    rw [hμmap, ProbabilityMeasure.toMeasure_map]
    have hm : AEMeasurable (fun x => put (attach x)) (base : Measure _) := (hput.comp ha).aemeasurable
    refine (ae_map_iff hm hG).mpr ?_
    have hu : ∀ᵐ u ∂(unitIntervalUniform : Measure ℝ), 0 < u :=
      (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun _ hu => hu.1)
    have hp : ∀ᵐ x ∂((unitIntervalUniform : Measure ℝ).prod residueHaar), 0 < x.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
        (hu.mono fun _ hu => Eventually.of_forall fun _ => hu)
    exact hp.mono fun _ hx => ⟨hx, rfl⟩
  -- The limiting position is positive almost surely, so the endpoint branch disappears.
  have hμ : μ.map readFixedWord =
      poweredPhaseMarkedLaw χ w (fixedPhasePositionLaw t η) oneNoise := by
    rw [powered_fixed_model, hμmap]
    have hread := measurable_readFixedWord.comp (hput.comp ha)
    refine (probability_map_comp base (hput.comp ha) measurable_readFixedWord).trans ?_
    change base.map (fun a => readFixedWord (put (attach a))) = _
    have hswap : base = (residueProbability.prod unitIntervalUniform).map Prod.swap :=
      (ProbabilityMeasure.prod_swap _ _).symm
    rw [hswap]
    refine (probability_map_comp _ measurable_swap hread).trans ?_
    apply Subtype.ext
    let m : Measure (ProfiniteInt × ℝ) := residueHaar.prod (unitIntervalUniform : Measure ℝ)
    change Measure.map _ m = Measure.map _ m
    apply Measure.map_congr
    have hu : ∀ᵐ u ∂(unitIntervalUniform : Measure ℝ), 0 < u :=
      (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun _ hu => hu.1)
    have hs : ∀ᵐ x ∂(residueHaar.prod (unitIntervalUniform : Measure ℝ)), 0 < x.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
        (Eventually.of_forall fun _ => hu)
    filter_upwards [hs] with x hx
    simp [readFixedWord, attach, put, c₀, fixedReading, PolynomialSpec.fixedPhasePath, hx]
  rw [← hμ]
  exact weak_map_with_boundary _ μ X
    (fun j n => ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ),
      ShiftLimits.ProcessSpec.shiftedRow (characterStar χ * w * twist t).circleExtend n))
    readFixedWord measurable_readFixedWord (G := G)
    (fun _ hx => continuousAt_readFixedWord hx.1 hx.2) hfull hX
    0 (prefix_initial_tendsto N hN 0) (fun j n _ => (readFixedWord_sample (N j) χ w t n).symm)

theorem fixedRealization : fixedRealizationStatement := by
  intro r χ w t η N hw hN hc
  let F : Phase := characterStar χ * w * twist t
  obtain ⟨f, _, hf⟩ := prescribedPrimeLift r F ∅ (fun _ => 1) (fun p => False.elim (Finset.notMem_empty _ p.property))
  exact ⟨f, hf.1, hf.2 N _ (fixed_power_limit N χ w t η hw hN hc)⟩

theorem allFixedCentres : allFixedCentresStatement := by
  intro r χ w t hw ht η
  refine ⟨hw, ?_⟩
  change η ∈ ShiftSpec.cutoffClusterSet (fun N => centreRotation w N * twist t N)
  exact (twistedCentreCluster w hw t ht).symm ▸ Set.mem_univ η

private theorem principalAngle_one : principalAngle (1 : Phase) = fun _ => 0 := by
  funext p
  change Complex.arg ((1 : Circle) : ℂ) = 0
  simp

private theorem admissible_one : AdmissiblePhase (1 : Phase) := by
  simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights, principalAngle_one]

open private translatePreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

private theorem localFactor_trivial_ae :
    ∀ᵐ z ∂residueHaar, localFactorPath trivialCharacter 1 z = 1 := by
  have hsum : centredPrimeSum (principalAngle (1 : Phase)) = fun _ _ => 0 := by
    funext N z
    simp [ResidueSpec.centredPrimeSum, principalAngle_one]
  have hzero : TendstoInMeasure residueHaar (centredPrimeSum (principalAngle (1 : Phase)))
      atTop (fun _ => 0) := by
    rw [hsum]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hseries := tendstoInMeasure_ae_unique (centredSeriesLimit _ ⟨_, measurable_const, hzero⟩) hzero
  have hchar (z : ProfiniteInt) : localCharacter trivialCharacter z = 1 := by
    change ResidueSpec.localCharacter trivialCharacter z = 1
    unfold ResidueSpec.localCharacter
    dsimp only
    split
    · rename_i hr
      apply Subtype.ext
      exact MulChar.one_apply hr
    · rfl
  have hp : ∀ᵐ z ∂residueHaar, ∀ h : ℤ, localFactorPath trivialCharacter 1 z h = 1 := by
    rw [ae_all_iff]
    intro h
    filter_upwards [(translatePreserving h).quasiMeasurePreserving.ae_eq_comp hseries] with z hz
    change localCharacter trivialCharacter (translate h z) *
      Circle.exp (centredSeries (principalAngle 1) (translate h z)) = 1
    rw [hchar, show centredSeries (principalAngle 1) (translate h z) = 0 from hz, Circle.exp_zero, mul_one]
  exact hp.mono (fun z hz => funext hz)

private theorem powered_trivial (ν : ProbabilityMeasure (ℝ × Path Circle)) :
    poweredPhaseMarkedLaw trivialCharacter 1 ν oneNoise = residueProbability.prod ν := by
  rw [powered_one_noise]
  apply Subtype.ext
  let m : Measure (ProfiniteInt × ℝ × Path Circle) := residueProbability.prod ν
  change m.map (fun x => (x.1, x.2.1, fun h => localFactorPath trivialCharacter 1 x.1 h * x.2.2 h)) = m
  refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  have hm : MeasurableSet {x : ProfiniteInt × (ℝ × Path Circle) |
      localFactorPath trivialCharacter 1 x.1 = 1} :=
    measurableSet_eq_fun ((measurableLocalFactorPath _ _).comp measurable_fst) measurable_const
  have he : ∀ᵐ x ∂(residueHaar.prod (ν : Measure (ℝ × Path Circle))),
      localFactorPath trivialCharacter 1 x.1 = 1 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr
      (localFactor_trivial_ae.mono fun _ hz => Eventually.of_forall fun _ => hz)
  filter_upwards [he] with x hx
  change localFactorPath trivialCharacter 1 x.1 = 1 at hx
  simp [hx]

open scoped BigOperators in
private theorem rootKernel_two_one : NoiseSpec.rootKernel 2 1 = (fairSignLaw : Measure Circle) := by
  rw [show NoiseSpec.rootKernel 2 1 = _ from ShiftLimits.rootKernel_uniform 2 1 1 (one_pow _)]
  have h₀ : ShiftLimits.rootOfUnity 2 0 = 1 := by
    change Circle.exp (2 * Real.pi / 2) ^ ((0 : Fin 2).val) = 1
    exact pow_zero _
  have h₁ : ShiftLimits.rootOfUnity 2 1 = -1 := by
    change Circle.exp (2 * Real.pi / 2) ^ ((1 : Fin 2).val) = -1
    change Circle.exp (2 * Real.pi / 2) ^ (1 : ℕ) = -1
    rw [pow_one]
    apply Subtype.ext
    simp only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
    norm_num [show (2 : ℝ) * Real.pi / 2 = Real.pi by ring, Complex.exp_pi_mul_I]
  change (2 : ℝ≥0∞)⁻¹ • (∑ j : Fin 2, Measure.dirac (1 * ShiftLimits.rootOfUnity 2 j)) = _
  rw [Fin.sum_univ_two]
  change (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (1 * ShiftLimits.rootOfUnity 2 0) +
    Measure.dirac (1 * ShiftLimits.rootOfUnity 2 1)) = _
  rw [h₀, h₁, one_mul, one_mul]
  rfl

open private attachRoot attachRoot_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization

set_option maxHeartbeats 600000 in
private theorem lift_constant_one (r : Positive) (μ : ProbabilityMeasure (ProfiniteInt × ℝ)) :
    liftMarkedPhase r (μ.map (fun x => (x.1, x.2, 1))) =
      (μ.prod ⟨NoiseSpec.rootProcessKernel r 1, inferInstance⟩).map
        (fun x => (x.1.1, x.1.2, x.2)) := by
  let put (x : ProfiniteInt × ℝ) : MarkedPhaseSample := (x.1, x.2, 1)
  let reassoc (x : (ProfiniteInt × ℝ) × Path Circle) : MarkedPhaseSample :=
    (x.1.1, x.1.2, x.2)
  let ν : ProbabilityMeasure (Path Circle) := ⟨NoiseSpec.rootProcessKernel r 1, inferInstance⟩
  apply Subtype.ext
  change (attachRoot r ∘ₘ ((μ.map put) : Measure MarkedPhaseSample)) =
    (((μ.prod ν).map reassoc : ProbabilityMeasure MarkedPhaseSample) : Measure MarkedPhaseSample)
  erw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  have h1 : Measurable (fun x : ProfiniteInt × ℝ => (x.1, x.2, (1 : Path Circle))) := by fun_prop
  have h2 : Measurable (fun x : (ProfiniteInt × ℝ) × Path Circle => (x.1.1, x.1.2, x.2)) := by
    fun_prop
  ext S hS
  change ((Measure.map put (μ : Measure _)).bind (attachRoot r)) S =
    (Measure.map reassoc ((μ : Measure _).prod (ν : Measure _))) S
  rw [Measure.bind_apply hS (Kernel.aemeasurable _), lintegral_map (Kernel.measurable_coe _ hS) h1,
    Measure.map_apply h2 hS, Measure.prod_apply (h2 hS)]
  apply lintegral_congr
  intro x
  rw [attachRoot_apply, Measure.map_apply (by fun_prop) hS]
  rfl

theorem fixedFairSigns : fixedFairSignsStatement := by
  change IsAdmissiblePhaseModel (.fixed 2 trivialCharacter 1 0 1) ∧ _
  refine ⟨⟨admissible_one, ?_⟩, ?_⟩
  · let N (j : ℕ) : Positive := ⟨j+1, Nat.succ_pos _⟩
    refine ⟨N, tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id, ?_⟩
    have h (j : ℕ) : fixedPhaseCentre 1 0 (N j) = 1 := by
      change centreRotation 1 (N j) * Circle.exp (0 * Real.log (N j : ℕ)) = 1
      simp [ResidueSpec.centreRotation, principalAngle_one]
    simpa only [h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Circle)) atTop (𝓝 1))
  · change liftMarkedPhase 2 (poweredPhaseMarkedLaw trivialCharacter 1
      (fixedPhasePositionLaw 0 1) oneNoise) = _
    rw [powered_trivial]
    have hphase : PolynomialSpec.fixedPhasePath 0 1 = fun _ => 1 := by
      funext u h
      simp [PolynomialSpec.fixedPhasePath]
    have hwrite : residueProbability.prod (fixedPhasePositionLaw 0 1) =
        (residueProbability.prod unitIntervalUniform).map (fun x => (x.1, x.2, 1)) := by
      change residueProbability.prod (unitIntervalUniform.map
        (fun u => (u, PolynomialSpec.fixedPhasePath 0 1 u))) = _
      rw [hphase]
      have hf : Measurable (fun u : ℝ => (u, (1 : Path Circle))) :=
        measurable_id.prodMk measurable_const
      have h := ProbabilityMeasure.map_prod_map residueProbability unitIntervalUniform measurable_id hf
      rw [probabilityMap_id] at h
      exact h
    rw [hwrite, lift_constant_one]
    have hK : (⟨NoiseSpec.rootProcessKernel 2 1, inferInstance⟩ : ProbabilityMeasure (Path Circle)) =
        iid fairSignLaw := by
      apply Subtype.ext
      change NoiseSpec.rootProcessKernel 2 1 = Measure.infinitePi _
      simp [ShiftLimits.rootProcessKernel_eq_infinitePi, rootKernel_two_one]
    rw [hK]
    exact probability_map_prodAssoc _ _ _

open private map_rootKernel_power from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties

private theorem lift_path_power (r : Positive) (ν : ProcessLaw Circle) :
    (NoiseSpec.liftProcessLaw r ν).map (fun x h => x h ^ (r : ℕ)) = ν := by
  apply Subtype.ext
  have hp : Measurable (fun x : Path Circle => fun h => x h ^ (r : ℕ)) :=
    Measurable.of_eval fun h => (measurable_pi_apply h).pow_const _
  change ((ν : Measure (Path Circle)).bind (NoiseSpec.rootProcessKernel r)).map _ = _
  rw [Measure.map_bind (Kernel.aemeasurable _) hp.aemeasurable]
  have hK (z : Path Circle) : (NoiseSpec.rootProcessKernel r z).map
      (fun x h => x h ^ (r : ℕ)) = Measure.dirac z := by
    rw [ShiftLimits.rootProcessKernel_eq_infinitePi]
    have hm : ∀ h : ℤ, Measurable (fun x : Circle => x ^ (r : ℕ)) :=
      fun _ => measurable_id.pow_const _
    refine (Measure.infinitePi_map_pi _ hm).trans ?_
    simp only [map_rootKernel_power, Measure.infinitePi_dirac]
  simp only [hK, Measure.bind_dirac]
  rfl

private theorem lift_path_marginal (r : Positive) (ν : ProcessLaw Circle) (h : ℤ) :
    (NoiseSpec.liftProcessLaw r ν).map (fun x => x h) =
      NoiseSpec.liftLaw r (ν.map (fun x => x h)) := by
  apply Subtype.ext
  change ((ν : Measure (Path Circle)).bind (NoiseSpec.rootProcessKernel r)).map _ =
    ((ν : Measure (Path Circle)).map (fun x => x h)).bind (NoiseSpec.rootKernel r)
  rw [Measure.map_bind (Kernel.aemeasurable _) (measurable_pi_apply h).aemeasurable,
    Measure.bind_map (measurable_pi_apply h).aemeasurable (Kernel.aemeasurable _)]
  congr 1
  funext z
  rw [ShiftLimits.rootProcessKernel_eq_infinitePi, Measure.infinitePi_map_eval]

open private circleLaw_eq_of_moments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
open private haarMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots

private theorem lift_two_haar : NoiseSpec.liftLaw 2 circleHaar = circleHaar := by
  apply circleLaw_eq_of_moments
  intro b
  change NoiseSpec.fourierMoment _ b = NoiseSpec.fourierMoment _ b
  rw [NoiseSymmetry.fourierMoment_liftLaw]
  change (if (2 : ℤ) ∣ b then NoiseSpec.fourierMoment circleHaar (b / 2) else 0) =
    NoiseSpec.fourierMoment circleHaar b
  by_cases hb : b = 0
  · subst b
    simp
  · have hh {a : ℤ} (ha : a ≠ 0) : NoiseSpec.fourierMoment circleHaar a = 0 :=
      haarMoment ha
    rw [hh hb]
    split_ifs with hd
    exact hh (by
      obtain ⟨c, rfl⟩ := hd
      omega)
    rfl

private theorem one_noise_admissible :
    oneNoise ∈ NoiseSpec.circleNoise ∧ NoiseSpec.stabilizer oneNoise = {1} := by
  constructor
  · apply subset_closure
    refine ⟨fun _ => 1, ⟨⟨∅, fun _ _ _ => rfl⟩, ⟨1, zero_lt_one, fun _ _ => rfl⟩⟩, ?_⟩
    have h : NoiseSpec.stepProduct (fun _ => (1 : Circle)) = fun _ => 1 := by
      funext a
      simp [NoiseSpec.stepProduct, NoiseSpec.extendMark, dite_eq_ite]
    apply Subtype.ext
    simp [NoiseSpec.stepNoiseLaw, h, oneNoise]
    rfl
  · ext v
    change NoiseSpec.rotateLaw v oneNoise = oneNoise ↔ v = 1
    change oneNoise.map (fun z => v * z) = oneNoise ↔ v = 1
    rw [show oneNoise.map (fun z => v * z) = diracProba v by
      apply Subtype.ext
      change (Measure.dirac (1 : Circle)).map (fun z => v * z) = Measure.dirac v
      have hm : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
      exact (Measure.map_dirac' hm 1).trans (congrArg Measure.dirac (mul_one v))]
    constructor
    · intro h
      have he := congrArg (fun μ : ProbabilityMeasure Circle => (μ : Measure Circle) {v}) h
      by_contra hv
      change Measure.dirac v {v} = Measure.dirac (1 : Circle) {v} at he
      simp [show (1 : Circle) ≠ v from Ne.symm hv] at he
    · rintro rfl
      rfl

open private continuous_character from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry

private theorem dependent_of_common_squares (μ : ProcessLaw Circle)
    (hs : μ.map (fun x h => x h ^ (2 : ℕ)) = circleHaar.map (fun z => fun _ : ℤ => z))
    (h k : ℤ) : μ.map (fun x => (x h, x k)) ≠ circleHaar.prod circleHaar := by
  let f (x : Path Circle) : ℂ := (x h : ℂ) * (x k : ℂ) ^ (-1 : ℤ)
  let g (x : Circle × Circle) : ℂ := (x.1 : ℂ) ^ (2 : ℤ) * (x.2 : ℂ) ^ (-2 : ℤ)
  let sq (x : Path Circle) : Path Circle := fun i => x i ^ (2 : ℕ)
  let pair (x : Path Circle) : Circle × Circle := (x h, x k)
  let const (z : Circle) : Path Circle := fun _ => z
  have hf : Continuous f :=
    (continuous_subtype_val.comp (continuous_apply h)).mul
      ((continuous_character (-1)).comp (continuous_apply k))
  have hg : Continuous g :=
    ((continuous_character 2).comp continuous_fst).mul
      ((continuous_character (-2)).comp continuous_snd)
  have hsq : Measurable sq :=
    Measurable.of_eval fun i => (measurable_pi_apply i).pow_const _
  have hpair : Measurable pair := (measurable_pi_apply h).prodMk (measurable_pi_apply k)
  have hconst : Measurable const := Measurable.of_eval fun _ => measurable_id
  have hfg (x : Path Circle) : f (sq x) = g (pair x) := by
    simp [f, g, sq, pair, zpow_neg]
  have hc : (∫ x, f (sq x) ∂(μ : Measure (Path Circle))) = 1 := by
    have he : (μ : Measure (Path Circle)).map sq = (circleHaar : Measure Circle).map const :=
      congrArg ProbabilityMeasure.toMeasure hs
    calc
      _ = ∫ y, f y ∂((μ : Measure (Path Circle)).map sq) :=
        (integral_map hsq.aemeasurable hf.aestronglyMeasurable).symm
      _ = 1 := by
        rw [he, integral_map hconst.aemeasurable hf.aestronglyMeasurable]
        simp [f, const, zpow_neg]
  intro he
  have he' : (μ : Measure (Path Circle)).map pair =
      (circleHaar : Measure Circle).prod (circleHaar : Measure Circle) :=
    congrArg ProbabilityMeasure.toMeasure he
  have hz : (∫ x, g (pair x) ∂(μ : Measure (Path Circle))) = 0 := by
    rw [← integral_map hpair.aemeasurable hg.aestronglyMeasurable, he']
    exact (integral_prod_mul (fun z : Circle => (z : ℂ) ^ (2 : ℤ))
      (fun z : Circle => (z : ℂ) ^ (-2 : ℤ))).trans
        (by rw [haarMoment (by decide : (2 : ℤ) ≠ 0), zero_mul])
  simp_rw [hfg] at hc
  rw [hz] at hc
  exact zero_ne_one hc

theorem movingEqualSquares : movingEqualSquaresStatement := by
  let ν : ProcessLaw Circle := circleHaar.map (fun z => fun _ : ℤ => z)
  have hν : (phaseModelLaw (.moving 2 trivialCharacter 1 1 0 oneNoise)) =
      NoiseSpec.liftProcessLaw 2 ν := by
    change (liftMarkedPhase 2 (poweredPhaseMarkedLaw trivialCharacter 1
      (PolynomialSpec.polynomialPhasePositionLaw 1 0) oneNoise)).map _ = _
    rw [liftMarkedPhaseObserved, powered_trivial, polynomialPhaseOneZero]
    have hfst : ((residueProbability.prod
        ((unitIntervalUniform.prod circleHaar).map (fun x => (x.1, fun _ : ℤ => x.2)))).map
          (fun x => x.2.2)) = ν := by
      apply Subtype.ext
      let a : ℝ × Circle → ℝ × Path Circle := fun x => (x.1, fun _ => x.2)
      have ha : Measurable a :=
        measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd)
      change Measure.map (Prod.snd ∘ Prod.snd : ProfiniteInt × ℝ × Path Circle → Path Circle)
        (residueHaar.prod (Measure.map a ((unitIntervalUniform : Measure ℝ).prod
          (circleHaar : Measure Circle)))) = _
      rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_map measurable_snd ha]
      change Measure.map ((fun z : Circle => fun _ : ℤ => z) ∘ Prod.snd)
        ((unitIntervalUniform : Measure ℝ).prod (circleHaar : Measure Circle)) =
        Measure.map _ _
      rw [← Measure.map_map (Measurable.of_eval (fun _ => measurable_id) : Measurable (fun z : Circle => fun _ : ℤ => z))
        measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact congrArg (NoiseSpec.liftProcessLaw 2) hfst
  change IsAdmissiblePhaseModel (.moving 2 trivialCharacter 1 1 0 oneNoise) ∧ _
  refine ⟨⟨admissible_one, one_noise_admissible⟩, ?_⟩
  change (∀ h : ℤ, (phaseModelLaw (.moving 2 trivialCharacter 1 1 0 oneNoise)).map
    (fun x => x h) = circleHaar) ∧
      ((phaseModelLaw (.moving 2 trivialCharacter 1 1 0 oneNoise)).map (fun x h => x h ^ (2 : ℕ)) = ν) ∧
      (∀ h k : ℤ, h ≠ k → (phaseModelLaw (.moving 2 trivialCharacter 1 1 0 oneNoise)).map
        (fun x => (x h, x k)) ≠ circleHaar.prod circleHaar)
  rw [hν]
  have hs := lift_path_power 2 ν
  refine ⟨fun h => ?_, hs, fun h k _ => dependent_of_common_squares _ hs h k⟩
  rw [lift_path_marginal]
  have he : ν.map (fun x => x h) = circleHaar := by
    change (circleHaar.map (fun z => fun _ : ℤ => z)).map (fun x => x h) = _
    exact (probability_map_comp circleHaar
      (show Measurable (fun z : Circle => fun _ : ℤ => z) from
        Measurable.of_eval fun _ => measurable_id) (measurable_pi_apply h)).trans
      (probabilityMap_id _)
  rw [he, lift_two_haar]

end
end ComplexShiftLimits
