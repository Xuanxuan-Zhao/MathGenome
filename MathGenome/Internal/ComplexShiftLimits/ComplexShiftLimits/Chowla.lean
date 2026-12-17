import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Chowla
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowConvergence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FinitePhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiouvilleIndex
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiouvilleLift
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace ComplexShiftLimits.Chowla

open ChowlaSpec CorrectionLimit
open ResidueSpec (primesThrough)
open ShiftLimits.ProcessSpec (iid shiftedRow)
open ShiftLimits.SignHarmonicsSpec (fairSign liouvillePhase)
open ShiftLimits.LiftingSpec (rootSection uniformRoots)
open PhaseModelSpec (MarkedPhaseSample)
open private exact_generator exact_iff_exceptional one_exact
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FinitePhase
open private trivialCharacter twist_zero
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
open private liftMarkedPhase_as_sample selectMarkedRoots selectRoots measurable_selectMarkedRoots
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
open private lift_two_point_one
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiouvilleLift

noncomputable section

private theorem liouville_square : liouvillePhase ^ (2 : ℕ) = 1 := by
  obtain ⟨_, χ, hχ, hs, _⟩ := LiouvilleIndex.leastPower
  exact hs.trans (ShiftLimits.Phase.characterStar_of_conductor_one χ hχ)

set_option backward.isDefEq.respectTransparency false in
private theorem liouville_exact : ApproximationSpec.exactPowers liouvillePhase =
    (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) := by
  classical
  obtain ⟨e, he⟩ := exact_generator (g := liouvillePhase) 2 liouville_square
  change ApproximationSpec.exactPowers liouvillePhase =
    (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) at he
  have hmem : (2 : ℤ) ∈ ApproximationSpec.exactPowers liouvillePhase :=
    ⟨trivialCharacter, 1, 0, by
      change ApproximationSpec.IsExactPretence
        (liouvillePhase ^ ((2 : ℕ) : ℤ)) trivialCharacter 1 0
      rw [zpow_natCast, liouville_square]
      exact one_exact⟩
  rw [he] at hmem
  have hdiv : (e : ℕ) ∣ 2 := by exact_mod_cast Int.mem_zmultiples_iff.mp hmem
  have he1 : (e : ℕ) ≠ 1 := by
    intro he1
    have h : (1 : ℤ) ∈ ApproximationSpec.exactPowers liouvillePhase := by
      rw [he, he1]
      simp
    obtain ⟨χ, hχ⟩ := (exact_iff_exceptional (g := liouvillePhase) 2 liouville_square 1).mp h
    apply LiouvilleIndex.noFirstPower χ
    unfold LiouvilleIndexSpec.HasSummablePrimeExceptions
    have hs : Summable ({p : ℕ | p.Prime}.indicator (fun p =>
        if liouvillePhase p ≠ ResidueSpec.characterStar χ p then (p : ℝ)⁻¹ else 0)) :=
      summable_subtype_iff_indicator.mp (by
        change Summable (fun p : Nat.Primes =>
          if liouvillePhase p.val ≠ ResidueSpec.characterStar χ p.val then (p.val : ℝ)⁻¹ else 0)
        simpa only [pow_one] using hχ)
    refine hs.congr fun p => ?_
    by_cases hp : p.Prime <;> by_cases heq : liouvillePhase p = ResidueSpec.characterStar χ p <;>
      simp [Set.indicator, hp, heq, one_div]
  have he2 : (e : ℕ) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact (he1 h).elim
    · exact h
  simpa [he2] using he

private theorem fixed_centre_one (N : Positive) :
    PhaseModelSpec.fixedPhaseCentre 1 0 N = 1 := by
  simp [PhaseModelSpec.fixedPhaseCentre, ResidueSpec.centreRotation,
    ResidueSpec.principalAngle, twist_zero, ShiftLimits.Phase.one_eval]

private abbrev constantPoweredLaw : MarkedLaw Circle :=
  PhaseModelSpec.poweredPhaseMarkedLaw trivialCharacter 1
    (PolynomialSpec.fixedPhasePositionLaw 0 1) ⟨Measure.dirac 1, inferInstance⟩

private theorem powered_fst :
    (constantPoweredLaw : Measure MarkedPhaseSample).map Prod.fst = ResidueSpec.residueHaar := by
  let f := fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
    (x.1, x.2.1.1, PhaseModelSpec.poweredPhaseWord trivialCharacter 1 x.1 x.2.1.2 x.2.2)
  change ((ResidueSpec.residueHaar.prod _).map f).map Prod.fst = _
  rw [Measure.map_map measurable_fst (measurablePoweredPhaseSample trivialCharacter 1)]
  change (ResidueSpec.residueHaar.prod _).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem powered_path_one :
    ∀ᵐ x ∂(constantPoweredLaw : Measure MarkedPhaseSample), x.2.2 = (1 : Path Circle) := by
  have hN : Tendsto (fun j => (Nat.succPNat j : ℕ)) atTop atTop :=
    tendsto_PNat_val_atTop_atTop.comp
      (Nat.succPNat_mono.tendsto_atTop_atTop fun n => ⟨n.val, Nat.le_succ n.val⟩)
  have h := (fixedPoweredWordLimit 1 Nat.succPNat trivialCharacter 1 0 1 hN one_exact
    (by simpa only [fixed_centre_one] using tendsto_const_nhds)).2
  let f := fun x : MarkedPhaseSample => x.2.2
  have hf : Continuous f := continuous_snd.snd
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf
  have he (N : Positive) : (markedEmpiricalLaw
      (ShiftSpec.extend (fun n : Positive => (1 : Phase) n.val)) N).map f =
      diracProba (1 : Path Circle) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((uniformPrefix N : Measure ℕ).map _).map f = Measure.dirac _
    rw [Measure.map_map hf.measurable (measurable_of_countable _)]
    have hrow : f ∘ (fun n : ℕ => ((n : ProfiniteInt), (n : ℝ) / (N.val : ℝ),
        shiftedRow (ShiftSpec.extend (fun m : Positive => (1 : Phase) m.val)) n)) =
        fun _ => (1 : Path Circle) := by
      funext n i
      simp [f, shiftedRow, ShiftSpec.extend, ShiftLimits.Phase.one_eval]
    rw [hrow, Measure.map_const, measure_univ, one_smul]
  have hdirac : (constantPoweredLaw.map f : ProbabilityMeasure (Path Circle)) =
      diracProba 1 := tendsto_nhds_unique (by simpa only [he] using hmap) tendsto_const_nhds
  have heq : (constantPoweredLaw : Measure MarkedPhaseSample).map f = Measure.dirac 1 :=
    congrArg ProbabilityMeasure.toMeasure hdirac
  have ha : ∀ᵐ y ∂(constantPoweredLaw : Measure MarkedPhaseSample).map f, y = (1 : Path Circle) := by
    rw [heq]
    simp [ae_dirac_eq]
  exact (ae_map_iff hf.measurable.aemeasurable (measurableSet_singleton _)).1 ha

private theorem roots_two : uniformRoots 2 = fairSign := by
  apply ProbabilityMeasure.toMeasure_injective
  have h := congrArg ProbabilityMeasure.toMeasure lift_two_point_one
  change NoiseSpec.rootKernel 2 ∘ₘ Measure.dirac 1 = _ at h
  rw [Measure.dirac_bind (Kernel.measurable _), ShiftLimits.rootKernel_apply] at h
  have hr : ShiftLimits.rootSection 2 (1 : Circle) = 1 := by simp [ShiftLimits.rootSection, rootSection]
  rw [hr] at h
  simpa [ShiftLimits.rotateLaw, ShiftLimits.ProcessSpec.rotateLaw, Measure.map_id] using h

private def forgetPosition (x : MarkedPhaseSample) : SignSample := (x.1, x.2.2)

private theorem fixed_sign_law :
    (PhaseModelSpec.phaseModelMarkedLaw (.fixed 2 trivialCharacter 1 0 1)).map forgetPosition =
      signSampleLaw := by
  let μ : Measure MarkedPhaseSample := constantPoweredLaw
  let ν : Measure (Path Circle) := iid (uniformRoots 2)
  have hf : Measurable forgetPosition := measurable_fst.prodMk measurable_snd.snd
  apply ProbabilityMeasure.toMeasure_injective
  change (PhaseModelSpec.liftMarkedPhase 2 constantPoweredLaw : Measure _).map forgetPosition = _
  rw [liftMarkedPhase_as_sample, Measure.map_map hf (measurable_selectMarkedRoots 2)]
  have ha : ∀ᵐ x ∂μ.prod ν, x.1.2.2 = (1 : Path Circle) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae powered_path_one
  rw [Measure.map_congr (show forgetPosition ∘ selectMarkedRoots 2
      =ᵐ[μ.prod ν] Prod.map Prod.fst id from by
    filter_upwards [ha] with x hx
    have hr : rootSection 2 (1 : Circle) = 1 := by simp [rootSection]
    change (x.1.1, fun h => rootSection 2 (x.1.2.2 h) * x.2 h) = (x.1.1, x.2)
    rw [hx]
    congr 1
    funext j
    change rootSection 2 1 * x.2 j = x.2 j
    rw [hr, one_mul])]
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, powered_fst]
  simp [ν, roots_two, signSampleLaw]

private def empiricalSignLaw (N : Positive) : ProbabilityMeasure SignSample :=
  (uniformPrefix N).map fun n : ℕ => ((n : ProfiniteInt), shiftedRow liouvillePhase.circleExtend n)

private theorem sign_limit : Tendsto empiricalSignLaw atTop (𝓝 signSampleLaw) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro N hN
  have hpret : ApproximationSpec.IsExactPretence (liouvillePhase ^ (2 : ℕ)) trivialCharacter 1 0 := by
    rw [liouville_square]
    exact one_exact
  have ht := (ExactLimits.markedLimit liouvillePhase 2 trivialCharacter 1 0 liouville_exact
    hpret N 1
    (tendsto_PNat_val_atTop_atTop.comp hN)
    (by simpa only [fixed_centre_one] using tendsto_const_nhds)).2
  have hf : Continuous forgetPosition := continuous_fst.prodMk continuous_snd.snd
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hf
  rw [fixed_sign_law] at hm
  refine hm.congr fun j => ?_
  apply ProbabilityMeasure.toMeasure_injective
  change ((uniformPrefix (N j) : Measure ℕ).map _).map forgetPosition = _
  rw [Measure.map_map hf.measurable (measurable_of_countable _)]
  rfl

private theorem signed_liouville (m : ℤ) :
    (liouvillePhase.circleExtend m : ℂ) = ShiftSpec.extend liouvilleValue m := by
  rw [← phaseExtension liouvillePhase]
  by_cases hm : 0 < m
  · simp only [ShiftSpec.extend, dite_eq_left hm, liouvilleValue]
    change (liouvillePhase m.toNat : ℂ) = (ArithmeticFunction.liouville m.toNat : ℂ)
    rw [ArithmeticFunction.liouville_apply (show m.toNat ≠ 0 by omega)]
    change (((-1 : Circle) ^ ArithmeticFunction.cardFactors m.toNat : Circle) : ℂ) = _
    simp
  · simp [ShiftSpec.extend, hm]

private theorem signed_moebius (n : ℕ) (h : ℤ) :
    ShiftSpec.extend moebiusValue ((n : ℤ) + h) =
      (liouvillePhase.circleExtend ((n : ℤ) + h) : ℂ) *
        shiftedCorrection squarefreeCorrection h n := by
  rw [signed_liouville]
  by_cases hm : 0 < (n : ℤ) + h
  · simp only [CorrectionLimitSpec.shiftedCorrection, ShiftSpec.extend, dite_eq_left hm]
    let m : Positive := ⟨((n : ℤ) + h).toNat, by omega⟩
    change (ArithmeticFunction.moebius m.val : ℂ) =
      (ArithmeticFunction.liouville m.val : ℂ) * PowerCorrectionSpec.extendPrimePowers
        squarefreeCorrection m
    rw [squarefreeCorrectionFormula.2]
    by_cases hs : Squarefree m.val
    · rw [ite_eq_left hs, mul_one, ArithmeticFunction.moebius_apply_of_squarefree hs,
        ArithmeticFunction.liouville_apply m.ne_zero]
    · simp [hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
  · simp [CorrectionLimitSpec.shiftedCorrection, ShiftSpec.extend, hm]

private theorem measurable_mask : Measurable squarefreeMask := by
  classical
  have hm (p : Nat.Primes) : MeasurableSet
      {z : ProfiniteInt | ResidueSpec.residue (p.val ^ 2) z ≠ 0} := by
    let _ : NeZero (p.val ^ 2) := ⟨pow_ne_zero _ p.property.ne_zero⟩
    exact (OrdinaryV89.ProfiniteInt.continuous_residue _).measurable
      (measurableSet_singleton 0).compl
  have hs : MeasurableSet {z : ProfiniteInt | ∀ p : Nat.Primes,
      ResidueSpec.residue (p.val ^ 2) z ≠ 0} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter hm
  exact Measurable.ite hs measurable_const measurable_const

private theorem continuous_translate (h : ℤ) : Continuous (ResidueSpec.translate h) :=
  continuous_id.add continuous_const

private theorem measurable_limitObservation : Measurable limitObservation := by
  refine measurable_fst.prodMk (Measurable.of_eval fun h => ?_)
  have hs : Measurable (fun x : SignSample => (x.2 h : ℂ)) :=
    (continuous_subtype_val.comp ((continuous_apply h).comp continuous_snd)).measurable
  exact hs.prodMk (hs.mul (measurable_mask.comp ((continuous_translate h).measurable.comp
    measurable_fst)))

private theorem residue_mask_ae :
    ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ h : ℤ,
      PowerCorrectionSpec.residueCorrection squarefreeCorrection (ResidueSpec.translate h z) =
        squarefreeMask (ResidueSpec.translate h z) := by
  classical
  have hempty : Summable (fun p : (∅ : Set Nat.Primes) => 1 / (p.val.val : ℝ)) :=
    hasSum_empty.summable
  filter_upwards [finiteProduct ∅ squarefreeCorrection squarefreeCorrectionFormula.1 hempty,
    ResidueBasics.valuationsFinite] with z hz hf h
  obtain ⟨s, hout, hprod⟩ := hz h
  let y := ResidueSpec.translate h z
  have hlocal (p : Nat.Primes) : squarefreeCorrection p (ResidueSpec.valuation p y) =
      if ResidueSpec.residue (p.val ^ 2) y = 0 then 0 else 1 := by
    have hne : y p ≠ 0 := fun hh => hf p h (extendedValuationAtZero p y hh)
    have hr := leExtendedValuationIffResidueZero p y 2
    rw [extendedValuationOfNonzero p y hne] at hr
    have hr' : 2 ≤ ResidueSpec.valuation p y ↔ ResidueSpec.residue (p.val ^ 2) y = 0 := by
      simpa using hr
    by_cases hp : ResidueSpec.residue (p.val ^ 2) y = 0
    · have := hr'.2 hp
      simp [CorrectionLimitSpec.squarefreeCorrection, hp, show ¬ ResidueSpec.valuation p y ≤ 1 by omega]
    · have := mt hr'.1 hp
      simp [CorrectionLimitSpec.squarefreeCorrection, hp, show ResidueSpec.valuation p y ≤ 1 by omega]
  change PowerCorrectionSpec.residueCorrection squarefreeCorrection y = squarefreeMask y
  rw [hprod]
  by_cases hall : ∀ p : Nat.Primes, ResidueSpec.residue (p.val ^ 2) y ≠ 0
  · rw [squarefreeMask, ite_eq_left hall]
    apply Finset.prod_eq_one
    intro p _
    change squarefreeCorrection p (ResidueSpec.valuation p y) = 1
    rw [hlocal, ite_eq_right (hall p)]
  · push Not at hall
    obtain ⟨p, hp⟩ := hall
    have hp0 : squarefreeCorrection p (ResidueSpec.valuation p y) = 0 := by rw [hlocal, ite_eq_left hp]
    have hps : p ∈ s := by
      by_contra hp'
      exact zero_ne_one (hp0.symm.trans (hout p hp'))
    rw [Finset.prod_eq_zero hps hp0]
    simp [squarefreeMask, show ¬ (∀ q : Nat.Primes, ResidueSpec.residue (q.val ^ 2) y ≠ 0)
      from fun hq => hq p hp]

private theorem capped_continuous (D K : ℕ) : Continuous (cappedCorrection squarefreeCorrection D K) := by
  obtain ⟨F, hF⟩ := cappedCorrectionReading squarefreeCorrection D K
  let pcoord (p : primesThrough D) : ProfiniteInt → ZMod (p.val.val ^ K) :=
    ResidueSpec.residue (p.val.val ^ K)
  have hc (p : primesThrough D) : Continuous (pcoord p) := by
    let _ : NeZero (p.val.val ^ K) := ⟨pow_ne_zero _ p.val.property.ne_zero⟩
    exact OrdinaryV89.ProfiniteInt.continuous_residue _
  exact ((continuous_of_discreteTopology (f := F)).comp (continuous_pi hc)).congr
    (fun z => hF z)

private theorem integral_close {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (f : Y →ᵇ ℝ) {g k : X → Y} (hg : Measurable g) (hk : Measurable k)
    {A : Set X} (hA : MeasurableSet A) (h : ∀ᵐ x ∂μ, x ∉ A → g x = k x) :
    dist (∫ x, f (g x) ∂μ) (∫ x, f (k x) ∂μ) ≤ 2 * ‖f‖ * μ.real A := by
  have hi (u : X → Y) (hu : Measurable u) : Integrable (fun x => f (u x)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp hu).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x => f.norm_coe_le_norm (u x))
  rw [dist_eq_norm, ← integral_sub (hi g hg) (hi k hk)]
  refine norm_integral_le_of_norm_le ((integrable_const (2 * ‖f‖)).indicator hA) ?_ |>.trans_eq ?_
  · filter_upwards [h] with x hx
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA]
      linarith [norm_sub_le (f (g x)) (f (k x)), f.norm_coe_le_norm (g x),
        f.norm_coe_le_norm (k x)]
    · simp [Set.indicator_of_notMem hxA, hx hxA]
  · rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm]

private abbrev Window (H : Finset ℤ) := ProfiniteInt × (H → ℂ × ℂ)

private def windowProjection (H : Finset ℤ) (x : ProfiniteInt × Path (ℂ × ℂ)) : Window H :=
  (x.1, fun h => x.2 h)

private theorem continuous_window (H : Finset ℤ) : Continuous (windowProjection H) :=
  continuous_fst.prodMk (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd)

private def approxWindow (H : Finset ℤ) (D K : ℕ) (x : SignSample) : Window H :=
  (x.1, fun h => ((x.2 h : ℂ), (x.2 h : ℂ) *
    cappedCorrection squarefreeCorrection D K (ResidueSpec.translate h x.1)))

private theorem continuous_approx (H : Finset ℤ) (D K : ℕ) :
    Continuous (approxWindow H D K) := by
  refine continuous_fst.prodMk (continuous_pi fun h => ?_)
  have hs : Continuous (fun x : SignSample => (x.2 h : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply h.val).comp continuous_snd)
  exact hs.prodMk (hs.mul ((capped_continuous D K).comp
    ((continuous_translate h.val).comp continuous_fst)))

theorem jointLimit : jointLimitStatement := by
  classical
  apply tendsto_iff_seq_tendsto.mpr
  intro N hN
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (6 * (‖f‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have herr : 2 * ‖f‖ * δ < ε / 3 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hempty : Summable (fun p : (∅ : Set Nat.Primes) => 1 / (p.val.val : ℝ)) :=
    hasSum_empty.summable
  obtain ⟨D, hD⟩ := jointApproximation ∅ squarefreeCorrection squarefreeCorrectionFormula.1
    hempty H hδ
  obtain ⟨K, hK⟩ := hD D le_rfl
  obtain ⟨hNerr, hzerr⟩ := hK K le_rfl
  let sample (n : ℕ) : SignSample := ((n : ProfiniteInt), shiftedRow liouvillePhase.circleExtend n)
  let actual (n : ℕ) : Window H := ((n : ProfiniteInt), fun h =>
    (ShiftSpec.extend liouvilleValue ((n : ℤ) + h),
      ShiftSpec.extend moebiusValue ((n : ℤ) + h)))
  let target : SignSample → Window H := windowProjection H ∘ limitObservation
  let approx := approxWindow H D K
  have ha := (continuous_approx H D K).measurable
  have ht := (continuous_window H).measurable.comp measurable_limitObservation
  have happ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (sign_limit.comp hN) (continuous_approx H D K)
  have hmid := Metric.tendsto_nhds.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp happ) f) (ε / 3) (by positivity)
  change (∀ᶠ j in atTop, dist
    (∫ x, f x ∂((empiricalSignLaw (N j)).map approx : Measure (Window H)))
    (∫ x, f x ∂(signSampleLaw.map approx : Measure (Window H))) < ε / 3) at hmid
  simp only [ProbabilityMeasure.toMeasure_map] at hmid
  have hmid' : ∀ᶠ j : ℕ in atTop,
      dist (∫ n, f (approx (sample n)) ∂(uniformPrefix (N j) : Measure ℕ))
        (∫ x, f (approx x) ∂(signSampleLaw : Measure SignSample)) < ε / 3 := by
    filter_upwards [hmid] with j hj
    rw [integral_map ha.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map ha.aemeasurable f.continuous.measurable.aestronglyMeasurable] at hj
    change dist
      (∫ x, f (approx x) ∂((uniformPrefix (N j) : Measure ℕ).map sample))
      (∫ x, f (approx x) ∂(signSampleLaw : Measure SignSample)) < ε / 3 at hj
    rwa [integral_map (f := fun x : SignSample => f (approx x))
      (measurable_of_countable sample).aemeasurable
      (f.continuous.measurable.comp ha).aestronglyMeasurable] at hj
  let E : Set ProfiniteInt := {z | ∃ h ∈ H,
    PowerCorrectionSpec.residueCorrection squarefreeCorrection (ResidueSpec.translate h z) ≠
      cappedCorrection squarefreeCorrection D K (ResidueSpec.translate h z)}
  have hE : MeasurableSet E := by
    have hs : E = ⋃ h ∈ H, {z | PowerCorrectionSpec.residueCorrection squarefreeCorrection
      (ResidueSpec.translate h z) ≠
        cappedCorrection squarefreeCorrection D K (ResidueSpec.translate h z)} := by
      ext z
      simp [E]
    rw [hs]
    refine MeasurableSet.biUnion H.countable_toSet fun h _ => ?_
    exact (measurableSet_eq_fun
      ((measurableResidueCorrection _).comp (continuous_translate h).measurable)
      ((capped_continuous D K).measurable.comp (continuous_translate h).measurable)).compl
  have hEbound : ResidueSpec.residueHaar.real E < δ := by
    refine (measureReal_mono ?_).trans_lt hzerr
    intro z hz
    obtain ⟨h, hh, he⟩ := hz
    exact ⟨h, hh, fun eq => he (congrArg Prod.fst eq)⟩
  have hp : MeasurePreserving (Prod.fst : SignSample → ProfiniteInt)
      (signSampleLaw : Measure SignSample) ResidueSpec.residueHaar :=
    measurePreserving_fst
  have hEnd : dist (∫ x, f (approx x) ∂(signSampleLaw : Measure SignSample))
      (∫ x, f (target x) ∂(signSampleLaw : Measure SignSample)) < ε / 3 := by
    refine (integral_close _ f ha ht (hE.preimage measurable_fst) ?_).trans_lt ?_
    · filter_upwards [hp.quasiMeasurePreserving.ae residue_mask_ae] with x hx hout
      refine Prod.ext rfl (funext fun h => Prod.ext rfl ?_)
      have hv := not_ne_iff.mp
        (show ¬ (PowerCorrectionSpec.residueCorrection squarefreeCorrection
          (ResidueSpec.translate h x.1) ≠ cappedCorrection squarefreeCorrection D K
          (ResidueSpec.translate h x.1)) from fun hn => hout ⟨h, h.property, hn⟩)
      change (x.2 h : ℂ) * cappedCorrection squarefreeCorrection D K
        (ResidueSpec.translate h x.1) = (x.2 h : ℂ) * squarefreeMask (ResidueSpec.translate h x.1)
      rw [← hx h, ← hv]
    · rw [measureReal_def, ← Measure.map_apply measurable_fst hE, hp.map_eq, ← measureReal_def]
      exact (mul_le_mul_of_nonneg_left hEbound.le (by positivity)).trans_lt herr
  filter_upwards [hmid', (tendsto_PNat_val_atTop_atTop.comp hN).eventually hNerr] with j hj he
  let A : Set ℕ := {n | ∃ h ∈ H, observation (shiftedCorrection squarefreeCorrection h n) ≠
    observation (cappedCorrection squarefreeCorrection D K (ResidueSpec.translate h (n : ProfiniteInt)))}
  have hStart : dist (∫ n, f (actual n) ∂(uniformPrefix (N j) : Measure ℕ))
      (∫ n, f (approx (sample n)) ∂(uniformPrefix (N j) : Measure ℕ)) < ε / 3 := by
    refine (integral_close _ f (measurable_of_countable _) (measurable_of_countable _)
      (MeasurableSet.of_discrete : MeasurableSet A) (Eventually.of_forall fun n hn => ?_)).trans_lt ?_
    · refine Prod.ext rfl (funext fun h => Prod.ext (signed_liouville _).symm ?_)
      have hv := congrArg Prod.fst (not_ne_iff.mp (fun hd => hn ⟨h, h.property, hd⟩))
      change ShiftSpec.extend moebiusValue ((n : ℤ) + h) =
        (liouvillePhase.circleExtend ((n : ℤ) + h) : ℂ) *
          cappedCorrection squarefreeCorrection D K (ResidueSpec.translate h (n : ProfiniteInt))
      change shiftedCorrection squarefreeCorrection h n =
        cappedCorrection squarefreeCorrection D K (ResidueSpec.translate h (n : ProfiniteInt)) at hv
      rw [signed_moebius, hv]
    · exact (mul_le_mul_of_nonneg_left (he (N j).pos).le (by positivity)).trans_lt herr
  change dist (∫ y, f y ∂((pairedEmpiricalLaw (N j)).map (windowProjection H) : Measure _))
    (∫ y, f y ∂((signSampleLaw.map limitObservation).map (windowProjection H) : Measure _)) < ε
  simp only [ProbabilityMeasure.toMeasure_map, pairedEmpiricalLaw]
  rw [Measure.map_map (continuous_window H).measurable (measurable_of_countable _),
    Measure.map_map (continuous_window H).measurable measurable_limitObservation,
    integral_map (measurable_of_countable _).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map ht.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  change dist (∫ n, f (actual n) ∂(uniformPrefix (N j) : Measure ℕ))
    (∫ x, f (target x) ∂(signSampleLaw : Measure SignSample)) < ε
  refine (dist_triangle4 _
    (∫ n, f (approx (sample n)) ∂(uniformPrefix (N j) : Measure ℕ))
    (∫ x, f (approx x) ∂(signSampleLaw : Measure SignSample)) _).trans_lt ?_
  linarith only [hStart, hj, hEnd]

open private integral_uniformPrefix
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
open private fairSign_moment
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.SignHarmonics

private def clip (z : ℂ) : ℂ := z / (↑(max 1 ‖z‖) : ℂ)

private theorem clip_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : clip z = z := by
  simp [clip, max_eq_left hz]

private theorem continuous_clip : Continuous clip := by
  apply continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
  intro z
  change (↑(max 1 ‖z‖) : ℂ) ≠ 0
  exact_mod_cast (show max 1 ‖z‖ ≠ 0 from ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))

private theorem norm_clip (z : ℂ) : ‖clip z‖ ≤ 1 := by
  rw [clip, norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  exact (div_le_one (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_right _ _)

private def pick (masked : Bool) (w : ℂ × ℂ) : ℂ := if masked then w.2 else w.1

private def momentTest (H : Finset ℤ) (a : ℤ → ℕ) (masked : Bool) :
    (ProfiniteInt × Path (ℂ × ℂ)) →ᵇ ℂ := by
  let F : (ProfiniteInt × Path (ℂ × ℂ)) → ℂ :=
    fun x => ∏ h ∈ H, clip (pick masked (x.2 h)) ^ a h
  have hp : Continuous (pick masked) := by
    cases masked
    · exact continuous_fst
    · exact continuous_snd
  have hc : Continuous F := continuous_finsetProd _ fun h _ =>
    (continuous_clip.comp (hp.comp ((continuous_apply h).comp continuous_snd))).pow _
  have hb (x : ProfiniteInt × Path (ℂ × ℂ)) : ‖F x‖ ≤ 1 := by
    dsimp [F]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun h _ => norm_nonneg _) (fun h _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_clip _) )
  exact BoundedContinuousFunction.mkOfBound ⟨F, hc⟩ 2 fun x y => by
    change dist (F x) (F y) ≤ 2
    rw [dist_eq_norm]
    linarith [norm_sub_le (F x) (F y), hb x, hb y]

private theorem liouville_norm (m : ℤ) : ‖ShiftSpec.extend liouvilleValue m‖ ≤ 1 := by
  rw [← signed_liouville, Circle.norm_coe]

private theorem moebius_norm (m : ℤ) : ‖ShiftSpec.extend moebiusValue m‖ ≤ 1 := by
  by_cases hm : 0 < m
  · simp only [ShiftSpec.extend, dite_eq_left hm, moebiusValue]
    rcases ArithmeticFunction.moebius_eq_or m.toNat with h | h | h <;> simp [h]
  · simp [ShiftSpec.extend, hm]

private theorem norm_mask (z : ProfiniteInt) : ‖squarefreeMask z‖ ≤ 1 := by
  unfold squarefreeMask
  split <;> simp

private theorem arithmetic_moment (N : Positive) (H : Finset ℤ) (a : ℤ → ℕ) (b : Bool) :
    (∫ x, momentTest H a b x ∂(pairedEmpiricalLaw N : Measure _)) =
      correlationAverage (if b then moebiusValue else liouvilleValue) H a N := by
  rw [pairedEmpiricalLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_of_countable _).aemeasurable
      (momentTest H a b).continuous.measurable.aestronglyMeasurable, integral_uniformPrefix]
  simp only [correlationAverage, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  change (∏ h ∈ H, clip (pick b (ShiftSpec.extend liouvilleValue ((n : ℤ) + h),
      ShiftSpec.extend moebiusValue ((n : ℤ) + h))) ^ a h) = _
  apply Finset.prod_congr rfl
  intro h _
  cases b
  · exact congrArg (· ^ a h) (clip_eq (liouville_norm _))
  · exact congrArg (· ^ a h) (clip_eq (moebius_norm _))

private theorem iid_odd_moment (H : Finset ℤ) (a : ℤ → ℕ) (hodd : ∃ h ∈ H, Odd (a h)) :
    (∫ y : Path Circle, ∏ h ∈ H, (y h : ℂ) ^ a h ∂(iid fairSign : Measure _)) = 0 := by
  obtain ⟨h, hh, ho⟩ := hodd
  change ShiftLimits.processMoment (ShiftLimits.iid fairSign) H (fun i => (a i : ℤ)) = 0
  rw [ShiftLimits.processMoment_iid]
  apply Finset.prod_eq_zero hh
  change ShiftLimits.fourierMoment ShiftLimits.fairSign (a h : ℤ) = 0
  rw [fairSign_moment, ite_eq_right]
  obtain ⟨k, hk⟩ := ho
  rintro ⟨l, hl⟩
  omega

private theorem limit_moment (H : Finset ℤ) (a : ℤ → ℕ) (b : Bool)
    (hodd : ∃ h ∈ H, Odd (a h)) :
    (∫ x, momentTest H a b x ∂(signSampleLaw.map limitObservation : Measure _)) = 0 := by
  let multiplier := fun (z : ProfiniteInt) (h : ℤ) =>
    if b then squarefreeMask (ResidueSpec.translate h z) else (1 : ℂ)
  rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_limitObservation.aemeasurable
    (momentTest H a b).continuous.measurable.aestronglyMeasurable]
  have hpoint (x : SignSample) :
      momentTest H a b (limitObservation x) =
        (∏ h ∈ H, multiplier x.1 h ^ a h) * (∏ h ∈ H, (x.2 h : ℂ) ^ a h) := by
    rw [← Finset.prod_mul_distrib]
    change (∏ h ∈ H, clip (pick b ((x.2 h : ℂ),
      (x.2 h : ℂ) * squarefreeMask (ResidueSpec.translate h x.1))) ^ a h) = _
    apply Finset.prod_congr rfl
    intro h _
    cases b
    · simp [pick, multiplier, clip_eq (show ‖(x.2 h : ℂ)‖ ≤ 1 by simp)]
    · have hb : ‖(x.2 h : ℂ) * squarefreeMask (ResidueSpec.translate h x.1)‖ ≤ 1 := by
        simpa [norm_mul] using norm_mask (ResidueSpec.translate h x.1)
      change clip ((x.2 h : ℂ) * squarefreeMask (ResidueSpec.translate h x.1)) ^ a h = _
      rw [clip_eq hb, mul_pow, mul_comm]
      rfl
  simp_rw [hpoint]
  change (∫ x : SignSample, (∏ h ∈ H, multiplier x.1 h ^ a h) *
    (∏ h ∈ H, (x.2 h : ℂ) ^ a h) ∂(ResidueSpec.residueHaar.prod (iid fairSign : Measure _))) = 0
  exact (integral_prod_mul
    (μ := ResidueSpec.residueHaar) (ν := (iid fairSign : Measure (Path Circle)))
    (fun z : ProfiniteInt => ∏ h ∈ H, multiplier z h ^ a h)
    (fun y : Path Circle => ∏ h ∈ H, (y h : ℂ) ^ a h)).trans
      (by rw [iid_odd_moment H a hodd, mul_zero])

theorem correlations : correlationsStatement := by
  intro H a _ hodd
  have ht (b : Bool) : Tendsto
      (correlationAverage (if b then moebiusValue else liouvilleValue) H a) atTop (𝓝 0) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp jointLimit
      (momentTest H a b)
    simpa only [arithmetic_moment, limit_moment H a b hodd] using h
  exact ⟨ht false, ht true⟩

end
end ComplexShiftLimits.Chowla
