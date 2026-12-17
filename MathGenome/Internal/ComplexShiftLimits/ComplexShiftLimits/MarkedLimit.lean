import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedSeparation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkedLimit
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits

abbrev PrescribedMarkLimits := MarkedLimitSpec.PrescribedMarkLimits

namespace MarkedLimit
open NoiseDataSpec MarkExtractionSpec MarkedLargeSpec MarkedSeparationSpec SmallPrimeMomentsSpec
  SmallPartMomentsSpec
open NoiseSpec (PartSize IsIntervalStepMark)
open ShiftLimits.BinIntensitySpec (WeakLimit)
open private norm_character continuous_character primeAmbientStrip
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge
open private character_add measurable_stepLarge
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedSeparation
open private fourierMoment_map continuousCircleCharacter circleCharacter_exp tendsto_of_fourierMoments
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw
open private intensity_eq memLp_centred tailEnergy tendsto_tailEnergy
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
open private lowerSize lowerSize_closed squaredAngleMeasure_univ markLimit_fiber
  measurable_includePositive atZero_measurable middleEnergy_tendsto primeBand_energy
  stepBandMeasure stepMiddleMoment_le primeAngleEnergy_le primeMarkMeasure_lintegral primesThrough
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem character_exp (b : ℤ) (t : ℝ) :
    (Circle.exp t : ℂ) ^ b = character b t := by
  rw [circleCharacter_exp, character]
  ring_nf

private def fourierConstant (b : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ‖(b : ℂ)‖)

private theorem character_error (b : ℤ) (x y : ℝ) :
    ‖character b x - character b y‖ₑ ≤ fourierConstant b * ‖x - y‖ₑ := by
  have hxy : character b x = character b (x - y) * character b y := by
    rw [← character_add, sub_add_cancel]
  rw [hxy, ← sub_one_mul, enorm_mul, ← ofReal_norm (character b y),
    norm_character, ENNReal.ofReal_one, mul_one]
  let z : ℂ := Complex.I * (b : ℂ) * ((x - y : ℝ) : ℂ)
  have hz : ‖z‖ = ‖(b : ℂ)‖ * ‖x - y‖ := by
    rw [show z = Complex.I * (b : ℂ) * ((x - y : ℝ) : ℂ) from rfl,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have he : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
    by_cases h : ‖z‖ ≤ 1
    · exact Complex.norm_exp_sub_one_le h
    · have ht := norm_sub_le (Complex.exp z) 1
      change ‖character b (x - y) - 1‖ ≤ ‖character b (x - y)‖ + ‖(1 : ℂ)‖ at ht
      rw [norm_character, norm_one] at ht
      change ‖Complex.exp z - 1‖ ≤ 1 + 1 at ht
      exact ht.trans (by linarith [lt_of_not_ge h])
  rw [fourierConstant, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← hz]
  exact ENNReal.ofReal_le_ofReal he

private theorem integralCharacter_error {A : Type*} [MeasurableSpace A]
    (m : Measure A) [IsProbabilityMeasure m] (b : ℤ) {x y : A → ℝ}
    (hx : AEStronglyMeasurable x m) (hy : AEStronglyMeasurable y m) :
    ‖(∫ a, character b (x a) ∂m) - ∫ a, character b (y a) ∂m‖ₑ ≤
      fourierConstant b * eLpNorm (x - y) 1 m := by
  have hI (f : A → ℝ) (hf : AEStronglyMeasurable f m) :
      Integrable (fun a => character b (f a)) m :=
    Integrable.of_bound ((continuous_character b).comp_aestronglyMeasurable hf) 1
      (Eventually.of_forall fun a => (norm_character b _).le)
  rw [← integral_sub (hI x hx) (hI y hy), eLpNorm_one_eq_lintegral_enorm (hx.sub hy),
    ← lintegral_const_mul'' _ (hx.sub hy).enorm]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun a => character_error b (x a) (y a))

private theorem integralCharacter_error₂ {A : Type*} [MeasurableSpace A]
    (m : Measure A) [IsProbabilityMeasure m] (b : ℤ) {x y : A → ℝ}
    (hx : AEStronglyMeasurable x m) (hy : AEStronglyMeasurable y m) :
    ‖(∫ a, character b (x a) ∂m) - ∫ a, character b (y a) ∂m‖ₑ ≤
      fourierConstant b * eLpNorm (x - y) 2 m :=
  (integralCharacter_error m b hx hy).trans
    (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le (f := x - y) (μ := m)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _)

private theorem eLpNorm_two_eq_squareIntegral {A : Type*} [MeasurableSpace A]
    {m : Measure A} {f : A → ℝ} (hf : Integrable (fun a => (f a) ^ 2) m)
    (hm : AEStronglyMeasurable f m) :
    eLpNorm f 2 m = ENNReal.ofReal (∫ a, (f a) ^ 2 ∂m) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm,
    ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun a => sq_nonneg (f a))]
  norm_num
  congr 2
  ext a
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]

private theorem tends_to_compensated {μ : Measure MarkedPart}
    {κ : Kernel PartSize Angle} [IsMarkovKernel κ] {Q : MarkedPartition → ℝ}
    (hQ : IsCompensatedPartitionSum μ 1 κ Q) (b : ℤ) :
    Tendsto (fun ε => ∫ a, character b (centredAngleSum μ 1 ε a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ a, character b (Q a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))) := by
  have hz := ENNReal.Tendsto.const_mul hQ.2
    (a := fourierConstant b) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hz
  apply EMetric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hz.eventually (gt_mem_nhds hη),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε hp
  rw [edist_eq_enorm_sub]
  exact (integralCharacter_error₂ _ b
    (memLp_centred (μ := μ) (κ := κ) (s := 1) (a := ε) zero_le_one hp).aestronglyMeasurable hQ.1.aestronglyMeasurable).trans_lt hε

/-- Remove an intermediate range using its second moment and a fixed-cutoff limit. -/
private theorem removeMiddle (b : ℤ) {μ : Measure MarkedPart} (hμ : IsNoiseIntensity μ)
    {F : ℕ → ℂ} {A : ℝ → ℕ → ℂ} {L : ℝ → ℂ} {z : ℂ} {V : ℕ → ℝ → ℝ}
    (hV : HasMiddleBound V μ)
    (hA : ∀ ε, 0 < ε → ε < 1 / 4 → Tendsto (A ε) atTop (𝓝 (L ε)))
    (hL : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 z))
    (hF : ∀ ε, 0 < ε → ε < 1 / 4 → ∀ᶠ j in atTop,
      edist (F j) (A ε j) ≤ fourierConstant b * ENNReal.ofReal (V j ε) ^ (1 / 2 : ℝ)) :
    Tendsto F atTop (𝓝 z) := by
  obtain ⟨C, hC⟩ := hV
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have ht : Tendsto (fun u : ℝ≥0∞ => fourierConstant b * u ^ (1 / 2 : ℝ))
      (𝓝 0) (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] at h
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h
      (Or.inr (by exact ENNReal.ofReal_ne_top) : (0 : ℝ≥0∞) ≠ 0 ∨ fourierConstant b ≠ ∞)
  obtain ⟨u, hu, hsmall⟩ :=
    (ENNReal.nhds_zero_basis.eventually_iff.mp
      (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < η / 3 by positivity)))))
  have htail : Tendsto (fun ε => (C : ℝ≥0∞) * angleEnergy (μ.restrict (markStrip ε)ᶜ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_tailEnergy hμ).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have heq (ε : ℝ) : (markStrip ε)ᶜ = {u : MarkedPart | (u.1 : ℝ) ≤ ε} := by
      ext u
      exact not_lt (α := ℝ)
    simp_rw [heq, ← show ∀ ε, tailEnergy μ ε = angleEnergy (μ.restrict {u | (u.1 : ℝ) ≤ ε})
      from fun _ => rfl]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h
        (Or.inr ENNReal.coe_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ (C : ℝ≥0∞) ≠ ∞)
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε < 1 / 4 ∧ dist (L ε) z < η / 3 ∧
        (C : ℝ≥0∞) * angleEnergy (μ.restrict (markStrip ε)ᶜ) < u := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      (Metric.tendsto_nhds.mp hL) (η / 3) (by positivity),
      htail.eventually (gt_mem_nhds hu)] with ε hp hq hr hs
    exact ⟨hp, hq, hr, hs⟩
  obtain ⟨ε, hp, hq, hLε, htailε⟩ := he.exists
  filter_upwards [(Metric.tendsto_nhds.mp (hA ε hp hq)) (η / 3) (by positivity),
    hF ε hp hq, eventually_lt_of_limsup_lt ((hC ε hp hq).trans_lt htailε)] with j hj hj' hj''
  have hm : dist (F j) (A ε j) < η / 3 := by
    have hb := hj'.trans_lt (hsmall hj'')
    rw [edist_dist] at hb
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hb
  linarith [dist_triangle (F j) (A ε j) z, dist_triangle (A ε j) (L ε) z]

private theorem rotated_moment (γ : Circle) (J : ProbabilityMeasure Circle)
    {κ : Kernel PartSize Angle} [IsMarkovKernel κ] {Q : MarkedPartition → ℝ}
    (hQ : AEStronglyMeasurable Q (markedPartitionLaw 1 κ : Measure MarkedPartition)) (b : ℤ) :
    NoiseSpec.fourierMoment (NoiseDataSpec.rotatedNoiseLaw γ J κ Q) b =
      (γ : ℂ) ^ b * (NoiseSpec.fourierMoment J b * ∫ a, character b (Q a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition)) := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let P := (J : Measure Circle).prod ν
  change (∫ z : Circle, (z : ℂ) ^ b ∂P.map (fun a => γ * a.1 * Circle.exp (Q a.2))) = _
  have hm : AEMeasurable (fun a : Circle × MarkedPartition => γ * a.1 * Circle.exp (Q a.2)) P :=
    (measurable_const.mul measurable_fst).aemeasurable.mul
      (Circle.exp.continuous.measurable.comp_aemeasurable
        (hQ.aemeasurable.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))
  rw [integral_map hm (continuousCircleCharacter b).aestronglyMeasurable]
  change _ = (γ : ℂ) ^ b * ((∫ j : Circle, (j : ℂ) ^ b ∂(J : Measure Circle)) *
    (∫ a, character b (Q a) ∂ν))
  rw [← integral_prod_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun a => by
    simp only [Circle.coe_mul, mul_zpow, character_exp, mul_assoc]


-- Read the small-jump energy from the squared-angle measures.
private theorem lowerAngle_formula (m : Measure MarkedPart) (d : ℝ) :
    lowerAngleMeasure (squaredAngleMeasure m) d =
      ((m.restrict {u | (u.1 : ℝ) ≤ d}).withDensity
        (fun u => ENNReal.ofReal ((u.2 : ℝ) ^ 2))).map Prod.snd := by
  ext S hS
  have h₁ : MeasurableSet (Prod.snd ⁻¹' S : Set Rectangle) := hS.preimage measurable_snd
  have h₂ : MeasurableSet {u : MarkedPart | (u.1 : ℝ) ≤ d} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  rw [lowerAngleMeasure, Measure.map_apply measurable_snd hS,
    Measure.restrict_apply h₁, squaredAngleMeasure]
  change (Measure.map includePositive _) (Prod.snd ⁻¹' S ∩ lowerSize d) = _
  rw [Measure.map_apply measurable_includePositive (h₁.inter (lowerSize_closed d).measurableSet),
    Measure.map_apply measurable_snd hS, withDensity_apply _ (hS.preimage measurable_snd),
    withDensity_apply _ (measurable_includePositive (h₁.inter (lowerSize_closed d).measurableSet)),
    Measure.restrict_restrict (hS.preimage measurable_snd)]
  rfl

private theorem lowerAngle_boundary (μ : Measure MarkedPart) (B : JumpMeasure) :
    lowerAngleMeasure (squaredAngleMeasure μ + (B : Measure Angle).map atZero) 0 =
      (B : Measure Angle) := by
  ext S hS
  have h := hS.preimage (measurable_snd : Measurable (Prod.snd : Rectangle → Angle))
  rw [lowerAngleMeasure, Measure.map_apply measurable_snd hS, Measure.restrict_apply h,
    Measure.add_apply, squaredAngleMeasure]
  change (Measure.map includePositive _) (Prod.snd ⁻¹' S ∩ lowerSize 0) +
    (Measure.map atZero (B : Measure Angle)) (Prod.snd ⁻¹' S ∩ lowerSize 0) = _
  rw [Measure.map_apply measurable_includePositive (h.inter (lowerSize_closed 0).measurableSet),
    Measure.map_apply atZero_measurable (h.inter (lowerSize_closed 0).measurableSet)]
  have hzero : includePositive ⁻¹' (Prod.snd ⁻¹' S ∩ lowerSize 0) = ∅ := by
    ext u
    exact ⟨fun hu => (u.1.property.1.not_ge hu.2).elim, False.elim⟩
  rw [hzero, measure_empty, zero_add]
  congr 1
  ext u
  simp [atZero, lowerSize]

-- The small cutoff is chosen after passing to a further subsequence.
private theorem selectCutoffs {m : ℕ → Measure MarkedPart} {μ : Measure MarkedPart}
    {B : JumpMeasure} {γ : Circle} (hf : ∀ j, angleEnergy (m j) < ∞)
    (h : PrescribedMarkLimits m μ B γ) :
    ∃ (φ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono φ ∧
      HasMarkLimits (fun j => m (φ j)) μ B γ d := by
  let (j : ℕ) : IsFiniteMeasure (squaredAngleMeasure (m j)) :=
    ⟨by rw [squaredAngleMeasure_univ]; exact hf j⟩
  let : IsFiniteMeasure (squaredAngleMeasure μ) :=
    ⟨by rw [squaredAngleMeasure_univ]; exact h.1.2⟩
  let νj (j : ℕ) : FiniteMeasure Rectangle := ⟨squaredAngleMeasure (m j), inferInstance⟩
  let ν : FiniteMeasure Rectangle :=
    ⟨squaredAngleMeasure μ + (B : Measure Angle).map atZero,
      @MeasureTheory.isFiniteMeasureAdd _ _ _ _ inferInstance
        ((B : Measure Angle).isFiniteMeasure_map atZero)⟩
  have ht : Tendsto νj atTop (𝓝 ν) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr h.2.2.1
  obtain ⟨φ, d, hφ, hp, ha, hd, hb⟩ :=
    lowerMarksSubsequence νj ν ht (fun a ha => markLimit_fiber μ B h.1 a ha)
  change WeakLimit _ (lowerAngleMeasure (squaredAngleMeasure μ + (B : Measure Angle).map atZero) 0) at hb
  rw [lowerAngle_boundary] at hb
  exact ⟨φ, d, hφ, h.1, fun ε hε f => (h.2.1 ε hε f).comp hφ.tendsto_atTop,
    fun f => (h.2.2.1 f).comp hφ.tendsto_atTop, h.2.2.2.comp hφ.tendsto_atTop, hp, ha, hd, hb⟩

private theorem presc_comp {m : ℕ → Measure MarkedPart} {μ : Measure MarkedPart}
    {B : JumpMeasure} {γ : Circle} (h : PrescribedMarkLimits m μ B γ)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    PrescribedMarkLimits (m ∘ s) μ B γ :=
  ⟨h.1, fun ε hε f => (h.2.1 ε hε f).comp hs, fun f => (h.2.2.1 f).comp hs,
    h.2.2.2.comp hs⟩

private theorem primeSmall_weight (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (d : ℝ) :
    (smallPrimeEnergy N g d : Measure Angle) =
      lowerAngleMeasure (squaredAngleMeasure (NoiseDataSpec.primeMarkMeasure N g)) d := by
  classical
  ext S hS
  have h₂ : MeasurableSet {u : MarkedPart | (u.1 : ℝ) ≤ d} :=
    measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const
  rw [lowerAngle_formula, Measure.map_apply measurable_snd hS,
    withDensity_apply _ (hS.preimage measurable_snd), Measure.restrict_restrict (hS.preimage measurable_snd),
    ← lintegral_indicator ((hS.preimage measurable_snd).inter h₂)]
  simp only [Set.indicator, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  rw [primeMarkMeasure_lintegral N g
      (fun x θ => if θ ∈ S ∧ x ≤ d then ENNReal.ofReal ((θ : ℝ) ^ 2) else 0)]
  simp only [smallPrimeEnergy, FiniteMeasure.toMeasure_sum, Measure.finsetSum_apply,
    FiniteMeasure.toMeasure_smul, JumpLawSpec.angleDirac, Measure.smul_apply, smallPrimes]
  change (∑ p ∈ (primesThrough N).filter _, _) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  by_cases hd : primePartSize N p ≤ d <;> by_cases hS' : principalAngle (g p) ∈ S
  all_goals simp [hd, hS', Set.indicator, primeAngle,
    div_eq_mul_inv, mul_comm]
  change ENNReal.ofReal _ = _
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hp0, ENNReal.ofReal_natCast]

private theorem stepSmall_weight {K : PartSize → Circle} (hK : IsIntervalStepMark K) (d : ℝ) :
    (smallEnergy K d : Measure Angle) =
      lowerAngleMeasure (squaredAngleMeasure (NoiseDataSpec.stepMarkMeasure K)) d := by
  rw [lowerAngle_formula, smallEnergyMarginal hK]
  rfl

private theorem primeMiddle_bound {N : ℕ → ShiftSpec.Positive} {g : ℕ → ShiftSpec.Phase}
    {μ : Measure MarkedPart} {B : JumpMeasure} {γ : Circle} {d : ℕ → ℝ}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (h : HasMarkLimits (fun j => NoiseDataSpec.primeMarkMeasure (N j) (g j)) μ B γ d) :
    HasMiddleBound (fun j ε => primeMiddleMoment (N j) (g j) (d j) ε) μ := by
  refine ⟨1, fun ε hε hε' => ?_⟩
  have hband := middleEnergy_tendsto (fun j => (primeAngleEnergy_le (N j) (g j)).trans_lt
    ENNReal.ofReal_lt_top) h ε hε
  simp_rw [primeBand_energy] at hband
  have hnr : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have herr : Tendsto (fun j => 12 * Real.pi ^ 2 / √(N j : ℕ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_const_nhds (x := 12 * Real.pi ^ 2)).mul
        ((Real.tendsto_sqrt_atTop.comp hnr).inv_tendsto_atTop)
  have he := ENNReal.tendsto_ofReal herr
  rw [ENNReal.ofReal_zero] at he
  have hb := hband.add he
  simp only [add_zero] at hb
  rw [ENNReal.coe_one, one_mul, ← hb.limsup_eq]
  apply limsup_le_limsup (Eventually.of_forall (fun j => ?_))
  rw [← ENNReal.ofReal_add
    (Finset.sum_nonneg (fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg p))) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (primeMiddleMoment_le _ _ _ _ hε'.le)

private theorem stepMiddle_bound {K : ℕ → PartSize → Circle}
    {μ : Measure MarkedPart} {B : JumpMeasure} {γ : Circle} {d : ℕ → ℝ}
    (hK : ∀ j, IsIntervalStepMark (K j)) (hf : ∀ j, stepEnergy (K j) < ∞)
    (h : HasMarkLimits (fun j => NoiseDataSpec.stepMarkMeasure (K j)) μ B γ d) :
    HasMiddleBound (fun j ε => stepMiddleMoment (K j) (d j) ε) μ := by
  refine ⟨2, fun ε hε hε' => ?_⟩
  have hband := middleEnergy_tendsto hf h ε hε
  have hpos := h.2.2.2.2.1
  have heq (j : ℕ) : squaredAngleMeasure (NoiseDataSpec.stepMarkMeasure (K j)) (lowerSize ε \ lowerSize (d j)) =
      angleEnergy (stepBandMeasure (K j) (d j) ε) := by
    have hs : includePositive ⁻¹' (lowerSize ε \ lowerSize (d j)) = markStrip (d j) \ markStrip ε := by
      ext z
      change ((z.1 : ℝ) ≤ ε ∧ ¬ (z.1 : ℝ) ≤ d j) ↔
        (d j < (z.1 : ℝ) ∧ ¬ ε < (z.1 : ℝ))
      simp [and_comm, not_le, not_lt]
    have hh := (lowerSize_closed ε).measurableSet.diff (lowerSize_closed (d j)).measurableSet
    rw [squaredAngleMeasure, Measure.map_apply measurable_includePositive hh,
      withDensity_apply _ (measurable_includePositive hh), hs]
    rfl
  simp_rw [heq] at hband
  have hb : Tendsto (fun j => (2 : ℝ≥0∞) * angleEnergy (stepBandMeasure (K j) (d j) ε))
      atTop (𝓝 (2 * angleEnergy (μ.restrict (markStrip ε)ᶜ))) :=
    ENNReal.Tendsto.const_mul hband (Or.inr (by norm_num))
  rw [ENNReal.coe_ofNat, ← hb.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    stepMiddleMoment_le _ (hK j) _ _ (hpos j) hε')


open NoiseSpec (poissonDirichletOne)
open ShiftLimits.ListsSpec (LengthSequence)
open private finite_sizeStrip from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkKernel
open private measurable_markStrip term_bound from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Compensation
open private stepGraph_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction
open private principalAngle_one_coe from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallPartMoments
open private centeredPartSum_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallFourier

local notation "PD" => (poissonDirichletOne : Measure LengthSequence)

-- The three step ranges have the same combined centering as the full sum.
private theorem centre_partition {m : Measure MarkedPart} (d ε : ℝ) (hdε : d ≤ ε)
    (hm : Integrable (fun z : MarkedPart => (z.2 : ℝ)) m) :
    NoiseDataSpec.angleCentre m = NoiseDataSpec.angleCentre (m.restrict (markStrip d)ᶜ) +
      NoiseDataSpec.angleCentre (m.restrict (markStrip d \ markStrip ε)) +
      NoiseDataSpec.angleCentre (m.restrict (markStrip ε)) := by
  have he : markStrip ε ⊆ markStrip d := fun z hz => hdε.trans_lt hz
  have h := integral_add_compl (measurable_markStrip d) hm
  have h' := integral_add_compl (measurable_markStrip ε)
    (hm.restrict (s := markStrip d))
  rw [Measure.restrict_restrict (measurable_markStrip ε), inter_eq_left.mpr he,
    Measure.restrict_restrict (measurable_markStrip ε).compl, inter_comm] at h'
  change NoiseDataSpec.angleCentre (m.restrict (markStrip d)) + NoiseDataSpec.angleCentre (m.restrict (markStrip d)ᶜ) =
    NoiseDataSpec.angleCentre m at h
  change NoiseDataSpec.angleCentre (m.restrict (markStrip ε)) + NoiseDataSpec.angleCentre (m.restrict (markStrip d \ markStrip ε)) =
    NoiseDataSpec.angleCentre (m.restrict (markStrip d)) at h'
  linarith

private theorem stepAngle_integrable {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Integrable (fun z : MarkedPart => (z.2 : ℝ)) (NoiseDataSpec.stepMarkMeasure K) := by
  have hm := stepGraph_measurable hK
  have hproj : Measurable (fun z : MarkedPart => (z.2 : ℝ)) := measurable_subtype_coe.comp measurable_snd
  change Integrable _ (sizeIntensity.map (fun x => (x, principalAngle (K x))))
  rw [integrable_map_measure hproj.aestronglyMeasurable hm.aemeasurable]
  obtain ⟨r, hr, hz⟩ := hK.2
  let := finite_sizeStrip hr
  have h : IntegrableOn (fun x : PartSize => (principalAngle (K x) : ℝ)) (sizeStrip r) sizeIntensity := by
    apply Integrable.of_bound
      ((measurable_subtype_coe.comp measurable_snd).comp hm).aestronglyMeasurable Real.pi
    exact Eventually.of_forall (fun x => abs_le.mpr (principalAngle (K x)).property)
  have hmeas : MeasurableSet (sizeStrip r) :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have hi := h.integrable_indicator hmeas
  refine hi.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ sizeStrip r
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, Function.comp_apply]
    rw [hz x (le_of_not_gt hx), principalAngle_one_coe]

private def stepMiddleSum (K : PartSize → Circle) (d ε : ℝ) (a : LengthSequence) : ℝ :=
  (∑ᶠ i : ℕ, if d < a i ∧ a i ≤ ε then (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)
    else 0) - NoiseDataSpec.angleCentre ((NoiseDataSpec.stepMarkMeasure K).restrict (markStrip d \ markStrip ε))

private theorem stepSum_split {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {d ε : ℝ} (hdε : d ≤ ε) (a : LengthSequence) :
    NoiseDataSpec.stepAngleSum K a - NoiseDataSpec.angleCentre (NoiseDataSpec.stepMarkMeasure K) =
      (smallSum K d 1 a - NoiseDataSpec.angleCentre (smallIntensity K d)) +
      (stepLargeAngleSum ε K a - NoiseDataSpec.angleCentre ((NoiseDataSpec.stepMarkMeasure K).restrict (markStrip ε))) +
      stepMiddleSum K d ε a := by
  let w (i : ℕ) := (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)
  let f (i : ℕ) := if a i ≤ d then w i else 0
  let m (i : ℕ) := if d < a i ∧ a i ≤ ε then w i else 0
  let l (i : ℕ) := if ε < a i then w i else 0
  have hs : (Function.support w).Finite := (finiteStepSupport hK a).subset (fun i hi => by
    by_contra hz
    exact hi (by simp [w, Function.notMem_mulSupport.mp hz, principalAngle_one_coe]))
  have hf : (Function.support f).Finite := hs.subset (fun i hi => by
    by_contra hz
    exact hi (by simp [f, Function.notMem_support.mp hz]))
  have hm : (Function.support m).Finite := hs.subset (fun i hi => by
    by_contra hz
    exact hi (by simp [m, Function.notMem_support.mp hz]))
  have hl : (Function.support l).Finite := hs.subset (fun i hi => by
    by_contra hz
    exact hi (by simp [l, Function.notMem_support.mp hz]))
  have hsum : w = f + l + m := by
    funext i
    by_cases h1 : a i ≤ d
    · simp [f, l, m, h1, not_lt_of_ge h1, not_lt_of_ge (h1.trans hdε)]
    · by_cases h2 : a i ≤ ε
      · simp [f, l, m, h1, h2, lt_of_not_ge h1, not_lt_of_ge h2]
      · simp [f, l, m, h1, h2, lt_of_not_ge h2]
  have hsmall : smallSum K d 1 a = ∑ᶠ i, f i := by
    unfold smallSum
    simp only [one_mul]
    congr 1
    funext i
    simp only [f, w, NoiseSpec.extendMark, smallMark]
    by_cases hi : a i ≤ d
    · split <;> simp_all
    · split <;> simp_all [principalAngle_one_coe]
  have hcentre := centre_partition d ε hdε (stepAngle_integrable hK)
  have hsmallIntensity : (markStrip d)ᶜ = {u : MarkedPart | (u.1 : ℝ) ≤ d} := by
    ext u
    exact not_lt (α := ℝ)
  rw [hsmallIntensity] at hcentre
  change NoiseDataSpec.angleCentre (NoiseDataSpec.stepMarkMeasure K) = NoiseDataSpec.angleCentre (smallIntensity K d) +
    NoiseDataSpec.angleCentre ((NoiseDataSpec.stepMarkMeasure K).restrict (markStrip d \ markStrip ε)) +
    NoiseDataSpec.angleCentre ((NoiseDataSpec.stepMarkMeasure K).restrict (markStrip ε)) at hcentre
  change (∑ᶠ i, w i) - _ = (smallSum K d 1 a - _) + ((∑ᶠ i, l i) - _) +
    ((∑ᶠ i, m i) - _)
  rw [hsmall, hsum, hcentre]
  simp only [Pi.add_apply]
  rw [show (∑ᶠ i, (f i + l i + m i)) = (∑ᶠ i, f i) + (∑ᶠ i, l i) + (∑ᶠ i, m i) from
    (finsum_add_distrib (Function.HasFiniteSupport.add hf hl) hm).trans
      (congrArg (fun x => x + ∑ᶠ i, m i) (finsum_add_distrib hf hl))]
  ring

private theorem stepMiddle_memLp {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {d ε : ℝ} (hd : 0 < d) :
    MemLp (stepMiddleSum K d ε) 2 PD := by
  let f (a : LengthSequence) (i : ℕ) :=
    if d < a i ∧ a i ≤ ε then (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ) else 0
  change MemLp (fun a => (∑ᶠ i, f a i) - _) 2 PD
  apply MemLp.sub _ (memLp_const _)
  have hf (a : LengthSequence) : (Function.support (f a)).Finite :=
    (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hd).subset (fun i hi => by
      by_contra nh
      exact hi (ite_eq_right (fun hh => nh hh.1)))
  have hf_meas (i : ℕ) : Measurable (fun a : LengthSequence => f a i) := by
    have hi : Measurable (fun a : LengthSequence => a i) :=
      (lp.lipschitzWith_one_eval 1 i).continuous.measurable
    exact Measurable.ite ((measurableSet_lt measurable_const hi).inter
      (measurableSet_le hi measurable_const))
      (Complex.measurable_arg.comp ((measurable_subtype_coe.comp (measurableExtendMark hK)).comp hi))
      measurable_const
  have hm : Measurable (fun a => ∑ᶠ i, f a i) := by
    have heq : (fun a => ∑ᶠ i, f a i) = fun a => ∑' i, f a i :=
      funext fun a => (tsum_eq_finsum (hf a)).symm
    rw [heq]
    exact Measurable.tsum hf_meas
  apply MemLp.of_bound hm.aestronglyMeasurable (Real.pi * 1 / d)
  filter_upwards [poissonDirichletOneParts] with a ha
  let p : MarkedPartition := (a, fun _ => principalAngle 1)
  have hb := term_bound (s := 1) (p := p) zero_le_one hd Real.pi_pos.le
    (fun i => (ha.1 i).1.le) (f := f a) (fun i => by
      by_cases hi : d < a i ∧ a i ≤ ε
      · exact Or.inr ⟨by simpa using hi.1, by simpa only [f, ite_eq_left hi] using abs_le.mpr (principalAngle (NoiseSpec.extendMark K (a i))).property⟩
      · exact Or.inl (ite_eq_right hi))
  simpa only [p, ha.2, mul_one, Real.norm_eq_abs] using hb

private theorem stepProduct_eq_exp {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    (a : LengthSequence) : NoiseSpec.stepProduct K a = Circle.exp (NoiseDataSpec.stepAngleSum K a) := by
  classical
  let S := (finiteStepSupport hK a).toFinset
  have hs : Function.mulSupport (fun i => NoiseSpec.extendMark K (a i)) ⊆ S := by simp [S]
  have hsa : Function.support (fun i => (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)) ⊆ S := by
    intro i hi
    apply hs
    by_contra hh
    apply hi
    change (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ) = 0
    rw [Function.notMem_mulSupport.mp hh, principalAngle_one_coe]
  change (∏ᶠ i, NoiseSpec.extendMark K (a i)) = Circle.exp (∑ᶠ i, (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ))
  rw [finprod_eq_prod_of_mulSupport_subset _ hs,
    finsum_eq_sum_of_support_subset _ hsa]
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Circle.exp_add, ← ih]; congr 1; exact (Circle.exp_arg _).symm

private theorem stepAngle_measurable {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Measurable (NoiseDataSpec.stepAngleSum K) := by
  obtain ⟨r, hr, h⟩ := hK.2
  have he : NoiseDataSpec.stepAngleSum K = stepLargeAngleSum r K := by
    funext a
    change (∑ᶠ i, (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)) =
      ∑ᶠ i, if r < a i then (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ) else 0
    congr 1
    funext i
    split
    · rfl
    · unfold NoiseSpec.extendMark
      split
      · rw [h _ (le_of_not_gt (by assumption)), principalAngle_one_coe]
      · exact principalAngle_one_coe
  rw [he]
  exact measurable_stepLarge hK hr

private theorem stepLimit_with_cutoffs {K : ℕ → PartSize → Circle}
    {μ : Measure MarkedPart} {B : JumpMeasure} {γ : Circle} {d : ℕ → ℝ}
    {κ : Kernel PartSize Angle} [IsMarkovKernel κ] {Q : MarkedPartition → ℝ}
    {J : ProbabilityMeasure Circle} (hK : ∀ j, IsIntervalStepMark (K j))
    (hf : ∀ j, stepEnergy (K j) < ∞)
    (h : HasMarkLimits (fun j => NoiseDataSpec.stepMarkMeasure (K j)) μ B γ d)
    (hκ : IsNoiseDisintegration μ κ) (hQ : IsCompensatedPartitionSum μ 1 κ Q)
    (hJ : IsJumpLaw B J) :
    Tendsto (fun j => NoiseSpec.stepNoiseLaw (K j)) atTop (𝓝 (NoiseDataSpec.rotatedNoiseLaw γ J κ Q)) := by
  have hmid := stepMiddle_bound hK hf h
  obtain ⟨hμ, hw, _, hγ, hpos, hanti, hd, hB⟩ := h
  have htB : Tendsto (fun j => smallEnergy (K j) (d j)) atTop (𝓝 B) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa only [stepSmall_weight (hK _)] using hB f
  apply tendsto_of_fourierMoments
  intro b
  let full (j : ℕ) (a : LengthSequence) :=
    NoiseDataSpec.stepAngleSum (K j) a - NoiseDataSpec.angleCentre (NoiseDataSpec.stepMarkMeasure (K j))
  let split (ε : ℝ) (j : ℕ) (a : LengthSequence) :=
    (smallSum (K j) (d j) 1 a - NoiseDataSpec.angleCentre (smallIntensity (K j) (d j))) +
    (stepLargeAngleSum ε (K j) a -
      NoiseDataSpec.angleCentre ((NoiseDataSpec.stepMarkMeasure (K j)).restrict (markStrip ε)))
  have hcent : Tendsto (fun j => ∫ a, character b (full j a) ∂PD) atTop
      (𝓝 (NoiseSpec.fourierMoment J b * ∫ a, character b (Q a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))) := by
    refine removeMiddle b hμ (A := fun ε j => ∫ a, character b (split ε j a) ∂PD)
      hmid ?_ ((tends_to_compensated hQ b).const_mul _) ?_
    · intro ε hp hq
      simpa only [split, character_add] using stepSeparation ε hp hq K d B J μ κ hK hanti hpos hd
        htB hJ hμ.1 (intensity_eq hμ hκ) (hw ε hp) b
    · intro ε hp hq
      filter_upwards [hd.eventually (gt_mem_nhds hp)] with j hj
      have hfull : AEStronglyMeasurable (full j) PD :=
        ((stepAngle_measurable (hK j)).sub measurable_const).aestronglyMeasurable
      have hsplit : AEStronglyMeasurable (split ε j) PD :=
        ((centeredPartSum_measurable (hK j) (d j) zero_lt_one).add
          ((measurable_stepLarge (hK j) hp).sub measurable_const)).aestronglyMeasurable
      have heq : full j - split ε j = stepMiddleSum (K j) (d j) ε := by
        funext a
        change full j a - split ε j a = _
        have he := stepSum_split (hK j) hj.le a
        change full j a = split ε j a + _ at he
        rw [he, add_sub_cancel_left]
      rw [edist_eq_enorm_sub]
      have he := integralCharacter_error₂ PD b hfull hsplit
      rwa [heq, eLpNorm_two_eq_squareIntegral (stepMiddle_memLp (hK j) (hpos j)).integrable_sq
        (stepMiddle_memLp (hK j) (hpos j)).aestronglyMeasurable] at he
  rw [rotated_moment γ J hQ.1.aestronglyMeasurable]
  have hγb := (continuousCircleCharacter b).continuousAt.tendsto.comp hγ
  apply (hγb.mul hcent).congr'
  exact Eventually.of_forall fun j => by
    change (NoiseDataSpec.noiseRotation (NoiseDataSpec.stepMarkMeasure (K j)) : ℂ) ^ b *
        (∫ a, character b (full j a) ∂PD) =
      NoiseSpec.fourierMoment (poissonDirichletOne.map (NoiseSpec.stepProduct (K j))) b
    rw [fourierMoment_map _ (measurableStepProduct (hK j)) b, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun a => by
      change (NoiseDataSpec.noiseRotation (NoiseDataSpec.stepMarkMeasure (K j)) : ℂ) ^ b *
          character b (full j a) = ((NoiseSpec.stepProduct (K j) a : Circle) : ℂ) ^ b
      rw [stepProduct_eq_exp (hK j), character_exp, NoiseDataSpec.noiseRotation, character_exp, ← character_add]
      congr 1
      simp [full]

open ShiftLimits.RotationTailData (divides)
open ShiftLimits.ValuationCostSpec (average primesUpTo)
open ShiftLimits.BinIntensitySpec (piece largePrimes)
open private phase_as_product from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost
open private primeSize from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData

private theorem prefix_ae (N : ShiftSpec.Positive) :
    ∀ᵐ n ∂(ShiftSpec.uniformPrefix N : Measure ℕ), n ∈ Set.Icc 1 (N : ℕ) :=
  ProbabilityTheory.ae_cond_mem (measurableSet_Icc : MeasurableSet (Set.Icc 1 (N : ℕ)))

private theorem prefix_integrable (N : ShiftSpec.Positive) (f : ℕ → ℝ) :
    Integrable f (ShiftSpec.uniformPrefix N : Measure ℕ) := by
  apply Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ n ∈ Finset.Icc 1 (N : ℕ), ‖f n‖)
  filter_upwards [prefix_ae N] with n hn
  exact Finset.single_le_sum (fun n _ => norm_nonneg (f n)) (Finset.mem_Icc.mpr hn)

private theorem primeMark_integral (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (f : MarkedPart → ℝ) (hf : StronglyMeasurable f) :
    (∫ z, f z ∂NoiseDataSpec.primeMarkMeasure N g) =
      ∑ p ∈ (primesThrough N).attach, ((p.val : ℝ)⁻¹) *
        f (primeSize (N : ℕ) p (Finset.mem_filter.mp p.property).2
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp p.property).1)),
          principalAngle (g p)) := by
  unfold NoiseDataSpec.primeMarkMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_smul_measure, integral_dirac' _ _ hf]
    simp
  · intro p _
    exact (integrable_dirac (by simp)).smul_measure (by
      have hp : p.val.Prime := (Finset.mem_filter.mp p.property).2
      simp [hp.ne_zero])

private theorem primeCentre (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    NoiseDataSpec.angleCentre (NoiseDataSpec.primeMarkMeasure N g) = ∑ p ∈ primesThrough N, primeAngle g p / p := by
  have hm : Measurable (fun u : MarkedPart => (u.2 : ℝ)) := measurable_subtype_coe.comp measurable_snd
  rw [NoiseDataSpec.angleCentre, primeMark_integral N g _ hm.stronglyMeasurable,
    ← Finset.sum_attach (primesThrough N) (fun p => primeAngle g p / p)]
  apply Finset.sum_congr rfl
  intro p _
  simp [primeAngle, div_eq_mul_inv, mul_comm]

private theorem primeLargeCentre (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (ε : ℝ) :
    NoiseDataSpec.angleCentre ((NoiseDataSpec.primeMarkMeasure N g).restrict (markStrip ε)) =
      ∑ p ∈ (primesThrough N).filter (fun p => ε < piece N p), primeAngle g p / p := by
  classical
  have hm : Measurable (fun u : MarkedPart => (u.2 : ℝ)) := measurable_subtype_coe.comp measurable_snd
  rw [NoiseDataSpec.angleCentre, ← integral_indicator (measurable_markStrip ε),
    primeMark_integral N g _ (hm.indicator (measurable_markStrip ε)).stronglyMeasurable,
    Finset.sum_filter, ← Finset.sum_attach (primesThrough N)]
  apply Finset.sum_congr rfl
  intro p _
  have hs : (primePartSize N p) = piece N p := rfl
  by_cases h : ε < piece N p <;>
    simp [Set.indicator, NoiseDataSpec.markStrip, NoiseDataSpec.sizeStrip, primeSize, hs, h, primeAngle, div_eq_mul_inv,
      mul_comm]

private theorem primeFactors_subset {N : ShiftSpec.Positive} {n : ℕ}
    (hn : n ∈ Set.Icc 1 (N : ℕ)) : n.primeFactors ⊆ primesThrough N := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_of_dvd (hn.1 : 0 < n) (Nat.dvd_of_mem_primeFactors hp)).trans hn.2)),
    Nat.prime_of_mem_primeFactors hp⟩

private theorem primeDistinct_eq (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) {n : ℕ}
    (hn : n ∈ Set.Icc 1 (N : ℕ)) :
    NoiseDataSpec.distinctPrimeAngleSum g n = ∑ p ∈ primesThrough N, primeAngle g p * divides p n := by
  unfold NoiseDataSpec.distinctPrimeAngleSum
  rw [← Finset.sum_subset (primeFactors_subset hn)
    (fun p hp hnp => ?_)]
  · apply Finset.sum_congr rfl
    exact fun p hp => by simp [divides, Nat.dvd_of_mem_primeFactors hp, primeAngle]
  · have hp' := (Finset.mem_filter.mp hp).2
    have hnd : ¬ p ∣ n := fun h => hnp (Nat.mem_primeFactors.mpr ⟨hp', h, Nat.ne_of_gt hn.1⟩)
    simp [divides, hnd]

private theorem primeLarge_eq (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (ε : ℝ) {n : ℕ}
    (hn : n ∈ Set.Icc 1 (N : ℕ)) :
    primeLargeAngleSum ε N g n =
      ∑ p ∈ (primesThrough N).filter (fun p => ε < piece N p), primeAngle g p * divides p n := by
  classical
  unfold primeLargeAngleSum
  rw [← Finset.sum_subset (Finset.filter_subset_filter _ (primeFactors_subset hn))
    (fun p hp hnp => ?_)]
  · apply Finset.sum_congr rfl
    intro p hp
    simp [primeAngle, divides, Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1]
  · have hpP := (Finset.mem_filter.mp hp).1
    have hp' := (Finset.mem_filter.mp hpP).2
    have hnd : ¬ p ∣ n := fun h =>
      hnp (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp', h, Nat.ne_of_gt hn.1⟩,
        (Finset.mem_filter.mp hp).2⟩)
    simp [divides, hnd]

private def primeMiddleSum (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (d ε : ℝ) (n : ℕ) :=
  ∑ p ∈ primeBand N d ε, primeAngle g p * (divides p n - 1 / (p : ℝ))

private theorem primeSum_split (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    {d ε : ℝ} (hdε : d ≤ ε) {n : ℕ} (hn : n ∈ Set.Icc 1 (N : ℕ)) :
    NoiseDataSpec.distinctPrimeAngleSum g n - NoiseDataSpec.angleCentre (NoiseDataSpec.primeMarkMeasure N g) =
      primeSmallAngleSum N g d n +
      (primeLargeAngleSum ε N g n - NoiseDataSpec.angleCentre ((NoiseDataSpec.primeMarkMeasure N g).restrict (markStrip ε))) +
      primeMiddleSum N g d ε n := by
  classical
  rw [primeDistinct_eq N g hn, primeCentre, primeLarge_eq N g ε hn, primeLargeCentre,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, ← mul_sub]
  have hband : primeBand N d ε = (primesThrough N).filter (fun p => d < piece N p ∧ piece N p ≤ ε) := by
    ext p
    simp only [primeBand, largePrimes, primesThrough, Finset.mem_filter]
    tauto
  unfold primeMiddleSum primeSmallAngleSum smallPrimes
  change _ = (∑ p ∈ (primesThrough N).filter (fun p => piece N p ≤ d),
    primeAngle g p * (divides p n - (p : ℝ)⁻¹)) + _ + _
  rw [hband]
  simp only [one_div, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h₁ : piece N p ≤ d
  · simp [h₁, not_lt_of_ge h₁, not_lt_of_ge (h₁.trans hdε)]
  · by_cases h₂ : piece N p ≤ ε
    · simp [h₁, h₂, lt_of_not_ge h₁, not_lt_of_ge h₂]
    · simp [h₁, h₂, lt_of_not_ge h₂]

private def primeAllAngles (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) (n : ℕ) :=
  ∑ p ∈ primesThrough N, primeAngle g p * (n.factorization p : ℝ)

private theorem prime_value_eq_angle (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) {n : ℕ}
    (hn : n ∈ Set.Icc 1 (N : ℕ)) :
    g n = Circle.exp (primeAllAngles N g n) := by
  have hP : primesThrough N = primesUpTo N := by
    ext p
    simp only [primesThrough, primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨hpN, hp⟩ => ⟨⟨hp.one_lt.le, by omega⟩, hp⟩,
      fun ⟨⟨_, hpN⟩, hp⟩ => ⟨by omega, hp⟩⟩
  have h := phase_as_product g N n (Finset.mem_Icc.mpr hn)
  rw [← hP] at h
  unfold primeAllAngles
  have hp : Circle.exp (∑ p ∈ primesThrough N, primeAngle g p * (n.factorization p : ℝ)) =
      ∏ p ∈ primesThrough N, g p ^ n.factorization p := by
    generalize primesThrough N = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      rw [Finset.sum_insert hps, Finset.prod_insert hps, Circle.exp_add, ih,
        mul_comm (primeAngle g p), Circle.exp_natCast_mul]
      change Circle.exp (Complex.arg (g p : ℂ)) ^ _ * _ = _
      rw [Circle.exp_arg (g p)]
  apply Subtype.ext
  rw [hp]
  change (g n : ℂ) = Circle.coeHom (∏ p ∈ primesThrough N, g p ^ n.factorization p)
  simpa only [map_prod, Circle.coeHom_apply, Circle.coe_pow] using h

private theorem primeLimit_with_cutoffs {N : ℕ → ShiftSpec.Positive} {g : ℕ → ShiftSpec.Phase}
    {μ : Measure MarkedPart} {B : JumpMeasure} {γ : Circle} {d : ℕ → ℝ}
    {κ : Kernel PartSize Angle} [IsMarkovKernel κ] {Q : MarkedPartition → ℝ}
    {J : ProbabilityMeasure Circle}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hp : ∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1))
    (hE : ∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C)
    (h : HasMarkLimits (fun j => NoiseDataSpec.primeMarkMeasure (N j) (g j)) μ B γ d)
    (hκ : IsNoiseDisintegration μ κ) (hQ : IsCompensatedPartitionSum μ 1 κ Q)
    (hJ : IsJumpLaw B J) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (fun n => g j n))
      atTop (𝓝 (NoiseDataSpec.rotatedNoiseLaw γ J κ Q)) := by
  have hmid := primeMiddle_bound hN h
  obtain ⟨hμ, hw, _, hγ, hpos, hanti, hd, hB⟩ := h
  have htB : Tendsto (fun j => smallPrimeEnergy (N j) (g j) (d j)) atTop (𝓝 B) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simpa only [primeSmall_weight] using hB f
  have hPN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    exact (tendsto_atTop.mp hN (t : ℕ)).mono fun j hj => hj
  apply tendsto_of_fourierMoments
  intro b
  let ν (j : ℕ) := (ShiftSpec.uniformPrefix (N j) : Measure ℕ)
  let full (j : ℕ) (n : ℕ) :=
    NoiseDataSpec.distinctPrimeAngleSum (g j) n - NoiseDataSpec.angleCentre (NoiseDataSpec.primeMarkMeasure (N j) (g j))
  let split (ε : ℝ) (j n : ℕ) :=
    primeSmallAngleSum (N j) (g j) (d j) n +
      (primeLargeAngleSum ε (N j) (g j) n -
        NoiseDataSpec.angleCentre ((NoiseDataSpec.primeMarkMeasure (N j) (g j)).restrict (markStrip ε)))
  have hcent : Tendsto (fun j => ∫ a, character b (full j a) ∂ν j) atTop
      (𝓝 (NoiseSpec.fourierMoment J b * ∫ a, character b (Q a)
        ∂(markedPartitionLaw 1 κ : Measure MarkedPartition))) := by
    refine removeMiddle b hμ (A := fun ε j => ∫ a, character b (split ε j a) ∂ν j)
      hmid ?_ ((tends_to_compensated hQ b).const_mul _) ?_
    · intro ε hε hε'
      have hw' := hw ε hε
      change WeakLimit (fun j => MarkedLargeSpec.ambientStrip ε (NoiseDataSpec.primeMarkMeasure (N j) (g j)))
        (MarkedLargeSpec.ambientStrip ε μ) at hw'
      simp only [primeAmbientStrip] at hw'
      simpa only [split, character_add] using primeSeparation ε hε hε' N g d B J μ κ hPN hp hE
        hanti hpos hd htB hJ hμ.1 (intensity_eq hμ hκ) hw' b
    · intro ε hε _
      filter_upwards [hd.eventually (gt_mem_nhds hε)] with j hj
      have heq : full j - split ε j =ᵐ[ν j] primeMiddleSum (N j) (g j) (d j) ε := by
        filter_upwards [prefix_ae (N j)] with n hn
        change full j n - split ε j n = _
        have he := primeSum_split (N j) (g j) hj.le hn
        change full j n = split ε j n + _ at he
        rw [he, add_sub_cancel_left]
      have he := integralCharacter_error₂ (ν j) b
        (measurable_of_countable (full j)).aestronglyMeasurable
        (measurable_of_countable (split ε j)).aestronglyMeasurable
      have hv : (∫ n, (primeMiddleSum (N j) (g j) (d j) ε n) ^ 2 ∂ν j) =
          primeMiddleMoment (N j) (g j) (d j) ε := (DivisorVariance.average_eq_integral (N j) _).symm
      rw [eLpNorm_congr_ae heq, eLpNorm_two_eq_squareIntegral (prefix_integrable _ _)
        (measurable_of_countable _).aestronglyMeasurable, hv,
        ← edist_eq_enorm_sub] at he
      exact he
  -- Restore all prime-factor multiplicities before identifying the empirical law.
  let raw (j : ℕ) (n : ℕ) :=
    primeAllAngles (N j) (g j) n - NoiseDataSpec.angleCentre (NoiseDataSpec.primeMarkMeasure (N j) (g j))
  have herr (j : ℕ) : edist (∫ n, character b (raw j n) ∂ν j)
      (∫ n, character b (full j n) ∂ν j) ≤
      fourierConstant b * ENNReal.ofReal (repeatedAngleCost (N j) (g j)) := by
    have he := integralCharacter_error (ν j) b
      (measurable_of_countable (raw j)).aestronglyMeasurable
      (measurable_of_countable (full j)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm (by exact (measurable_of_countable _).aestronglyMeasurable)] at he
    have hEq : (fun n => ‖(raw j - full j) n‖ₑ) =ᵐ[ν j]
        fun n => ENNReal.ofReal |∑ p ∈ primesThrough (N j),
          primeAngle (g j) p * ((n.factorization p : ℝ) - divides p n)| := by
      filter_upwards [prefix_ae (N j)] with n hn
      change ‖raw j n - full j n‖ₑ = _
      rw [Real.enorm_eq_ofReal_abs]
      congr 2
      dsimp [raw, full]
      rw [primeDistinct_eq _ _ hn]
      simp only [sub_sub_sub_cancel_right, primeAllAngles, ← Finset.sum_sub_distrib, mul_sub]
    have hv : (∫ n, |∑ p ∈ primesThrough (N j),
        primeAngle (g j) p * ((n.factorization p : ℝ) - divides p n)| ∂ν j) =
        repeatedAngleCost (N j) (g j) := (DivisorVariance.average_eq_integral (N j) _).symm
    rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal (prefix_integrable _ _)
      (Eventually.of_forall fun _ => abs_nonneg _), hv, ← edist_eq_enorm_sub] at he
    exact he
  have hzero := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (repeatedAngleCostLimit N g hp))
    (a := fourierConstant b) (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_zero, mul_zero] at hzero
  have hedist : Tendsto (fun j => edist (∫ n, character b (full j n) ∂ν j)
      (∫ n, character b (raw j n) ∂ν j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ => zero_le)
      (Eventually.of_forall fun j => by rw [edist_comm]; exact herr j)
  have hraw := hcent.congr_dist (by
    simpa only [Function.comp_def, dist_edist, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hedist)
  rw [rotated_moment γ J hQ.1.aestronglyMeasurable]
  have hγb := (continuousCircleCharacter b).continuousAt.tendsto.comp hγ
  apply (hγb.mul hraw).congr'
  exact Eventually.of_forall fun j => by
    change (NoiseDataSpec.noiseRotation (NoiseDataSpec.primeMarkMeasure (N j) (g j)) : ℂ) ^ b *
        (∫ a, character b (raw j a) ∂ν j) =
      NoiseSpec.fourierMoment ((ShiftSpec.uniformPrefix (N j)).map (fun n => g j n)) b
    rw [fourierMoment_map _ (measurable_of_countable (fun n => g j n)) b, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [prefix_ae (N j)] with n hn
    rw [prime_value_eq_angle (N j) (g j) hn, character_exp, NoiseDataSpec.noiseRotation, character_exp,
      ← character_add]
    congr 1
    simp [raw]


end

end MarkedLimit

open MarkedLimitSpec MarkedLimit
open NoiseDataSpec

theorem stepMarkedLimit : stepMarkedLimitStatement := by
  intro K hK hD μ B γ h κ _ Q J hκ hQ hJ
  obtain ⟨D, hD⟩ := hD
  apply tendsto_of_subseq_tendsto
  intro s hs
  have hf j : stepEnergy (K j) < ∞ := (hD j).trans_lt ENNReal.coe_lt_top
  obtain ⟨φ, d, _, hφ⟩ := selectCutoffs (fun j => hf (s j)) (presc_comp h hs)
  exact ⟨φ, stepLimit_with_cutoffs (fun j => hK (s (φ j))) (fun j => hf (s (φ j))) hφ hκ hQ hJ⟩

open private primeAngleEnergy_le from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction in
theorem primeMarkedLimit : primeMarkedLimitStatement := by
  intro N g hN hp hE μ B γ h κ _ Q J hκ hQ hJ
  apply tendsto_of_subseq_tendsto
  intro s hs
  have hf j : angleEnergy (NoiseDataSpec.primeMarkMeasure (N j) (g j)) < ∞ :=
    (primeAngleEnergy_le (N j) (g j)).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨φ, d, hφ, hmarks⟩ := selectCutoffs (fun j => hf (s j)) (presc_comp h hs)
  have hsub := hs.comp hφ.tendsto_atTop
  obtain ⟨C, hC⟩ := hE
  exact ⟨φ, primeLimit_with_cutoffs (hN.comp hsub) (fun p hprime => (hp p hprime).comp hsub)
    ⟨C, fun j => hC (s (φ j))⟩ hmarks hκ hQ hJ⟩

end ComplexShiftLimits
