import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RemoveLinear
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MeanInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BoundedSeparation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LargeFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction

namespace ComplexShiftLimits

noncomputable section

set_option maxHeartbeats 500000

open RemoveLinearSpec LargeFactors NoiseSymmetry
open ShiftLimits.BinIntensitySpec (piece largePrimes)

private theorem circleDist_le_two (z w : Circle) : dist z w ≤ 2 := by
  change dist (z : ℂ) (w : ℂ) ≤ _
  rw [dist_eq_norm]
  simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (z : ℂ) (w : ℂ)

private theorem circle_dist_mul_left (z v w : Circle) :
    dist (z * v) (z * w) = dist v w := by
  change dist ((z : ℂ) * (v : ℂ)) ((z : ℂ) * (w : ℂ)) = dist (v : ℂ) (w : ℂ)
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private theorem circle_dist_mul_right (v w z : Circle) :
    dist (v * z) (w * z) = dist v w := by
  simpa only [mul_comm _ z] using circle_dist_mul_left z v w

private theorem circle_dist_mul_mul_le (v w u q : Circle) :
    dist (v * w) (u * q) ≤ dist v u + dist w q := by
  simpa only [circle_dist_mul_right, circle_dist_mul_left] using
    dist_triangle (v * w) (u * w) (u * q)

private theorem circle_dist_inv_inv (v w : Circle) : dist v⁻¹ w⁻¹ = dist v w := by
  rw [← circle_dist_mul_left (v * w)]
  simp [mul_assoc, dist_comm]

private theorem phaseDelta_nonneg (N : ℕ) (v w : ShiftSpec.Phase) :
    0 ≤ ShiftSpec.delta N v w :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private theorem phaseDelta_mul (N : ℕ) (v w u q : ShiftSpec.Phase) :
    ShiftSpec.delta N (v * w) (u * q) ≤
      2 * (ShiftSpec.delta N v u + ShiftSpec.delta N w q) := by
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  simp only [← dist_eq_norm]
  change dist (v p * w p) (u p * q p) ^ 2 / (p : ℝ) ≤
    2 * (dist (v p) (u p) ^ 2 / (p : ℝ) + dist (w p) (q p) ^ 2 / (p : ℝ))
  have h := circle_dist_mul_mul_le (v p) (w p) (u p) (q p)
  have hsq := pow_le_pow_left₀ dist_nonneg h 2
  calc
    _ ≤ (dist (v p) (u p) + dist (w p) (q p)) ^ 2 / (p : ℝ) :=
      div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
    _ ≤ 2 * (dist (v p) (u p) ^ 2 + dist (w p) (q p) ^ 2) / (p : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      nlinarith [sq_nonneg (dist (v p) (u p) - dist (w p) (q p))]
    _ = _ := by ring

private theorem phaseDelta_inv (N : ℕ) (v w : ShiftSpec.Phase) :
    ShiftSpec.delta N v⁻¹ w⁻¹ = ShiftSpec.delta N v w := by
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  apply Finset.sum_congr rfl
  intro p hp
  simp only [← dist_eq_norm]
  change dist (v p)⁻¹ (w p)⁻¹ ^ 2 / (p : ℝ) = dist (v p) (w p) ^ 2 / (p : ℝ)
  rw [circle_dist_inv_inv]

private theorem twist_add (t u : ℝ) : ShiftSpec.twist (t + u) =
    ShiftSpec.twist t * ShiftSpec.twist u := by
  apply Subtype.ext
  funext n
  change Circle.exp ((t + u) * Real.log (n : ℝ)) = _
  rw [add_mul, Circle.exp_add]
  rfl

private theorem twist_zero : ShiftSpec.twist 0 = 1 := by
  apply Subtype.ext
  funext n
  change Circle.exp (0 * Real.log (n : ℝ)) = 1
  simp

private theorem twist_neg (t : ℝ) : ShiftSpec.twist (-t) = (ShiftSpec.twist t)⁻¹ := by
  apply Subtype.ext
  funext n
  change Circle.exp (-t * Real.log (n : ℝ)) = (Circle.exp (t * Real.log (n : ℝ)))⁻¹
  rw [neg_mul, Circle.exp_neg]

open private continuous_character from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
private theorem fourierMoment_tendsto {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure Circle} {ρ : ProbabilityMeasure Circle}
    (h : Tendsto μ l (𝓝 ρ)) (b : ℤ) :
    Tendsto (fun j => NoiseSpec.fourierMoment (μ j) b) l
      (𝓝 (NoiseSpec.fourierMoment ρ b)) := by
  let f : Circle →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z : Circle => (z : ℂ) ^ b)
      (continuous_character b) 1 (fun z => by rw [← Circle.coe_zpow, Circle.norm_coe])
  change Tendsto (fun j => ∫ z, f z ∂(μ j : Measure Circle)) l
    (𝓝 (∫ z, f z ∂(ρ : Measure Circle)))
  exact ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h) f

open private integral_uniformPrefix
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private theorem stepPhase_mean (K : PartSize → Circle) (N : ℕ+) (b : ℤ) :
    NoiseSpec.fourierMoment
      (siteLaw (fun M m => (stepPhase K M).circleExtend m) N 0) b =
    ((N : ℕ) : ℝ)⁻¹ • ∑ n ∈ Finset.Icc 1 (N : ℕ), (((stepPhase K N) ^ b) n : ℂ) := by
  change (∫ z : Circle, (z : ℂ) ^ b ∂((uniformPrefix N : Measure ℕ).map
    (fun n : ℕ => (stepPhase K N).circleExtend ((n : ℤ) + 0)))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable
    ((continuous_character b).aestronglyMeasurable),
    integral_uniformPrefix]
  congr 1

private def BoundedPower (K : ℕ → PartSize → Circle) (b : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ+ in atTop, ∃ t : ℝ,
    |t| ≤ C ∧ ShiftSpec.delta N ((stepPhase (K j) N) ^ b) (ShiftSpec.twist t) ≤ C

private theorem boundedPower_mem (K : ℕ → PartSize → Circle)
    (hK : ∀ j, IsIntervalStepMark (K j)) {ρ : ProbabilityMeasure Circle}
    (hlim : Tendsto (fun j => stepNoiseLaw (K j)) atTop (𝓝 ρ)) {b : ℤ}
    (hb : fourierMoment ρ b ≠ 0) : BoundedPower K b := by
  let δ := ‖fourierMoment ρ b‖ / 3
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr hb) (by norm_num)
  obtain ⟨C, hC⟩ := meanInverse δ hδ
  refine ⟨C, ?_⟩
  have hlim' := (fourierMoment_tendsto hlim b).norm
  have hbig : ∀ᶠ j in atTop, 2 * δ < ‖fourierMoment (stepNoiseLaw (K j)) b‖ :=
    hlim'.eventually_const_lt (by dsimp [δ]; linarith [norm_pos_iff.mpr hb])
  filter_upwards [hbig] with j hj
  have hlimN := (fourierMoment_tendsto (stepPhaseLimit (K j) (hK j) 0) b).norm
  filter_upwards [hlimN.eventually_const_lt (show δ < ‖fourierMoment (stepNoiseLaw (K j)) b‖ by
    linarith)] with N hN
  rw [stepPhase_mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hN
  exact hC N N.pos _ ((lt_div_iff₀ (by exact_mod_cast N.pos : (0 : ℝ) < (N : ℕ))).mp
    (by simpa [div_eq_inv_mul] using hN)).le

/-- Closure induction combines the surviving exponents using addition and negation. -/
private theorem boundedPower_one (K : ℕ → PartSize → Circle)
    (hK : ∀ j, IsIntervalStepMark (K j)) {ρ : ProbabilityMeasure Circle}
    (hlim : Tendsto (fun j => stepNoiseLaw (K j)) atTop (𝓝 ρ))
    (hρ : stabilizer ρ = {1}) : BoundedPower K 1 := by
  have htop := (stabilizer_trivial_iff ρ).mp hρ
  suffices h : ∀ b ∈ NoiseSymmetrySpec.fourierSupportGroup ρ, BoundedPower K b from
    h 1 (by rw [htop]; trivial)
  intro b hb
  induction hb using AddSubgroup.closure_induction with
  | mem b hb => exact boundedPower_mem K hK hlim hb
  | zero =>
    refine ⟨0, Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨0, by simp, ?_⟩⟩
    simp [twist_zero, ShiftSpec.delta, ShiftLimits.Phase.delta]
  | add b c hb hc ihb ihc =>
    obtain ⟨B, hB⟩ := ihb
    obtain ⟨C, hC⟩ := ihc
    refine ⟨2 * (|B| + |C|), ?_⟩
    filter_upwards [hB, hC] with j hj hj'
    filter_upwards [hj, hj'] with N hN hN'
    obtain ⟨t, ht, ht'⟩ := hN
    obtain ⟨u, hu, hu'⟩ := hN'
    refine ⟨t + u, (abs_add_le t u).trans ?_, ?_⟩
    · linarith [le_abs_self B, le_abs_self C, abs_nonneg B, abs_nonneg C]
    rw [zpow_add, twist_add]
    exact (phaseDelta_mul _ _ _ _ _).trans (by linarith [le_abs_self B, le_abs_self C])
  | neg b hb ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, ?_⟩
    filter_upwards [hC] with j hj
    filter_upwards [hj] with N hN
    obtain ⟨t, ht, ht'⟩ := hN
    exact ⟨-t, by simpa using ht, by simpa only [zpow_neg, twist_neg, phaseDelta_inv] using ht'⟩

open private gridMass gridMass_nonneg gridMass_le tendsto_gridMass gridMark gridMark_isStep
  stepProduct_gridMark from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionLaw

private theorem exp_distance_le (x y : ℝ) : dist (Circle.exp x) (Circle.exp y) ≤ |x - y| := by
  rw [← circle_dist_mul_left (Circle.exp (-y)), ← Circle.exp_add, ← Circle.exp_add,
    neg_add_cancel, Circle.exp_zero, show -y + x = x - y by ring]
  change dist ((Circle.exp (x - y) : Circle) : ℂ) (1 : ℂ) ≤ _
  rw [dist_eq_norm, Circle.coe_exp]
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem ae_partIntensity :
    ∀ᵐ x ∂partIntensity, x ∈ Ioc (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem lintegral_partIntensity_linear {c : ℝ} :
    (∫⁻ x, ENNReal.ofReal (c * x) ∂partIntensity) = ENNReal.ofReal c := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (c * x)) :=
    (measurable_const.mul measurable_id ).ennreal_ofReal
  rw [partIntensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  calc
    _ = ∫⁻ _x in Ioc (0 : ℝ) 1, ENNReal.ofReal c := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      change ENNReal.ofReal x⁻¹ * ENNReal.ofReal (c * x) = _
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le)]
      congr 1
      field_simp [hx.1.ne']
    _ = _ := by simp [Real.volume_Ioc]

/-- Round the part sizes down on a common grid before evaluating the linear phase. -/
private theorem approximateResidual (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    (a : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ L : PartSize → Circle, IsIntervalStepMark L ∧
      (∫⁻ x, ENNReal.ofReal
        (dist (extendMark L x) (extendMark K x * Circle.exp (-(a * x))))
        ∂partIntensity) ≤ ε ∧
      (∫⁻ t, ENNReal.ofReal (dist (stepProduct L t)
        (stepProduct K t * Circle.exp (-a)))
        ∂(poissonDirichletOne : Measure ShiftLimits.ListsSpec.LengthSequence)) ≤ ε := by
  let χ : ℝ → Circle := fun x => Circle.exp (-a * x)
  have hz : χ 0 = 1 := by simp [χ]
  have hadd (s t : ℝ) : χ (s + t) = χ s * χ t := by simp only [χ, mul_add, Circle.exp_add]
  have hc : Continuous χ := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  let L := gridMark χ K
  have hL (n : ℕ) : IsIntervalStepMark (L n) := gridMark_isStep hK hz n
  have hline : Tendsto (fun n =>
      ∫⁻ x, ENNReal.ofReal (dist (extendMark (L n) x) (extendMark K x * Circle.exp (-(a * x))))
      ∂partIntensity) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := partIntensity)]
    apply tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal (|a| * x))
    · intro n
      exact ((measurableExtendMark (hL n)).dist
        ((measurableExtendMark hK).mul (by fun_prop))).ennreal_ofReal
    · intro n
      filter_upwards [ae_partIntensity] with x hx
      apply ENNReal.ofReal_le_ofReal
      simp only [extendMark, NoiseSpec.extendMark, dite_eq_left hx, L, gridMark]
      rw [mul_comm (χ (gridMass n x)), circle_dist_mul_left]
      change dist (Circle.exp (-a * gridMass n x)) (Circle.exp (-(a * x))) ≤ _
      apply (exp_distance_le _ _).trans
      rw [← neg_mul]
      rw [← mul_sub, abs_mul, abs_neg, abs_of_nonpos (sub_nonpos.mpr (gridMass_le n hx.1.le))]
      exact mul_le_mul_of_nonneg_left (by linarith [gridMass_nonneg n x]) (abs_nonneg a)
    · rw [lintegral_partIntensity_linear]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [ae_partIntensity] with x hx
      have ht := ((hc.tendsto x).comp (tendsto_gridMass hx.1.le)).dist
        (tendsto_const_nhds (x := χ x))
      have ht' : Tendsto (fun n => ENNReal.ofReal (dist (χ (gridMass n x)) (χ x)))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ht
      convert ht' using 1
      ext n
      simp only [extendMark, NoiseSpec.extendMark, dite_eq_left hx, L, gridMark]
      rw [mul_comm (χ (gridMass n x)), circle_dist_mul_left]
      simp only [χ, neg_mul]
  have hproduct : Tendsto (fun n =>
      ∫⁻ t, ENNReal.ofReal (dist (stepProduct (L n) t) (stepProduct K t * Circle.exp (-a)))
        ∂(poissonDirichletOne : Measure ShiftLimits.ListsSpec.LengthSequence)) atTop (𝓝 0) := by
    rw [← lintegral_zero]
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 2)
    · intro n
      exact ((measurableStepProduct (hL n)).dist
        ((measurableStepProduct hK).mul measurable_const)).ennreal_ofReal
    · intro n
      exact Eventually.of_forall fun t => by
        simpa using ENNReal.ofReal_le_ofReal (circleDist_le_two (stepProduct (L n) t) _)
    · simp
    · filter_upwards [poissonDirichletOneParts] with t ht
      have hsum := tendsto_tsum_of_dominated_convergence
        (f := fun n i => gridMass n (t i)) (Memℓp.summable_of_one t.property)
        (fun i => tendsto_gridMass (ht.1 i).1.le) (.of_forall fun n i => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gridMass_nonneg n (t i))]
          exact gridMass_le n (ht.1 i).1.le)
      rw [ht.2] at hsum
      have hrot := (hc.tendsto 1).comp hsum
      have hd := hrot.dist (tendsto_const_nhds (x := χ 1))
      have hn : Tendsto (fun n => ENNReal.ofReal (dist (χ (∑' i, gridMass n (t i))) (χ 1)))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hd
      convert hn using 1
      ext n
      rw [show stepProduct (L n) t = χ (∑' i, gridMass n (t i)) * stepProduct K t from
        stepProduct_gridMark hK hz hadd t ht.1 n]
      rw [mul_comm (stepProduct K t), circle_dist_mul_right]
      simp [χ]
  obtain ⟨n, hn, hn'⟩ := ((hline.eventually_lt_const hε).and
    (hproduct.eventually_lt_const hε)).exists
  exact ⟨L n, hL n, hn.le, hn'.le⟩
open private piece_le_of_le primeFinite densityFinite primeFinite_limit
  finiteMeasure_open_lower from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

private theorem stepPhase_at_prime (K : PartSize → Circle) (N : ℕ+) {p : ℕ}
    (hp : p.Prime) (hpN : p ≤ (N : ℕ)) :
    stepPhase K N p = extendMark K (piece N p) := by
  change ShiftLimits.Phase.ofPrimeValues _ p = _
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp, ite_eq_left hpN]

private theorem piece_pos {N p : ℕ} (hN : 1 < N) (hp : p.Prime) :
    0 < piece N p := by
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
    (Real.log_pos (by exact_mod_cast hN))

/-- The identity interval bounds the scaled frequency for this fixed mark. -/
private theorem initialSegment (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ+ in atTop, ∀ t : ℝ,
      |t| ≤ C → ShiftSpec.delta N (stepPhase K N) (ShiftSpec.twist t) ≤ C →
      |t * Real.log (N : ℝ)| ≤ B := by
  obtain ⟨δ₀, hδ₀, hsmall⟩ := hK.2
  let δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨D, hD, hsep⟩ := boundedFrequencySeparation C hC
  have hpow : Tendsto (fun N : ℕ+ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  refine ⟨D / δ, div_nonneg hD hδ.le, ?_⟩
  filter_upwards [(tendsto_atTop.1 hpow) 3, (tendsto_atTop.1 tendsto_PNat_val_atTop_atTop) 2]
    with N hN hN₂
  intro t ht hdist
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < (N : ℕ) by omega)
  have hlog := Real.log_pos hN₁
  have hcut : ⌊(N : ℝ) ^ δ⌋₊ ≤ (N : ℕ) := by
    apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le hN₁.le hδ₁
  have hd : ShiftSpec.delta ⌊(N : ℝ) ^ δ⌋₊ (ShiftSpec.twist t) 1 ≤ C := by
    refine le_trans ?_ hdist
    unfold ShiftSpec.delta ShiftLimits.Phase.delta
    trans (∑ p ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ δ⌋₊).filter Nat.Prime,
      ‖((stepPhase K N p : Circle) : ℂ) - (ShiftSpec.twist t p : ℂ)‖ ^ 2 / (p : ℝ))
    swap
    apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans hcut⟩, hp.2⟩
    · apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpMem, hprime⟩ := Finset.mem_filter.mp hp
      have hp' := (Finset.mem_Icc.mp hpMem).2
      have hpN := hp'.trans hcut
      have hpδ : piece N p ≤ δ := by
        apply (div_le_iff₀ hlog).mpr
        rw [← Real.log_rpow (by positivity : 0 < (N : ℝ))]
        exact Real.log_le_log (by exact_mod_cast hprime.pos)
          ((Nat.cast_le.mpr hp').trans (Nat.floor_le (by positivity)))
      have hx : piece N p ∈ Ioc (0 : ℝ) 1 :=
        ⟨piece_pos (by omega) hprime, piece_le_of_le (by omega) hprime.pos hpN⟩
      rw [stepPhase_at_prime K N hprime hpN]
      rw [show extendMark K (piece N p) = 1 by
        simpa [extendMark, NoiseSpec.extendMark, hx] using
          hsmall ⟨piece N p, hx⟩ (hpδ.trans (min_le_left _ _))]
      simp only [← dist_eq_norm, ShiftLimits.Phase.one_eval]
      change dist (ShiftSpec.twist t p) 1 ^ 2 / (p : ℝ) ≤
        dist 1 (ShiftSpec.twist t p) ^ 2 / (p : ℝ)
      rw [dist_comm]
  have hs := hsep ((N : ℝ) ^ δ) t hN ht hd
  rw [Real.log_rpow (by positivity)] at hs
  rw [abs_mul, abs_of_pos hlog, le_div_iff₀ hδ]
  linarith only [hs, show |t| * Real.log (N : ℝ) * δ =
    |t| * (Real.log (N : ℝ) * δ) by ring]

private def markEnergy (K : PartSize → Circle) (a x : ℝ) : ℝ :=
  dist (extendMark K x) (Circle.exp (a * x)) ^ 2

private theorem measurable_markEnergy (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    (a : ℝ) : Measurable (markEnergy K a) :=
  ((measurableExtendMark hK).dist (by fun_prop)).pow_const 2

private theorem primeEnergy_le (K : PartSize → Circle) (d : ℝ) (N : ℕ+) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (markEnergy K (t * Real.log (N : ℝ)) x)
      ∂ShiftLimits.BinIntensitySpec.primePieceMeasure d N) ≤
    ENNReal.ofReal (ShiftSpec.delta N (stepPhase K N) (ShiftSpec.twist t)) := by
  classical
  rw [ShiftLimits.BinIntensitySpec.primePieceMeasure, lintegral_finsetSum_measure]
  rw [ShiftSpec.delta, ShiftLimits.Phase.delta, ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => by positivity)]
  trans (∑ p ∈ ShiftLimits.BinIntensitySpec.largePrimes d N, ENNReal.ofReal
    (‖(stepPhase K N p : ℂ) - (ShiftSpec.twist t p : ℂ)‖ ^ 2 / (p : ℝ)))
  swap
  apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => bot_le)
  · intro p hp
    simp only [largePrimes, Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.1.one_lt.le, by omega⟩, hp.2.1⟩
  · apply Finset.sum_le_sum
    intro p hp
    simp only [largePrimes, Finset.mem_filter, Finset.mem_range] at hp
    have hpN : p ≤ (N : ℕ) := by omega
    have hN : (1 : ℝ) < N := by exact_mod_cast hp.2.1.one_lt.trans_le hpN
    have hlog := (Real.log_pos hN).ne'
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, stepPhase_at_prime K N hp.2.1 hpN,
      ← ENNReal.ofReal_mul (by positivity), mul_comm, ← div_eq_mul_inv]
    apply le_of_eq
    congr 1
    unfold markEnergy piece
    rw [show t * Real.log (N : ℝ) * (Real.log (p : ℝ) / Real.log (N : ℝ)) =
      t * Real.log (p : ℝ) by field_simp]
    simp only [← dist_eq_norm]
    rfl

private theorem fixedStripEnergy (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    {N : ℕ → ℕ+} (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    {t : ℕ → ℝ} {a C : ℝ}
    (ha : Tendsto (fun i => t i * Real.log (N i : ℝ)) atTop (𝓝 a))
    (hC : ∀ i, ShiftSpec.delta (N i) (stepPhase K (N i)) (ShiftSpec.twist (t i)) ≤ C)
    (d : ℝ) (hd : 0 < d) (hd₁ : d < 1) :
    (∫⁻ x, ENNReal.ofReal (markEnergy K a x) ∂ShiftLimits.BinIntensitySpec.pieceDensity d) ≤
      ENNReal.ofReal (C + 1) := by
  classical
  let : Fact (0 < d) := ⟨hd⟩
  let : Fact (d < 1) := ⟨hd₁⟩
  let μ := densityFinite d
  let μs (i : ℕ) := primeFinite d (N i)
  have hμ : Tendsto μs atTop (𝓝 μ) := (primeFinite_limit d).comp hN
  obtain ⟨cuts, hcuts⟩ := hK.1
  -- Removing the cut points gives open positive superlevel sets and preserves the limiting integral.
  let U := Ioo (0 : ℝ) 1 \ (cuts : Set ℝ)
  have hU : IsOpen U := isOpen_Ioo.sdiff cuts.finite_toSet.isClosed
  let f := U.indicator (markEnergy K a)
  have hf : Measurable f := (measurable_markEnergy K hK a).indicator hU.measurableSet
  have hfn : 0 ≤ f := fun x => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hUae : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ U := by
    have he : ∀ᵐ x ∂(volume.restrict (Ioc d 1)), x ∈ Ioc d 1 :=
      ae_restrict_mem measurableSet_Ioc
    have hc : ∀ᵐ x ∂(volume.restrict (Ioc d 1)), x ∉ insert (1 : ℝ) (cuts : Set ℝ) :=
      compl_mem_ae_iff.mpr ((Set.Finite.insert 1 cuts.finite_toSet).measure_zero _)
    change ∀ᵐ x ∂(volume.restrict (Ioc d 1)).withDensity _, x ∈ U
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [he, hc] with x hx hx'
    simp only [mem_insert_iff, not_or] at hx'
    exact ⟨⟨hd.trans hx.1, lt_of_le_of_ne hx.2 hx'.1⟩, hx'.2⟩
  have hopen (s : ℝ) (hs : 0 < s) : IsOpen {x | s < f x} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hxU : x ∈ U := by
      by_contra hxU
      simp [f, indicator_of_notMem hxU, not_lt_of_ge hs.le] at hx
    have hxI : x ∈ Ioc (0 : ℝ) 1 := ⟨hxU.1.1, hxU.1.2.le⟩
    have hconst : ∀ᶠ y in 𝓝 x, extendMark K y = K ⟨x, hxI⟩ := by
      have hcomp : ∀ᶠ y in 𝓝 x, ∀ c ∈ cuts, (y < c ↔ x < c) ∧ (c < y ↔ c < x) := by
        apply (Filter.eventually_all_finset _).2
        intro c hc
        rcases lt_or_gt_of_ne (show x ≠ c from fun he => hxU.2 (he.symm ▸ hc)) with h | h
        · filter_upwards [Iio_mem_nhds h] with y hy
          exact ⟨iff_of_true hy h, iff_of_false hy.not_gt h.not_gt⟩
        · filter_upwards [Ioi_mem_nhds h] with y hy
          exact ⟨iff_of_false hy.not_gt h.not_gt, iff_of_true hy h⟩
      filter_upwards [hU.mem_nhds hxU, hcomp] with y hy hy'
      have hyI : y ∈ Ioc (0 : ℝ) 1 := ⟨hy.1.1, hy.1.2.le⟩
      simpa [extendMark, NoiseSpec.extendMark, hyI] using hcuts ⟨y, hyI⟩ ⟨x, hxI⟩ hy'
    have ht : ContinuousAt f x := by
      apply (show ContinuousAt (fun y => dist (K ⟨x, hxI⟩) (Circle.exp (a * y)) ^ 2) x
        from (by fun_prop)).congr
      filter_upwards [hU.mem_nhds hxU, hconst] with y hy hy'
      simp [f, indicator_of_mem hy, markEnergy, hy']
    exact ht.eventually_const_lt hx
  have hlower :
      (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ)) ≤
        atTop.liminf (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i : Measure ℝ)) := by
    simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hfn) hf.aemeasurable]
    refine (lintegral_mono_ae ?_).trans
      (lintegral_liminf_le (fun _ => Antitone.measurable (fun s t hst =>
        measure_mono (fun _ hx => hst.trans_lt hx))))
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact finiteMeasure_open_lower hμ (hopen s hs)
  have hmass := hμ.mass
  let M := μ.mass + 1
  have hMeq : (M : ℝ) = (μ.mass : ℝ) + 1 := by simp [M]
  have hM : (0 : ℝ) < (M : ℝ) := by rw [hMeq]; positivity
  have hmass' : ∀ᶠ i in atTop, (μs i).mass ≤ M :=
    (hmass.eventually_lt_const (by dsimp [M]; simp)).mono fun _ h => h.le
  have herr := ((tendsto_const_nhds (x := a)).sub ha).abs
  have he : ∀ᶠ i in atTop, |a - t i * Real.log (N i : ℝ)| < 1 / (4 * (M : ℝ) : ℝ) := by
    apply herr.eventually_lt_const
    simpa using (show (0 : ℝ) < 1 / (4 * (M : ℝ) : ℝ) by positivity)
  have hup : ∀ᶠ i in atTop,
      (∫⁻ x, ENNReal.ofReal (f x) ∂(μs i : Measure ℝ)) ≤ ENNReal.ofReal (C + 1) := by
    filter_upwards [hmass', he] with i hi hi'
    let b := t i * Real.log (N i : ℝ)
    let e : ℝ := 1 / (M : ℝ)
    have he₀ : 0 ≤ e := by positivity
    have hae : ∀ᵐ x ∂(μs i : Measure ℝ), x ∈ Ioc d 1 := by
      change ∀ᵐ x ∂ShiftLimits.BinIntensitySpec.primePieceMeasure d (N i), x ∈ Ioc d 1
      rw [ae_iff]
      classical
      simp only [ShiftLimits.BinIntensitySpec.primePieceMeasure, Measure.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro p hp
      simp only [ShiftLimits.BinIntensitySpec.largePrimes, Finset.mem_filter, Finset.mem_range] at hp
      have hpN : p ≤ (N i : ℕ) := by omega
      have hpx : piece (N i) p ∈ Ioc d 1 :=
        ⟨hp.2.2, piece_le_of_le (hp.2.1.one_lt.trans_le hpN) hp.2.1.pos hpN⟩
      simp [Measure.smul_apply, mem_Ioc.mp hpx]
    have hpw : ∀ᵐ x ∂(μs i : Measure ℝ), f x ≤ markEnergy K b x + e := by
      filter_upwards [hae] with x hx
      have hxx : 0 ≤ x := hd.le.trans hx.1.le
      have hdist := exp_distance_le (a * x) (b * x)
      rw [← sub_mul, abs_mul, abs_of_nonneg hxx] at hdist
      have hxerr : dist (Circle.exp (a * x)) (Circle.exp (b * x)) ≤ e / 4 := by
        refine hdist.trans ((mul_le_of_le_one_right (abs_nonneg _) hx.2).trans ?_)
        exact hi'.le.trans_eq (by dsimp [e]; ring)
      have hab := abs_dist_sub_le (Circle.exp (a * x)) (Circle.exp (b * x)) (extendMark K x)
      simp only [dist_comm _ (extendMark K x)] at hab
      have hp := circleDist_le_two (extendMark K x) (Circle.exp (a * x))
      have hq := circleDist_le_two (extendMark K x) (Circle.exp (b * x))
      have hmul := mul_le_mul (le_trans (le_abs_self _) (hab.trans hxerr))
        (show dist (extendMark K x) (Circle.exp (a * x)) +
          dist (extendMark K x) (Circle.exp (b * x)) ≤ 4 by linarith)
        (add_nonneg dist_nonneg dist_nonneg) (by positivity)
      have hf' : f x ≤ markEnergy K a x := Set.indicator_le_self' (fun _ _ => sq_nonneg _) _
      exact hf'.trans (by unfold markEnergy; nlinarith only [hmul])
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (markEnergy K b x) + ENNReal.ofReal e ∂(μs i : Measure ℝ) := by
        apply lintegral_mono_ae
        filter_upwards [hpw] with x hx
        rw [← ENNReal.ofReal_add (show 0 ≤ markEnergy K b x from sq_nonneg _) he₀]
        exact ENNReal.ofReal_le_ofReal hx
      _ ≤ ENNReal.ofReal C + 1 := by
        rw [lintegral_add_left ((measurable_markEnergy K hK b).ennreal_ofReal), lintegral_const]
        apply add_le_add
        · exact (primeEnergy_le K d (N i) (t i)).trans (ENNReal.ofReal_le_ofReal (hC i))
        · rw [← FiniteMeasure.ennreal_mass]
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul he₀]
          exact (ENNReal.ofReal_le_ofReal (show e * ((μs i).mass : ℝ) ≤ 1 by
            rw [one_div_mul_eq_div, div_le_one hM]
            exact_mod_cast hi)).trans_eq (by simp)
      _ = _ := by rw [ENNReal.ofReal_add ((phaseDelta_nonneg _ _ _).trans (hC i)) zero_le_one,
        ENNReal.ofReal_one]
  have heq : (∫⁻ x, ENNReal.ofReal (markEnergy K a x) ∂(μ : Measure ℝ)) =
      (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ)) :=
    lintegral_congr_ae (hUae.mono fun x hx => by simp [f, indicator_of_mem hx])
  exact heq.le.trans (hlower.trans (liminf_le_of_frequently_le hup.frequently))

private theorem intervalEnergy (K : PartSize → Circle) (hK : IsIntervalStepMark K)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ N : ℕ+ in atTop, ∃ t, |t| ≤ C ∧
      ShiftSpec.delta N (stepPhase K N) (ShiftSpec.twist t) ≤ C) :
    ∃ a, (∫⁻ x, ENNReal.ofReal (markEnergy K a x) ∂partIntensity) ≤
      ENNReal.ofReal (C + 1) := by
  obtain ⟨B, hB, hinit⟩ := initialSegment K hK C hC
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h.and hinit)
  let N (i : ℕ) : ℕ+ := ⟨(N₀ : ℕ) + i, by have := N₀.pos; omega⟩
  have hN (i : ℕ) : N₀ ≤ N i := by change (N₀ : ℕ) ≤ (N₀ : ℕ) + i; omega
  have hlarge : Tendsto (fun i => (N i : ℕ)) atTop atTop :=
    tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m, fun i hi => by dsimp [N]; omega⟩
  choose t ht hd using fun i => (hN₀ (N i) (hN i)).1
  have ht' (i : ℕ) : t i * Real.log (N i : ℝ) ∈ Icc (-B) B :=
    abs_le.mp ((hN₀ (N i) (hN i)).2 (t i) (ht i) (hd i))
  obtain ⟨a, _, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq ht'
  refine ⟨a, ?_⟩
  have hstrip := fixedStripEnergy K hK (hlarge.comp hφ.tendsto_atTop) ha (fun i => hd (φ i))
  let d (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)
  have hd₀ (j : ℕ) : 0 < d j := by dsimp [d]; positivity
  have hd₁ (j : ℕ) : d j < 1 := by
    dsimp [d]
    rw [div_lt_iff₀ (by positivity), one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hdu : Tendsto d atTop (𝓝 0) := by
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    simpa [d, Nat.cast_add, add_assoc, Function.comp_def, one_div, htwo] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hset : (⋃ j, Ioi (d j)) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨fun ⟨j, hj⟩ => (hd₀ j).trans hj, fun hx => (hdu.eventually_lt_const hx).exists⟩
  have hdir : Directed (· ⊆ ·) (fun j => Ioi (d j)) := by
    apply Monotone.directed_le
    intro j k hjk
    apply Ioi_subset_Ioi
    dsimp [d]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 2)
  have hre (j : ℕ) : partIntensity.restrict (Ioi (d j)) =
      ShiftLimits.BinIntensitySpec.pieceDensity (d j) := by
    rw [partIntensity, restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    congr 2
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hd₀ j).trans h.1, h.2⟩⟩
  calc
    _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (markEnergy K a x) ∂partIntensity := by
      have hmem : ∀ᵐ x ∂partIntensity, x ∈ Ioi (0 : ℝ) := ae_partIntensity.mono fun _ hx => hx.1
      rw [Measure.restrict_eq_self_of_ae_mem hmem]
    _ = ⨆ j, ∫⁻ x, ENNReal.ofReal (markEnergy K a x)
        ∂ShiftLimits.BinIntensitySpec.pieceDensity (d j) := by
      rw [← hset, setLIntegral_iUnion_of_directed _ hdir]
      simp_rw [hre]
    _ ≤ _ := iSup_le fun j => hstrip (d j) (hd₀ j) (hd₁ j)

private theorem approximationEnergy (K L : PartSize → Circle) (hK : IsIntervalStepMark K)
    (hL : IsIntervalStepMark L) (a : ℝ) (C : ℝ≥0∞)
    (henergy : (∫⁻ x, ENNReal.ofReal (markEnergy K a x) ∂partIntensity) ≤ C)
    (happrox : (∫⁻ x, ENNReal.ofReal
      (dist (extendMark L x) (extendMark K x * Circle.exp (-(a * x)))) ∂partIntensity) ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (dist (extendMark L x) 1 ^ 2) ∂partIntensity) ≤ 2 * C + 4 := by
  let D (x : ℝ) := dist (extendMark L x) (extendMark K x * Circle.exp (-(a * x)))
  have heq (x : ℝ) : dist (extendMark K x * Circle.exp (-(a * x))) 1 =
      dist (extendMark K x) (Circle.exp (a * x)) := by
    rw [← circle_dist_mul_right _ _ (Circle.exp (a * x)), mul_assoc, ← Circle.exp_add,
      neg_add_cancel, Circle.exp_zero, mul_one, one_mul]
  have hp (x : ℝ) : dist (extendMark L x) 1 ^ 2 ≤ 2 * markEnergy K a x + 4 * D x := by
    have h := dist_triangle (extendMark L x) (extendMark K x * Circle.exp (-(a * x))) 1
    rw [heq] at h
    have hs := pow_le_pow_left₀ dist_nonneg h 2
    have hd : D x ≤ 2 := circleDist_le_two _ _
    have hp := mul_nonpos_of_nonneg_of_nonpos (dist_nonneg (x := extendMark L x)
      (y := extendMark K x * Circle.exp (-(a * x)))) (sub_nonpos.mpr hd)
    unfold markEnergy
    change (D x * (D x - 2)) ≤ 0 at hp
    change dist (extendMark L x) 1 ^ 2 ≤
      (D x + dist (extendMark K x) (Circle.exp (a * x))) ^ 2 at hs
    nlinarith only [hs, hp, sq_nonneg (D x - dist (extendMark K x) (Circle.exp (a * x)))]
  have hm : Measurable D :=
    (measurableExtendMark hL).dist ((measurableExtendMark hK).mul (by fun_prop))
  calc
    _ ≤ ∫⁻ x, 2 * ENNReal.ofReal (markEnergy K a x) + 4 * ENNReal.ofReal (D x)
      ∂partIntensity := by
        apply lintegral_mono
        intro x
        have h₁ : 0 ≤ markEnergy K a x := sq_nonneg _
        have h₂ : 0 ≤ D x := dist_nonneg
        convert ENNReal.ofReal_le_ofReal (hp x) using 1
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
    _ ≤ _ := by
      have hm₁ : Measurable (fun x => 2 * ENNReal.ofReal (markEnergy K a x)) :=
        measurable_const.mul (measurable_markEnergy K hK a).ennreal_ofReal
      rw [lintegral_add_left hm₁,
        lintegral_const_mul _ (measurable_markEnergy K hK a).ennreal_ofReal,
        lintegral_const_mul _ hm.ennreal_ofReal]
      exact add_le_add (mul_le_mul_right henergy _) (by simpa [D] using mul_le_mul_right happrox 4)

private theorem abs_arg_le_chord (z : Circle) :
    |Complex.arg (z : ℂ)| ≤ (Real.pi / 2) * dist z 1 := by
  let θ := Complex.arg (z : ℂ)
  have hθ : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have hs := Real.mul_abs_le_abs_sin hθ
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  have hdist : dist z 1 = 2 * |Real.sin (θ / 2)| := by
    change dist (z : ℂ) (1 : ℂ) = _
    rw [dist_eq_norm, show (z : ℂ) = Complex.exp (Complex.I * θ) by
      rw [mul_comm]
      exact (congrArg Subtype.val (Circle.exp_arg z)).symm,
      Complex.norm_exp_I_mul_ofReal_sub_one]
    simp
  change |θ| ≤ _
  rw [hdist]
  have h := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  field_simp [Real.pi_ne_zero] at h
  linarith

private theorem angleEnergy_le (L : PartSize → Circle) :
    (∫⁻ x, ENNReal.ofReal (Complex.arg ((extendMark L x : Circle) : ℂ) ^ 2) ∂partIntensity) ≤
      ENNReal.ofReal ((Real.pi / 2) ^ 2) *
        (∫⁻ x, ENNReal.ofReal (dist (extendMark L x) 1 ^ 2) ∂partIntensity) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (Complex.arg ((extendMark L x : Circle) : ℂ) ^ 2) ≤
    ENNReal.ofReal ((Real.pi / 2) ^ 2) * ENNReal.ofReal (dist (extendMark L x) 1 ^ 2)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  exact (sq_abs _).ge.trans
    (pow_le_pow_left₀ (abs_nonneg _) (abs_arg_le_chord (extendMark L x)) 2)

theorem removeLinearPhase : removeLinearPhaseStatement := by
  intro K ρ hK hlim hρ
  obtain ⟨C, hC⟩ := boundedPower_one K hK hlim hρ
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hC
  let A := ENNReal.ofReal (|C| + 1)
  have hA : A ≠ ∞ := ENNReal.ofReal_ne_top
  have ha (j : ℕ) (hj : J ≤ j) := intervalEnergy (K j) (hK j) (abs_nonneg C)
    ((hJ j hj).mono fun N ⟨t, ht, ht'⟩ => ⟨t, ht.trans (le_abs_self C),
      (by simpa only [zpow_one] using ht'.trans (le_abs_self C))⟩)
  choose a ha' using ha
  let a' (j : ℕ) := if h : J ≤ j then a j h else 0
  have henergy (j : ℕ) (hj : J ≤ j) :
      (∫⁻ x, ENNReal.ofReal (markEnergy (K j) (a' j) x) ∂partIntensity) ≤ A := by
    simpa [a', hj, A] using ha' j hj
  let ε (j : ℕ) : ℝ≥0∞ := ((j + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hε (j : ℕ) : 0 < ε j := ENNReal.inv_pos.mpr (by simp)
  choose L hL hmark hprod using fun j =>
    approximateResidual (K j) (hK j) (a' j) (ε j) (hε j)
  have hε₁ (j : ℕ) : ε j ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_pos j)
  let B := 2 * A + 4
  let D := ENNReal.ofReal ((Real.pi / 2) ^ 2) * B
  refine ⟨J, B + D, a', L, lt_top_iff_ne_top.mpr (by dsimp [B, D]; finiteness), ?_⟩
  intro j hj
  have hAB : A ≤ B := by
    calc
      A = 1 * A := (one_mul _).symm
      _ ≤ 2 * A := mul_le_mul_left (by norm_num) _
      _ ≤ _ := le_self_add
  have hnew : (∫⁻ x, ENNReal.ofReal (dist (extendMark (L j) x) 1 ^ 2)
      ∂partIntensity) ≤ B :=
    approximationEnergy _ _ (hK j) (hL j) _ A (henergy j hj) ((hmark j).trans (hε₁ j))
  exact ⟨hL j, (henergy j hj).trans (hAB.trans le_self_add), hmark j, hprod j,
    hnew.trans le_self_add, ((angleEnergy_le (L j)).trans (mul_le_mul_right hnew _)).trans le_add_self⟩

end

end ComplexShiftLimits
