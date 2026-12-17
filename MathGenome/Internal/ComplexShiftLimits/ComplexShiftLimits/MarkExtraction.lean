import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DivisorVariance
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Noise
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeakCompact
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits

noncomputable section

open NoiseDataSpec MarkExtractionSpec
open ShiftLimits.ValuationCostSpec (average)
open ShiftLimits.BinIntensitySpec (WeakLimit largePrimes)
open scoped BoundedContinuousFunction

private theorem abs_principalAngle_le (z : Circle) :
    |(principalAngle z : ℝ)| ≤ Real.pi :=
  abs_le.mpr (principalAngle z).property

private theorem tendsto_principalAngle_zero {z : ℕ → Circle}
    (hz : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun j => (principalAngle (z j) : ℝ)) atTop (𝓝 0) := by
  have h : ContinuousAt Complex.arg (1 : ℂ) :=
    Complex.continuousAt_arg (by simp [Complex.mem_slitPlane_iff])
  have hc : Continuous (fun w : Circle => (w : ℂ)) := continuous_subtype_val
  have hcast : Tendsto (fun j => (z j : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    hc.continuousAt.tendsto.comp hz
  simpa [principalAngle, Function.comp_def] using h.tendsto.comp hcast

theorem repeatedAngleCostLimit : repeatedAngleCostLimitStatement := by
  classical
  intro N g hg
  let f (j p : ℕ) : ℝ :=
    if p.Prime then |(principalAngle (g j p) : ℝ)| / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  let b (p : ℕ) : ℝ := (2 * Real.pi) * (1 / (p : ℝ) ^ 2)
  have hb : Summable b := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  have hf0 (j p : ℕ) : 0 ≤ f j p := by
    dsimp [f]
    split_ifs with hp
    · have h : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      positivity
    · exact le_rfl
  have hbound (j p : ℕ) : ‖f j p‖ ≤ b p := by
    rw [Real.norm_of_nonneg (hf0 j p)]
    by_cases hp : p.Prime
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos hp0 (by linarith)
      simp only [f, hp, ite_true, b, mul_one_div]
      rw [div_le_div_iff₀ hden (sq_pos_of_pos hp0)]
      calc
        _ ≤ Real.pi * (p : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (abs_principalAngle_le _) (sq_nonneg _)
        _ ≤ _ := by
          have h := mul_nonneg (mul_nonneg Real.pi_pos.le hp0.le) (sub_nonneg.mpr hp2)
          nlinarith
    · simp only [f, hp, ite_false]
      exact mul_nonneg (by positivity) (by positivity)
  have ht (p : ℕ) : Tendsto (fun j => f j p) atTop (𝓝 0) := by
    by_cases hp : p.Prime
    · simpa [f, hp] using ((tendsto_principalAngle_zero (hg p hp)).abs.div_const
        ((p : ℝ) * ((p : ℝ) - 1)))
    · simp [f, hp]
  have hlim : Tendsto (fun j => ∑' p, f j p) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hb ht
      (Eventually.of_forall hbound)
  refine squeeze_zero (fun j => ?_) (fun j => ?_) hlim
  · exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  · let S := (Finset.range ((N j : ℕ) + 1)).filter Nat.Prime
    have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
    have hsum : (∑ p ∈ S, |(principalAngle (g j p) : ℝ)| /
        ((p : ℝ) * ((p : ℝ) - 1))) = ∑ p ∈ S, f j p :=
      Finset.sum_congr rfl (fun p hp => by simp [f, hS p hp])
    exact (DivisorVariance.repeatedPrimeError (N j) S (fun p => principalAngle (g j p))
      (N j).property hS).trans (hsum.le.trans
        ((hb.of_norm_bounded (hbound j)).sum_le_tsum S (fun p _ => hf0 j p)))

private theorem principalAngle_le_chord (z : Circle) :
    |(principalAngle z : ℝ)| ≤ (Real.pi / 2) * ‖(z : ℂ) - 1‖ := by
  let θ := Complex.arg (z : ℂ)
  change |θ| ≤ _
  have hθ := abs_principalAngle_le z
  change |θ| ≤ Real.pi at hθ
  have he : Complex.exp (Complex.I * (θ : ℂ)) = (z : ℂ) := by
    rw [mul_comm]
    simpa only [Circle.norm_coe, Complex.ofReal_one, one_mul, θ] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  have hs := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
  have hh : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    by_cases ht : θ < 0
    · rw [abs_of_neg ht, neg_div, Real.sin_neg, abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [Complex.neg_pi_lt_arg (z : ℂ), Real.pi_pos])
    · rw [abs_of_nonneg (le_of_not_gt ht), abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [le_of_not_gt ht])
        (by linarith [Complex.arg_le_pi (z : ℂ), Real.pi_pos])
  rw [← he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num), hh]
  calc
    |θ| = Real.pi * (2 / Real.pi * (|θ| / 2)) := by field_simp
    _ ≤ Real.pi * Real.sin (|θ| / 2) := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
    _ = _ := by ring

private theorem measurable_includePositive : Measurable includePositive := by
  unfold includePositive
  exact (measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk measurable_snd

private theorem squaredAngleMeasure_univ (μ : Measure MarkedPart) :
    squaredAngleMeasure μ univ = angleEnergy μ := by
  rw [squaredAngleMeasure, Measure.map_apply measurable_includePositive MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

/-- Extract the compact weighted measures and the rotations on a common subsequence. -/
theorem weightedMarksRotationSubsequence (μ : ℕ → Measure MarkedPart)
    (C : ℝ≥0) (hC : ∀ j, angleEnergy (μ j) ≤ (C : ℝ≥0∞)) :
    ∃ (ν : FiniteMeasure Rectangle) (γ : Circle) (φ : ℕ → ℕ),
      ν.mass ≤ C ∧ StrictMono φ ∧
      WeakLimit (fun j => squaredAngleMeasure (μ (φ j))) (ν : Measure Rectangle) ∧
      Tendsto (fun j => noiseRotation (μ (φ j))) atTop (𝓝 γ) := by
  let (j : ℕ) : IsFiniteMeasure (squaredAngleMeasure (μ j)) :=
    ⟨by rw [squaredAngleMeasure_univ]; exact (hC j).trans_lt ENNReal.coe_lt_top⟩
  let νj (j : ℕ) : FiniteMeasure Rectangle := ⟨squaredAngleMeasure (μ j), inferInstance⟩
  have hm (j : ℕ) : (νj j).mass ≤ C := by
    exact ENNReal.coe_le_coe.mp (by
      rw [FiniteMeasure.ennreal_mass]
      change squaredAngleMeasure (μ j) univ ≤ _
      rw [squaredAngleMeasure_univ]
      exact hC j)
  obtain ⟨ν, ψ, hν, hψ, hlim⟩ := finiteMeasureSubsequence C νj hm
  obtain ⟨γ, η, hη, hrot⟩ :=
    CompactSpace.tendsto_subseq (fun j => noiseRotation (μ (ψ j)))
  refine ⟨ν, γ, ψ ∘ η, hν, hψ.comp hη, ?_, hrot⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim.comp hη.tendsto_atTop)

private theorem primeAngleEnergy_formula (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    angleEnergy (primeMarkMeasure N g) =
      ENNReal.ofReal (∑ p ∈ (Finset.Icc 1 (N : ℕ)).filter Nat.Prime,
        (principalAngle (g p) : ℝ) ^ 2 / (p : ℝ)) := by
  classical
  let P := (Finset.range ((N : ℕ) + 1)).filter Nat.Prime
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime := (Finset.mem_filter.mp hp).2
  have hP : P = (Finset.Icc 1 (N : ℕ)).filter Nat.Prime := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨h, hpr⟩ => ⟨⟨hpr.one_lt.le, by omega⟩, hpr⟩,
      fun ⟨⟨_, h⟩, hpr⟩ => ⟨by omega, hpr⟩⟩
  rw [← hP, ENNReal.ofReal_sum_of_nonneg (fun p hp => div_nonneg (sq_nonneg _) (Nat.cast_nonneg p))]
  simp only [angleEnergy, primeMarkMeasure, lintegral_finsetSum_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  change (∑ p ∈ P.attach, ((p.val : ℝ≥0∞)⁻¹) *
    ENNReal.ofReal ((principalAngle (g p) : ℝ) ^ 2)) = _
  rw [← Finset.sum_attach P (fun p => ENNReal.ofReal
    ((principalAngle (g p) : ℝ) ^ 2 / (p : ℝ)))]
  apply Finset.sum_congr rfl
  intro p _
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (hp p p.property).pos),
    div_eq_mul_inv, ENNReal.ofReal_natCast, mul_comm]

private theorem primeAngleEnergy_le (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    angleEnergy (primeMarkMeasure N g) ≤
      ENNReal.ofReal ((Real.pi / 2) ^ 2 * ShiftSpec.delta N g 1) := by
  rw [primeAngleEnergy_formula]
  apply ENNReal.ofReal_le_ofReal
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hc := principalAngle_le_chord (g p)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, mul_pow] at hsq
  change _ ≤ (Real.pi / 2) ^ 2 * (‖(g p : ℂ) - 1‖ ^ 2 / (p : ℝ))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsq (by positivity)

open private restrictFinite finiteMeasure_apply_tendsto restrict_limit from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex
open private finiteMeasure_of_closed_upper from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

private instance : Nonempty Rectangle := ⟨atZero (principalAngle 1)⟩

private def lowerSize (a : ℝ) : Set Rectangle := (fun z => (z.1 : ℝ)) ⁻¹' Iic a

private theorem lowerSize_closed (a : ℝ) : IsClosed (lowerSize a) :=
  isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)

set_option maxHeartbeats 650000 in
/-- A decreasing cutoff can capture the boundary component of a weak limit
along a further subsequence. The limit assigns no mass to positive size fibers. -/
theorem lowerMarksSubsequence (νj : ℕ → FiniteMeasure Rectangle) (ν : FiniteMeasure Rectangle)
    (hν : Tendsto νj atTop (𝓝 ν))
    (hnull : ∀ a > (0 : ℝ), (ν : Measure Rectangle) {z | (z.1 : ℝ) = a} = 0) :
    ∃ (φ : ℕ → ℕ) (δ : ℕ → ℝ),
      StrictMono φ ∧ (∀ j, 0 < δ j) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      WeakLimit (fun j => lowerAngleMeasure (νj (φ j) : Measure Rectangle) (δ j))
        (lowerAngleMeasure (ν : Measure Rectangle) 0) := by
  classical
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hpos (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hanti : Antitone δ := by
    intro i j hij
    dsimp [δ]
    gcongr
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hfixed (k : ℕ) :
      Tendsto (fun j => (νj j : Measure Rectangle) (lowerSize (δ k))) atTop
        (𝓝 ((ν : Measure Rectangle) (lowerSize (δ k)))) := by
    apply finiteMeasure_apply_tendsto hν
    apply measure_mono_null _ (hnull _ (hpos k))
    exact (Continuous.frontier_preimage_subset
      (continuous_subtype_val.comp continuous_fst) _).trans
        (preimage_mono (frontier_Iic_subset _))
  have hη (k : ℕ) : ∃ b : ℕ, ∀ j ≥ b,
      dist ((νj j : Measure Rectangle) (lowerSize (δ k))).toReal
        ((ν : Measure Rectangle) (lowerSize (δ k))).toReal < δ k := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hfixed k)
    exact eventually_atTop.mp (Metric.tendsto_nhds.mp ht _ (hpos k))
  choose b hb using hη
  let φ : ℕ → ℕ := Nat.rec (b 0) (fun n i => max (i + 1) (b (n + 1)))
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    Nat.lt_of_succ_le (le_max_left (φ n + 1) (b (n + 1)))
  have hbφ (n : ℕ) : b n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hi (F : Set Rectangle) (hF : IsClosed F) :
      Tendsto (fun j => (ν : Measure Rectangle) (F ∩ lowerSize (δ j))) atTop
        (𝓝 ((ν : Measure Rectangle) (F ∩ lowerSize 0))) := by
    have heq : (⋂ j, F ∩ lowerSize (δ j)) = F ∩ lowerSize 0 := by
      ext z
      simp only [mem_iInter, mem_inter_iff, lowerSize, mem_preimage, mem_Iic]
      exact ⟨fun hz => ⟨(hz 0).1, le_of_tendsto_of_tendsto' tendsto_const_nhds hδ (fun j => (hz j).2)⟩,
        fun hz j => ⟨hz.1, hz.2.trans (hpos j).le⟩⟩
    rw [← heq]
    apply tendsto_measure_iInter_atTop
    · exact fun j => (hF.inter (lowerSize_closed _)).measurableSet.nullMeasurableSet
    · exact fun i j hij => inter_subset_inter_right _ (fun z hz => hz.trans (hanti hij))
    · exact ⟨0, measure_ne_top _ _⟩
  let τj (j : ℕ) := restrictFinite (νj (φ j)) (lowerSize (δ j))
  let τ := restrictFinite ν (lowerSize 0)
  have hweak : Tendsto τj atTop (𝓝 τ) := by
    apply finiteMeasure_of_closed_upper
    · apply ENNReal.tendsto_coe.mp
      simp only [FiniteMeasure.ennreal_mass]
      change Tendsto (fun j => ((νj (φ j) : Measure Rectangle).restrict
        (lowerSize (δ j))) univ) atTop
        (𝓝 (((ν : Measure Rectangle).restrict (lowerSize 0)) univ))
      simp only [Measure.restrict_apply_univ]
      apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _)
        (measure_ne_top _ _)).mp
      have ha := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (by simpa using hi univ isClosed_univ)
      have hd : Tendsto (fun j => dist
          ((νj (φ j) : Measure Rectangle) (lowerSize (δ j))).toReal
          ((ν : Measure Rectangle) (lowerSize (δ j))).toReal) atTop (𝓝 0) :=
        squeeze_zero (fun _ => dist_nonneg) (fun j => (hb j (φ j) (hbφ j)).le) hδ
      exact ha.congr_dist (by simpa only [Function.comp_def, dist_comm] using hd)
    · intro F hF
      change atTop.limsup (fun j => ((νj (φ j) : Measure Rectangle).restrict
        (lowerSize (δ j))) F) ≤ ((ν : Measure Rectangle).restrict (lowerSize 0)) F
      simp only [Measure.restrict_apply hF.measurableSet]
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hi F hF)
      intro k
      refine (limsup_le_limsup ?_).trans
        (FiniteMeasure.limsup_measure_closed_le_of_tendsto (hν.comp hφ.tendsto_atTop)
          (hF.inter (lowerSize_closed (δ k))))
      filter_upwards [eventually_ge_atTop k] with j hj
      exact measure_mono (inter_subset_inter_right _ (fun z hz => hz.trans (hanti hj)))
  refine ⟨φ, δ, hφ, hpos, hanti, hδ, ?_⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak continuous_snd)

private theorem primeBand_member {N : ℕ} {δ ε : ℝ} {p : ℕ}
    (hp : p ∈ primeBand N δ ε) :
    p.Prime ∧ p ≤ N ∧ primePartSize N p ≤ ε := by
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
  unfold largePrimes at hp
  obtain ⟨hr, hpr, _⟩ := Finset.mem_filter.mp hp
  exact ⟨hpr, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), he⟩

private theorem primeBand_card_le (N : ShiftSpec.Positive) (δ ε : ℝ) (hε : ε ≤ 1 / 4) :
    ((primeBand N δ ε).card : ℝ) ≤ 2 * √(√(N : ℕ)) := by
  let R : ℝ := √(√(N : ℕ))
  have hN : (1 : ℝ) ≤ (N : ℕ) := by exact_mod_cast N.property
  have hR : (1 : ℝ) ≤ R := by
    dsimp [R]
    simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hN)
  have hsub : primeBand N δ ε ⊆ Finset.range (⌊R⌋₊ + 1) := by
    intro p hp
    obtain ⟨hpr, hpN, he⟩ := primeBand_member hp
    have hNP : 1 < (N : ℕ) := hpr.one_lt.trans_le hpN
    have hlog : 0 < Real.log (N : ℕ) := Real.log_pos (by exact_mod_cast hNP)
    have hl := (div_le_iff₀ hlog).mp (he.trans hε)
    have hp4 : (p : ℝ) ^ 4 ≤ (N : ℕ) := by
      apply (Real.log_le_log_iff (pow_pos (by exact_mod_cast hpr.pos) 4)
        (by positivity)).mp
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith
    have hprR : (p : ℝ) ≤ R := by
      apply Real.le_sqrt_of_sq_le
      apply Real.le_sqrt_of_sq_le
      rwa [← pow_mul]
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hprR))
  calc
    _ ≤ ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast
      (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    _ ≤ _ := by
      push_cast
      linarith [Nat.floor_le (zero_le_one.trans hR)]

/-- The uniform prime-band variance error is controlled by the inverse square root
of the cutoff, independently of the lower endpoint of the band. -/
theorem primeMiddleMoment_le (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ ε : ℝ) (hε : ε ≤ 1 / 4) :
    primeMiddleMoment N g δ ε ≤
      (∑ p ∈ primeBand N δ ε, (principalAngle (g p) : ℝ) ^ 2 / (p : ℝ)) +
      12 * Real.pi ^ 2 / √(N : ℕ) := by
  let R : ℝ := √(√(N : ℕ))
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.property
  have hsqrt : (0 : ℝ) < √(N : ℕ) := Real.sqrt_pos.mpr hN
  have hs : (∑ p ∈ primeBand N δ ε, |(principalAngle (g p) : ℝ)|) ≤
      2 * Real.pi * R := calc
    _ ≤ ∑ _p ∈ primeBand N δ ε, Real.pi :=
      Finset.sum_le_sum fun p _ => abs_principalAngle_le (g p)
    _ = ((primeBand N δ ε).card : ℝ) * Real.pi := by simp
    _ ≤ (2 * R) * Real.pi :=
      mul_le_mul_of_nonneg_right (primeBand_card_le N δ ε hε) Real.pi_pos.le
    _ = _ := by ring
  have hsq := pow_le_pow_left₀
    (Finset.sum_nonneg (fun p _ => abs_nonneg (principalAngle (g p) : ℝ))) hs 2
  have herr : 3 * (∑ p ∈ primeBand N δ ε, |(principalAngle (g p) : ℝ)|) ^ 2 /
      (N : ℕ) ≤ 12 * Real.pi ^ 2 / √(N : ℕ) := calc
    _ ≤ 3 * (2 * Real.pi * R) ^ 2 / (N : ℕ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hN.le
    _ = _ := by
      rw [mul_pow, show R ^ 2 = √(N : ℕ) from Real.sq_sqrt hsqrt.le]
      rw [div_eq_div_iff hN.ne' hsqrt.ne']
      calc
        _ = 3 * (2 * Real.pi) ^ 2 * (√(N : ℕ)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hN.le]; ring
  exact (DivisorVariance.centeredSecondMoment N (primeBand N δ ε)
    (fun p => principalAngle (g p)) N.property (fun _ hp => (primeBand_member hp).1)).trans
      (add_le_add_right herr _)

private theorem range_includePositive : range includePositive = (lowerSize 0)ᶜ := by
  ext z
  change (∃ x, includePositive x = z) ↔ ¬ (z.1 : ℝ) ≤ 0
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact x.1.property.1.not_ge
  · intro hz
    exact ⟨(⟨z.1, lt_of_not_ge hz, z.1.property.2⟩, z.2), by cases z; rfl⟩

private theorem includePositive_embedding : MeasurableEmbedding includePositive := by
  have hi : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := fun _ hx => ⟨hx.1.le, hx.2⟩
  have he := (Topology.IsEmbedding.inclusion hi).prodMap
    (Topology.IsEmbedding.id : Topology.IsEmbedding (id : Angle → Angle))
  apply he.measurableEmbedding
  change MeasurableSet (range includePositive)
  rw [range_includePositive]
  exact (lowerSize_closed 0).measurableSet.compl

private def sizeWeight (z : Rectangle) : ℝ≥0∞ := ENNReal.ofReal (z.1 : ℝ)

private def angleWeight (z : Rectangle) : ℝ≥0∞ := ENNReal.ofReal ((z.2 : ℝ) ^ 2)

private theorem measurable_sizeWeight : Measurable sizeWeight := by
  unfold sizeWeight
  fun_prop

private theorem measurable_angleWeight : Measurable angleWeight := by
  unfold angleWeight
  fun_prop

private theorem map_withDensity_comp {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {e : A → D} (he : Measurable e) (μ : Measure A) {w : D → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ e)).map e = (μ.map e).withDensity w := by
  ext1 E hE
  rw [Measure.map_apply he hE, withDensity_apply _ hE, withDensity_apply _ (he hE),
    Measure.restrict_map he hE, lintegral_map hw he]
  rfl

/-- The compact finite size-weighted measure (x\,\mu). -/
private def sizeWeighted (μ : Measure MarkedPart) : Measure Rectangle :=
  (μ.map includePositive).withDensity sizeWeight

private def unweight (ξ : Measure Rectangle) : Measure MarkedPart :=
  (ξ.withDensity (fun z => (sizeWeight z)⁻¹)).comap includePositive

set_option maxHeartbeats 550000 in
private theorem squaredAngleMeasure_eq (μ : Measure MarkedPart) :
    squaredAngleMeasure μ = (μ.map includePositive).withDensity angleWeight := by
  change (μ.withDensity (angleWeight ∘ includePositive)).map includePositive = _
  exact map_withDensity_comp (e := includePositive) (w := angleWeight)
    measurable_includePositive μ measurable_angleWeight

private theorem weightedMeasures_compatible (μ : Measure MarkedPart) :
    (sizeWeighted μ).withDensity angleWeight =
      (squaredAngleMeasure μ).withDensity sizeWeight := by
  rw [sizeWeighted, squaredAngleMeasure_eq, ← withDensity_mul _ measurable_sizeWeight
    measurable_angleWeight, ← withDensity_mul _ measurable_angleWeight measurable_sizeWeight,
    mul_comm]

private theorem unweight_map (ξ : Measure Rectangle) :
    (unweight ξ).map includePositive =
      (ξ.restrict (lowerSize 0)ᶜ).withDensity (fun z => (sizeWeight z)⁻¹) := by
  rw [unweight, includePositive_embedding.map_comap, range_includePositive,
    restrict_withDensity (lowerSize_closed 0).measurableSet.compl]

private theorem unweight_sizeWeighted (μ : Measure MarkedPart) :
    unweight (sizeWeighted μ) = μ := by
  apply includePositive_embedding.map_injective
  rw [unweight_map, sizeWeighted, restrict_withDensity (lowerSize_closed 0).measurableSet.compl,
    ← range_includePositive]
  have hs : (μ.map includePositive).restrict (range includePositive) = μ.map includePositive := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [includePositive_embedding.ae_map_iff]
    exact Eventually.of_forall (fun z => mem_range_self z)
  rw [hs]
  apply withDensity_inv_same measurable_sizeWeight
  · rw [includePositive_embedding.ae_map_iff]
    exact Eventually.of_forall (fun z => (ENNReal.ofReal_pos.mpr z.1.property.1).ne')
  · exact Eventually.of_forall (fun z => ENNReal.ofReal_ne_top)

private theorem atZero_measurable : Measurable atZero := measurable_const.prodMk measurable_id

private theorem boundaryMeasure_eq (ν : Measure Rectangle) :
    (lowerAngleMeasure ν 0).map atZero = ν.restrict (lowerSize 0) := by
  have hleft : (fun z : Rectangle => atZero z.2) =ᵐ[ν.restrict (lowerSize 0)] id := by
    filter_upwards [ae_restrict_mem (lowerSize_closed 0).measurableSet] with z hz
    have hz' : (z.1 : ℝ) = 0 := z.1.property.1.antisymm' hz
    exact Prod.ext (Subtype.ext hz'.symm) rfl
  rw [lowerAngleMeasure, Measure.map_map atZero_measurable measurable_snd]
  change ((ν.restrict (lowerSize 0)).map (fun z => atZero z.2)) = _
  rw [Measure.map_congr hleft, Measure.map_id]

/-- Compatibility of the two weighted limits recovers the positive-size component
and leaves precisely the angle marginal at size zero. -/
theorem identifyWeightedMarkLimit (ξ ν : Measure Rectangle)
    (h : ξ.withDensity angleWeight = ν.withDensity sizeWeight) :
    ν = squaredAngleMeasure (unweight ξ) + (lowerAngleMeasure ν 0).map atZero := by
  have hs := (lowerSize_closed 0).measurableSet
  have hinv : Measurable (fun z => (sizeWeight z)⁻¹) := measurable_sizeWeight.inv
  rw [squaredAngleMeasure_eq, unweight_map, boundaryMeasure_eq,
    ← withDensity_mul _ hinv measurable_angleWeight,
    mul_comm, withDensity_mul _ measurable_angleWeight hinv,
    ← restrict_withDensity hs.compl, h, restrict_withDensity hs.compl,
    withDensity_inv_same measurable_sizeWeight]
  · exact (Measure.restrict_compl_add_restrict hs).symm
  · filter_upwards [ae_restrict_mem hs.compl] with z hz
    exact (ENNReal.ofReal_pos.mpr (lt_of_not_ge hz)).ne'
  · exact Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top)

private def densityFinite {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : FiniteMeasure X) (f : X →ᵇ ℝ≥0) : FiniteMeasure X :=
  ⟨(m : Measure X).withDensity (fun x => (f x : ℝ≥0∞)),
    isFiniteMeasure_withDensity (f.lintegral_lt_top_of_nnreal _).ne⟩

private theorem tendsto_densityFinite {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {ξj : ℕ → FiniteMeasure X} {ξ : FiniteMeasure X}
    (hξ : Tendsto ξj atTop (𝓝 ξ)) (f : X →ᵇ ℝ≥0) :
    Tendsto (fun j => densityFinite (ξj j) f) atTop (𝓝 (densityFinite ξ f)) := by
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at hξ ⊢
  intro g
  have hi (m : Measure X) :
      (∫⁻ x, (g x : ℝ≥0∞) ∂m.withDensity (fun x => (f x : ℝ≥0∞))) =
        ∫⁻ x, ((f * g) x : ℝ≥0∞) ∂m := by
    rw [lintegral_withDensity_eq_lintegral_mul m
      (show Measurable (fun x => (f x : ℝ≥0∞)) from
        measurable_coe_nnreal_ennreal.comp f.continuous.measurable)
      (show Measurable (fun x => (g x : ℝ≥0∞)) from
        measurable_coe_nnreal_ennreal.comp g.continuous.measurable)]
    simp only [Pi.mul_apply, BoundedContinuousFunction.mul_apply, ENNReal.coe_mul]
  simpa only [densityFinite, FiniteMeasure.toMeasure_mk, hi] using hξ (f * g)

private def sizeTest : Rectangle →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => Real.toNNReal (z.1 : ℝ),
      continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)⟩

private def angleTest : Rectangle →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => Real.toNNReal ((z.2 : ℝ) ^ 2), by fun_prop⟩

private theorem compatible_of_tendsto {μj : ℕ → Measure MarkedPart}
    {ξj νj : ℕ → FiniteMeasure Rectangle} {ξ ν : FiniteMeasure Rectangle}
    (hξ : Tendsto ξj atTop (𝓝 ξ)) (hν : Tendsto νj atTop (𝓝 ν))
    (hξj : ∀ j, (ξj j : Measure Rectangle) = sizeWeighted (μj j))
    (hνj : ∀ j, (νj j : Measure Rectangle) = squaredAngleMeasure (μj j)) :
    (ξ : Measure Rectangle).withDensity angleWeight =
      (ν : Measure Rectangle).withDensity sizeWeight := by
  have heq (m : FiniteMeasure Rectangle) :
      (densityFinite m sizeTest : Measure Rectangle) = (m : Measure Rectangle).withDensity sizeWeight :=
    rfl
  have heq' (m : FiniteMeasure Rectangle) :
      (densityFinite m angleTest : Measure Rectangle) = (m : Measure Rectangle).withDensity angleWeight :=
    rfl
  rw [← heq, ← heq']
  congr 1
  apply tendsto_nhds_unique (tendsto_densityFinite hξ angleTest)
  apply (tendsto_densityFinite hν sizeTest).congr
  intro j
  apply FiniteMeasure.toMeasure_injective
  rw [heq, heq', hξj, hνj, weightedMeasures_compatible]

private def rectangleToAmbient (z : Rectangle) : ℝ × Angle := ((z.1 : ℝ), z.2)

private theorem continuous_rectangleToAmbient : Continuous rectangleToAmbient :=
  (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

private def cappedInvTest (ε : ℝ) (hε : 0 < ε) : Rectangle →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => Real.toNNReal (max ε (z.1 : ℝ))⁻¹, continuous_real_toNNReal.comp
      ((continuous_const.max (continuous_subtype_val.comp continuous_fst)).inv₀
        (fun z => (hε.trans_le (le_max_left ε (z.1 : ℝ))).ne'))⟩

private theorem ambientStrip_unweight (ξ : FiniteMeasure Rectangle) (ε : ℝ) (hε : 0 < ε) :
    ambientStrip (unweight ξ) ε =
      ((densityFinite (restrictFinite ξ (lowerSize ε)ᶜ) (cappedInvTest ε hε) :
        FiniteMeasure Rectangle).map rectangleToAmbient : Measure (ℝ × Angle)) := by
  have hs := (lowerSize_closed ε).measurableSet.compl
  have hsub : (lowerSize ε)ᶜ ⊆ (lowerSize 0)ᶜ := fun z hz =>
    not_le.mpr (hε.trans (lt_of_not_ge hz))
  have hstrip : markStrip ε = includePositive ⁻¹' (lowerSize ε)ᶜ := by
    ext z
    change ε < (z.1 : ℝ) ↔ ¬ (z.1 : ℝ) ≤ ε
    exact lt_iff_not_ge
  unfold ambientStrip
  rw [hstrip]
  change (((unweight ξ).restrict (includePositive ⁻¹' (lowerSize ε)ᶜ)).map
    (rectangleToAmbient ∘ includePositive)) = _
  rw [FiniteMeasure.toMeasure_map,
    ← Measure.map_map continuous_rectangleToAmbient.measurable measurable_includePositive,
    ← Measure.restrict_map measurable_includePositive hs, unweight_map,
    restrict_withDensity hs, Measure.restrict_restrict_of_subset hsub]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  change (ENNReal.ofReal (z.1 : ℝ))⁻¹ = ENNReal.ofReal (max ε (z.1 : ℝ))⁻¹
  have h : ε < (z.1 : ℝ) := lt_of_not_ge hz
  rw [max_eq_right h.le, ENNReal.ofReal_inv_of_pos (hε.trans h)]

private theorem ambientStrip_tendsto {ξj : ℕ → FiniteMeasure Rectangle} {ξ : FiniteMeasure Rectangle}
    (hξ : Tendsto ξj atTop (𝓝 ξ)) (ε : ℝ) (hε : 0 < ε)
    (hnull : (ξ : Measure Rectangle) {z | (z.1 : ℝ) = ε} = 0) :
    WeakLimit (fun j => ambientStrip (unweight (ξj j)) ε) (ambientStrip (unweight ξ) ε) := by
  have hf : (ξ : Measure Rectangle) (frontier (lowerSize ε)ᶜ) = 0 := by
    rw [frontier_compl]
    apply measure_mono_null _ hnull
    exact (Continuous.frontier_preimage_subset
      (continuous_subtype_val.comp continuous_fst) _).trans
        (preimage_mono (frontier_Iic_subset _))
  have hr := restrict_limit hξ (lowerSize_closed ε).measurableSet.compl hf
  have hm := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_densityFinite hr (cappedInvTest ε hε)) continuous_rectangleToAmbient
  simp_rw [ambientStrip_unweight _ ε hε]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm

private def realSize (z : Rectangle) : ℝ := z.1

private theorem continuous_realSize : Continuous realSize :=
  continuous_subtype_val.comp continuous_fst

private theorem unweight_marginal (ξ : Measure Rectangle)
    (hξ : ξ.map realSize = (volume : Measure ℝ).restrict (Icc 0 1)) :
    (unweight ξ).map Prod.fst = sizeIntensity := by
  let e : NoiseSpec.PartSize → ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioc
  apply he.map_injective
  rw [Measure.map_map he.measurable measurable_fst]
  change ((unweight ξ).map (realSize ∘ includePositive)) = _
  rw [← Measure.map_map continuous_realSize.measurable measurable_includePositive, unweight_map]
  change (((ξ.restrict (lowerSize 0)ᶜ).withDensity
    ((fun x : ℝ => (ENNReal.ofReal x)⁻¹) ∘ realSize)).map realSize) = _
  have hwInv : Measurable (fun x : ℝ => (ENNReal.ofReal x)⁻¹) :=
    measurable_id.ennreal_ofReal.inv
  rw [map_withDensity_comp continuous_realSize.measurable _ hwInv]
  change (((ξ.restrict (lowerSize 0)ᶜ).map realSize).withDensity
    (fun x => (ENNReal.ofReal x)⁻¹)) = _
  have hpre : (lowerSize 0)ᶜ = realSize ⁻¹' Ioi 0 := by
    ext z
    change (¬ (z.1 : ℝ) ≤ 0) ↔ 0 < (z.1 : ℝ)
    exact not_le
  rw [hpre, ← Measure.restrict_map continuous_realSize.measurable measurableSet_Ioi, hξ,
    Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Ioi (0 : ℝ) ∩ Icc 0 1 = Ioc 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.le, h.2⟩⟩
  rw [hinter, sizeIntensity]
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal x⁻¹
  have hw : Measurable w := measurable_id.inv.ennreal_ofReal
  change _ = (((volume : Measure ℝ).comap e).withDensity (w ∘ e)).map e
  rw [map_withDensity_comp he.measurable _ hw, he.map_comap, show range e = Ioc 0 1 from
    Subtype.range_coe]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
  exact (ENNReal.ofReal_inv_of_pos hx.1).symm

private theorem ξ_fiber_null (ξ : Measure Rectangle)
    (hξ : ξ.map realSize = (volume : Measure ℝ).restrict (Icc 0 1)) (ε : ℝ) :
    ξ {z | (z.1 : ℝ) = ε} = 0 := by
  change ξ (realSize ⁻¹' {ε}) = 0
  rw [← Measure.map_apply continuous_realSize.measurable (measurableSet_singleton _), hξ]
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton ε)) bot_le

private theorem ν_positive_fiber_null (ξ ν : Measure Rectangle)
    (hξ : ξ.map realSize = (volume : Measure ℝ).restrict (Icc 0 1))
    (h : ξ.withDensity angleWeight = ν.withDensity sizeWeight) (ε : ℝ) (hε : 0 < ε) :
    ν {z | (z.1 : ℝ) = ε} = 0 := by
  let E : Set Rectangle := realSize ⁻¹' {ε}
  have hm : MeasurableSet E := continuous_realSize.measurable (measurableSet_singleton _)
  have hn : ν.withDensity sizeWeight E = 0 := by
    rw [← h]
    exact withDensity_absolutelyContinuous _ _ (ξ_fiber_null ξ hξ ε)
  rw [withDensity_apply _ hm] at hn
  have heq : (∫⁻ z in E, sizeWeight z ∂ν) = ENNReal.ofReal ε * ν E := by
    trans ∫⁻ _z in E, ENNReal.ofReal ε ∂ν
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      exact congrArg ENNReal.ofReal (show (z.1 : ℝ) = ε from hz)
    · rw [lintegral_const, Measure.restrict_apply_univ]
  rw [heq, mul_eq_zero] at hn
  exact hn.resolve_left (ENNReal.ofReal_pos.mpr hε).ne'

private def referenceSize : FiniteMeasure ℝ :=
  ⟨(volume : Measure ℝ).restrict (Icc 0 1), inferInstance⟩

set_option maxHeartbeats 650000 in
private theorem commonMarkExtraction (μj : ℕ → Measure MarkedPart)
    (ξj : ℕ → FiniteMeasure Rectangle) (hξj : ∀ j, (ξj j : Measure Rectangle) = sizeWeighted (μj j))
    (C D : ℝ≥0) (hC : ∀ j, (ξj j).mass ≤ C)
    (hD : ∀ j, angleEnergy (μj j) ≤ (D : ℝ≥0∞))
    (hsize : Tendsto (fun j => (ξj j).map realSize) atTop (𝓝 referenceSize)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle) (δ : ℕ → ℝ),
      StrictMono φ ∧ HasMarkLimits (fun j => μj (φ j)) μ B γ δ := by
  obtain ⟨ν, γ, ψ, _, hψ, hν, hγ⟩ := weightedMarksRotationSubsequence μj D hD
  obtain ⟨ξ, η, _, hη, hξ⟩ :=
    finiteMeasureSubsequence C (fun j => ξj (ψ j)) (fun j => hC (ψ j))
  let ϕ := ψ ∘ η
  have hϕ : StrictMono ϕ := hψ.comp hη
  let νj (j : ℕ) : FiniteMeasure Rectangle :=
    ⟨squaredAngleMeasure (μj (ϕ j)),
      ⟨by rw [squaredAngleMeasure_univ]; exact (hD _).trans_lt ENNReal.coe_lt_top⟩⟩
  have hν' : Tendsto νj atTop (𝓝 ν) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    exact fun f => (hν f).comp hη.tendsto_atTop
  have hξ' : Tendsto (fun j => ξj (ϕ j)) atTop (𝓝 ξ) := hξ
  have hξsize : (ξ : Measure Rectangle).map realSize = (volume : Measure ℝ).restrict (Icc 0 1) :=
    congrArg FiniteMeasure.toMeasure <| tendsto_nhds_unique
      (FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ' continuous_realSize)
      (hsize.comp hϕ.tendsto_atTop)
  have hc := compatible_of_tendsto hξ' hν' (fun j => hξj (ϕ j)) (fun _ => rfl)
  let μ := unweight (ξ : Measure Rectangle)
  let B : JumpMeasure :=
    (restrictFinite ν (lowerSize 0)).map Prod.snd
  have hB : (B : Measure Angle) = lowerAngleMeasure (ν : Measure Rectangle) 0 := rfl
  have hνeq : (ν : Measure Rectangle) = squaredAngleMeasure μ + (B : Measure Angle).map atZero :=
    identifyWeightedMarkLimit _ _ hc
  have hμ : IsNoiseIntensity μ := by
    refine ⟨unweight_marginal _ hξsize, ?_⟩
    rw [← squaredAngleMeasure_univ]
    have hle : squaredAngleMeasure μ ≤ (ν : Measure Rectangle) := by
      intro E
      rw [hνeq, Measure.add_apply]
      exact le_self_add
    exact (hle univ).trans_lt (measure_lt_top _ _)
  obtain ⟨χ, δ, hχ, hpos, hanti, hδ, hχlim⟩ :=
    lowerMarksSubsequence νj ν hν' (ν_positive_fiber_null _ _ hξsize hc)
  refine ⟨ϕ ∘ χ, μ, B, γ, δ, hϕ.comp hχ, hμ, ?_, ?_, ?_, hpos, hanti, hδ, hχlim⟩
  · intro ε hε
    have hs := ambientStrip_tendsto (hξ'.comp hχ.tendsto_atTop) ε hε (ξ_fiber_null _ hξsize ε)
    have hr (j : ℕ) : unweight (ξj (ϕ (χ j)) : Measure Rectangle) = μj (ϕ (χ j)) := by
      rw [hξj, unweight_sizeWeighted]
    simpa only [Function.comp_def, hr, μ] using hs
  · rw [← hνeq]
    exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hν'.comp hχ.tendsto_atTop)
  · exact (hγ.comp hη.tendsto_atTop).comp hχ.tendsto_atTop

private theorem stepGraph_measurable {K : NoiseSpec.PartSize → Circle}
    (hK : NoiseSpec.IsIntervalStepMark K) :
    Measurable (fun x : NoiseSpec.PartSize => (x, principalAngle (K x))) := by
  have h : Measurable K := by
    have hs := (measurableExtendMark hK).comp
      (measurable_subtype_coe : Measurable ((↑) : NoiseSpec.PartSize → ℝ))
    simpa [Function.comp_def, NoiseSpec.extendMark] using hs
  exact measurable_id.prodMk
    (((Complex.measurable_arg.comp measurable_subtype_coe).subtype_mk).comp h)

private theorem stepSizeWeighted_marginal {K : NoiseSpec.PartSize → Circle}
    (hK : NoiseSpec.IsIntervalStepMark K) :
    (sizeWeighted (stepMarkMeasure K)).map realSize = (referenceSize : Measure ℝ) := by
  let G : NoiseSpec.PartSize → MarkedPart := fun x => (x, principalAngle (K x))
  let v : NoiseSpec.PartSize → ℝ := Subtype.val
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal x
  have hG : Measurable G := stepGraph_measurable hK
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have hw : Measurable w := measurable_id.ennreal_ofReal
  rw [sizeWeighted]
  change ((((stepMarkMeasure K).map includePositive).withDensity
    (w ∘ realSize)).map realSize) = _
  rw [map_withDensity_comp continuous_realSize.measurable _ hw,
    Measure.map_map continuous_realSize.measurable measurable_includePositive]
  change (((sizeIntensity.map G).map (realSize ∘ includePositive)).withDensity w) = _
  rw [Measure.map_map (continuous_realSize.measurable.comp measurable_includePositive) hG]
  change (sizeIntensity.map v).withDensity w = _
  have hsi : (sizeIntensity.map v).withDensity w =
      (volume : Measure ℝ).restrict (Ioc 0 1) := by
    rw [sizeIntensity]
    change ((((volume : Measure ℝ).comap v).withDensity
      ((fun x : ℝ => ENNReal.ofReal x⁻¹) ∘ v)).map v).withDensity w = _
    have hwInv : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) :=
      measurable_id.inv.ennreal_ofReal
    rw [map_withDensity_comp hv.measurable _ hwInv,
      hv.map_comap, show range v = Ioc 0 1 from Subtype.range_coe,
      ← withDensity_mul _ hwInv hw]
    trans ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity 1
    · apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
      change ENNReal.ofReal x⁻¹ * ENNReal.ofReal x = 1
      rw [ENNReal.ofReal_inv_of_pos hx.1,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hx.1).ne' ENNReal.ofReal_ne_top]
    · exact withDensity_one
  rw [hsi]
  change (volume : Measure ℝ).restrict (Ioc 0 1) = volume.restrict (Icc 0 1)
  apply Measure.restrict_congr_set
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({0} : Set ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hzero] with x hx
  apply propext
  exact ⟨fun h => ⟨h.1.le, h.2⟩,
    fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm (show x ≠ 0 from hx)), h.2⟩⟩

theorem stepMarkLimitsSubsequence (K : ℕ → NoiseSpec.PartSize → Circle)
    (hK : ∀ j, NoiseSpec.IsIntervalStepMark (K j))
    (D : ℝ≥0) (hD : ∀ j, stepEnergy (K j) ≤ (D : ℝ≥0∞)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle) (δ : ℕ → ℝ),
      StrictMono φ ∧ HasMarkLimits (fun j => stepMarkMeasure (K (φ j))) μ B γ δ := by
  have hm (j : ℕ) := stepSizeWeighted_marginal (hK j)
  let ξj (j : ℕ) : FiniteMeasure Rectangle := ⟨sizeWeighted (stepMarkMeasure (K j)), ⟨by
    have hh := Measure.map_apply (μ := sizeWeighted (stepMarkMeasure (K j)))
      continuous_realSize.measurable (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
    rw [preimage_univ, hm j] at hh
    rw [← hh]
    exact measure_lt_top _ _⟩⟩
  have heq (j : ℕ) : (ξj j).map realSize = referenceSize := FiniteMeasure.toMeasure_injective (hm j)
  refine commonMarkExtraction (fun j => stepMarkMeasure (K j)) ξj (fun _ => rfl)
    referenceSize.mass D ?_ hD ?_
  · intro j
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass, ← heq j, FiniteMeasure.ennreal_mass,
      FiniteMeasure.toMeasure_map, Measure.map_apply continuous_realSize.measurable MeasurableSet.univ,
      preimage_univ]
  · simpa only [heq] using tendsto_const_nhds

private def primesThrough (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

private theorem primeMarkMeasure_lintegral (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (f : ℝ → Angle → ℝ≥0∞) :
    (∫⁻ z, f (z.1 : ℝ) z.2 ∂primeMarkMeasure N g) =
      ∑ p ∈ primesThrough N, ((p : ℝ≥0∞)⁻¹) * f (primePartSize N p) (principalAngle (g p)) := by
  rw [← Finset.sum_attach (primesThrough N)]
  simp only [primeMarkMeasure, lintegral_finsetSum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac]
  rfl

open Classical in
private theorem primeSizeWeighted_apply (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (E : Set ℝ) (hE : MeasurableSet E) :
    ((sizeWeighted (primeMarkMeasure N g)).map realSize) E =
      ENNReal.ofReal (∑ p ∈ (primesThrough N).filter (fun p => primePartSize N p ∈ E),
        primePartSize N p / (p : ℝ)) := by
  classical
  have he := continuous_realSize.measurable hE
  rw [Measure.map_apply continuous_realSize.measurable hE, sizeWeighted, withDensity_apply _ he,
    Measure.restrict_map measurable_includePositive he,
    lintegral_map measurable_sizeWeight measurable_includePositive,
    ← lintegral_indicator (measurable_includePositive he)]
  have hfun : (includePositive ⁻¹' (realSize ⁻¹' E)).indicator
    (fun z => sizeWeight (includePositive z)) = fun z : MarkedPart => E.indicator ENNReal.ofReal (z.1 : ℝ) := by
    funext z
    simp only [indicator, mem_preimage]
    rfl
  rw [hfun, primeMarkMeasure_lintegral N g (fun x _ => E.indicator ENNReal.ofReal x)]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hN := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    by_cases h : primePartSize N p ∈ E
    · simp only [indicator_of_mem h, h, ite_true]
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hpr.pos), ENNReal.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
    · simp [h, indicator_of_notMem]
  · intro p hp
    have hp' : p ∈ primesThrough N := (Finset.mem_filter.mp hp).1
    have hpr := (Finset.mem_filter.mp hp').2
    have hN := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp').1)
    exact div_nonneg (div_nonneg hpr.log_pos.le
      (Real.log_pos (by exact_mod_cast hpr.one_lt.trans_le hN)).le) (Nat.cast_nonneg _)

private theorem primeBand_energy (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ ε : ℝ) :
    squaredAngleMeasure (primeMarkMeasure N g) (lowerSize ε \ lowerSize δ) =
      ENNReal.ofReal (∑ p ∈ primeBand N δ ε, (principalAngle (g p) : ℝ) ^ 2 / (p : ℝ)) := by
  classical
  let E := lowerSize ε \ lowerSize δ
  have he : MeasurableSet E := (lowerSize_closed ε).measurableSet.diff (lowerSize_closed δ).measurableSet
  change squaredAngleMeasure (primeMarkMeasure N g) E = _
  rw [squaredAngleMeasure, Measure.map_apply measurable_includePositive he,
    withDensity_apply _ (measurable_includePositive he),
    ← lintegral_indicator (measurable_includePositive he)]
  have hfun : (includePositive ⁻¹' E).indicator
      (fun z => ENNReal.ofReal ((z.2 : ℝ) ^ 2)) =
      fun z : MarkedPart =>
        (Ioc δ ε).indicator (fun _ => ENNReal.ofReal ((z.2 : ℝ) ^ 2)) (z.1 : ℝ) := by
    funext z
    have heq : z ∈ includePositive ⁻¹' E ↔ (z.1 : ℝ) ∈ Ioc δ ε := by
      change ((z.1 : ℝ) ≤ ε ∧ ¬ (z.1 : ℝ) ≤ δ) ↔ _
      simp [and_comm]
    simp [indicator, heq]
  rw [hfun, primeMarkMeasure_lintegral N g
    (fun x θ => (Ioc δ ε).indicator (fun _ => ENNReal.ofReal ((θ : ℝ) ^ 2)) x),
    ENNReal.ofReal_sum_of_nonneg
    (fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg p))]
  have hP : primeBand N δ ε = (primesThrough N).filter
      (fun p => primePartSize N p ∈ Ioc δ ε) := by
    ext p
    simp only [primeBand, largePrimes, primesThrough, Finset.mem_filter, mem_Ioc]
    change ((_ ∧ _ ∧ δ < primePartSize N p) ∧ _) ↔ (_ ∧ _) ∧ _ ∧ _
    tauto
  rw [hP, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  by_cases h : primePartSize N p ∈ Ioc δ ε
  · simp only [indicator_of_mem h, h, ite_true]
    rw [ENNReal.ofReal_div_of_pos hp0, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  · simp [h, indicator_of_notMem]

private theorem squaredAngleMeasure_lowerSize (μ : Measure MarkedPart) (ε : ℝ) :
    squaredAngleMeasure μ (lowerSize ε) = angleEnergy (μ.restrict (markStrip ε)ᶜ) := by
  have hs : includePositive ⁻¹' lowerSize ε = (markStrip ε)ᶜ := by
    ext z
    change (z.1 : ℝ) ≤ ε ↔ ¬ ε < (z.1 : ℝ)
    exact not_lt.symm
  rw [squaredAngleMeasure, Measure.map_apply measurable_includePositive (lowerSize_closed ε).measurableSet,
    withDensity_apply _ (measurable_includePositive (lowerSize_closed ε).measurableSet), hs]
  rfl

private theorem weakLimit_univ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μj : ℕ → Measure X} {μ : Measure X} [∀ j, IsFiniteMeasure (μj j)] [IsFiniteMeasure μ]
    (h : WeakLimit μj μ) : Tendsto (fun j => μj j univ) atTop (𝓝 (μ univ)) := by
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const,
    smul_eq_mul, mul_one, Measure.real] using h (1 : X →ᵇ ℝ)

private theorem sizeIntensity_real_fiber (a : ℝ) :
    sizeIntensity {x | (x : ℝ) = a} = 0 := by
  have hEmbed := MeasurableEmbedding.subtype_coe (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
  apply withDensity_absolutelyContinuous
  rw [hEmbed.comap_apply]
  apply measure_mono_null _ (measure_singleton a)
  rintro y ⟨z, hz, rfl⟩
  exact hz

private theorem markLimit_fiber (μ : Measure MarkedPart) (B : JumpMeasure)
    (hμ : IsNoiseIntensity μ) (ε : ℝ) (hε : 0 < ε) :
    (squaredAngleMeasure μ + (B : Measure Angle).map atZero) {z | (z.1 : ℝ) = ε} = 0 := by
  let E := realSize ⁻¹' {ε}
  have he : MeasurableSet E := continuous_realSize.measurable (measurableSet_singleton ε)
  have hp : includePositive ⁻¹' E = Prod.fst ⁻¹' {x : NoiseSpec.PartSize | (x : ℝ) = ε} := rfl
  have hzero : atZero ⁻¹' E = ∅ := by
    ext x
    change (0 : ℝ) = ε ↔ x ∈ ∅
    simp [hε.ne]
  change (squaredAngleMeasure μ + (B : Measure Angle).map atZero) E = 0
  rw [Measure.add_apply, Measure.map_apply atZero_measurable he, hzero, measure_empty, add_zero,
    squaredAngleMeasure, Measure.map_apply measurable_includePositive he, hp]
  apply withDensity_absolutelyContinuous
  change μ (Prod.fst ⁻¹' (Subtype.val ⁻¹' ({ε} : Set ℝ))) = 0
  rw [← Measure.map_apply measurable_fst (measurable_subtype_coe (measurableSet_singleton ε)), hμ.1]
  exact sizeIntensity_real_fiber ε

set_option maxHeartbeats 550000 in
private theorem middleEnergy_tendsto {μj : ℕ → Measure MarkedPart} {μ : Measure MarkedPart}
    {B : JumpMeasure} {γ : Circle} {δ : ℕ → ℝ}
    (hj : ∀ j, angleEnergy (μj j) < ∞) (h : HasMarkLimits μj μ B γ δ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => squaredAngleMeasure (μj j) (lowerSize ε \ lowerSize (δ j))) atTop
      (𝓝 (angleEnergy (μ.restrict (markStrip ε)ᶜ))) := by
  obtain ⟨hμ, _, hν, _, _, _, hδ, hB⟩ := h
  let (j : ℕ) : IsFiniteMeasure (squaredAngleMeasure (μj j)) :=
    ⟨by rw [squaredAngleMeasure_univ]; exact hj j⟩
  let : IsFiniteMeasure (squaredAngleMeasure μ) :=
    ⟨by rw [squaredAngleMeasure_univ]; exact hμ.2⟩
  let νj (j : ℕ) : FiniteMeasure Rectangle := ⟨squaredAngleMeasure (μj j), inferInstance⟩
  let ν : FiniteMeasure Rectangle :=
    ⟨squaredAngleMeasure μ + (B : Measure Angle).map atZero,
      @MeasureTheory.isFiniteMeasureAdd _ _ _ _ inferInstance
        ((B : Measure Angle).isFiniteMeasure_map atZero)⟩
  have ht : Tendsto νj atTop (𝓝 ν) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hν
  have htε := finiteMeasure_apply_tendsto ht (E := lowerSize ε)
    (measure_mono_null ((Continuous.frontier_preimage_subset continuous_realSize _).trans
      (preimage_mono (frontier_Iic_subset ε))) (markLimit_fiber μ B hμ ε hε))
  have hsmall : Tendsto (fun j => (νj j : Measure Rectangle) (lowerSize (δ j))) atTop
      (𝓝 ((B : Measure Angle) univ)) := by
    let (j : ℕ) : IsFiniteMeasure (lowerAngleMeasure (squaredAngleMeasure (μj j)) (δ j)) :=
      ((squaredAngleMeasure (μj j)).restrict (lowerSize (δ j))).isFiniteMeasure_map Prod.snd
    have hb := weakLimit_univ hB
    change Tendsto (fun j => squaredAngleMeasure (μj j) {z | (z.1 : ℝ) ≤ δ j})
      atTop (𝓝 ((B : Measure Angle) univ))
    simpa only [lowerAngleMeasure, Measure.map_apply measurable_snd MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ] using hb
  have hsum : (ν : Measure Rectangle) (lowerSize ε) =
      angleEnergy (μ.restrict (markStrip ε)ᶜ) + (B : Measure Angle) univ := by
    have hp : atZero ⁻¹' lowerSize ε = univ := by
      ext z
      simp [lowerSize, atZero, hε.le]
    change (squaredAngleMeasure μ + (B : Measure Angle).map atZero) (lowerSize ε) = _
    rw [Measure.add_apply, squaredAngleMeasure_lowerSize,
      Measure.map_apply atZero_measurable (lowerSize_closed ε).measurableSet, hp]
  have hd := ENNReal.Tendsto.sub htε hsmall (Or.inl (measure_ne_top _ _))
  rw [hsum, ENNReal.add_sub_cancel_right (measure_ne_top _ _)] at hd
  refine hd.congr' ?_
  filter_upwards [((tendsto_order.mp hδ).2 _ hε)] with j hj'
  exact (measure_sdiff (fun z hz => hz.trans hj'.le)
    (lowerSize_closed (δ j)).measurableSet.nullMeasurableSet (measure_ne_top _ _)).symm

private def primeSizeFinite (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    FiniteMeasure Rectangle := ⟨sizeWeighted (primeMarkMeasure N g), ⟨by
  have hh := Measure.map_apply (μ := sizeWeighted (primeMarkMeasure N g))
    continuous_realSize.measurable (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
  rw [preimage_univ] at hh
  rw [← hh, primeSizeWeighted_apply N g univ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top⟩⟩

private theorem referenceSize_Iic (t : ℝ) :
    (referenceSize : Measure ℝ) (Iic t) = ENNReal.ofReal (min t 1) := by
  change ((volume : Measure ℝ).restrict (Icc 0 1)) (Iic t) = _
  rw [Measure.restrict_apply measurableSet_Iic, show Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1)
    from by ext z; simp [and_left_comm]]
  simp [Real.volume_Icc]

private theorem primeSize_CDF (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (t : ℝ) :
    Tendsto (fun j => ((primeSizeFinite (N j) (g j)).map realSize : Measure ℝ) (Iic t))
      atTop (𝓝 ((referenceSize : Measure ℝ) (Iic t))) := by
  classical
  have hn : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hj : ∀ᶠ j in atTop, 1 < (N j : ℕ) := hN.eventually (eventually_gt_atTop 1)
  change Tendsto (fun j => ((sizeWeighted (primeMarkMeasure (N j) (g j))).map realSize) (Iic t))
    atTop (𝓝 ((referenceSize : Measure ℝ) (Iic t)))
  simp_rw [primeSizeWeighted_apply _ _ (Iic t) measurableSet_Iic, referenceSize_Iic]
  by_cases ht : 0 < t
  · let a := min t 1
    have ha : 0 < a := lt_min ht zero_lt_one
    have ha₁ : a ≤ 1 := min_le_right _ _
    let W (x : ℝ) := ∑ p ∈ LocalUniformity.primesUpTo x, Real.log (p : ℝ) / (p : ℝ)
    obtain ⟨C, hC, hM⟩ := OrdinaryV89.PrimeCounts.weightedMertens
    have hw : Tendsto (fun j => W ((N j : ℕ) ^ a) / Real.log (N j : ℕ)) atTop (𝓝 a) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have herr := (tendsto_const_nhds (x := C)).mul
        ((Real.tendsto_log_atTop.comp hn).inv_tendsto_atTop)
      simp only [mul_zero] at herr
      refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ herr
      filter_upwards [hj, ((tendsto_rpow_atTop ha).comp hn).eventually
        (eventually_ge_atTop (2 : ℝ))] with j hj' hx
      have hpositive : (0 : ℝ) < (N j : ℕ) := by positivity
      have hlog := Real.log_pos (by exact_mod_cast hj' : (1 : ℝ) < (N j : ℕ))
      have he : W ((N j : ℕ) ^ a) / Real.log (N j : ℕ) - a =
          (W ((N j : ℕ) ^ a) - Real.log ((N j : ℕ) ^ a)) / Real.log (N j : ℕ) := by
        rw [Real.log_rpow hpositive]
        field_simp [hlog.ne']
      rw [Real.dist_eq, he, abs_div, abs_of_pos hlog]
      change _ ≤ C * (Real.log (N j : ℕ))⁻¹
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hM _ hx) hlog.le
    apply (ENNReal.tendsto_ofReal hw).congr'
    filter_upwards [hj] with j hj'
    have hR : (1 : ℝ) < (N j : ℕ) := by exact_mod_cast hj'
    have hlog := Real.log_pos hR
    have hP : (primesThrough (N j : ℕ)).filter (fun p => primePartSize (N j) p ∈ Iic t) =
        LocalUniformity.primesUpTo ((N j : ℕ) ^ a) := by
      ext p
      simp only [primesThrough, LocalUniformity.primesUpTo, Finset.mem_filter,
        Finset.mem_range, Finset.mem_Icc, mem_Iic]
      constructor
      · rintro ⟨⟨hpn, hpr⟩, hpt⟩
        refine ⟨⟨hpr.one_lt.le, Nat.le_floor ?_⟩, hpr⟩
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        apply (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos (zero_lt_one.trans hR) _)).mp
        rw [Real.log_rpow (zero_lt_one.trans hR)]
        have h1 : Real.log (p : ℝ) ≤ Real.log (N j : ℕ) :=
          Real.log_le_log hp0 (by exact_mod_cast Nat.lt_succ_iff.mp hpn)
        have h2 := (div_le_iff₀ hlog).mp hpt
        rcases le_total t 1 with ht1 | h1t
        · simpa only [a, min_eq_left ht1] using h2
        · simpa only [a, min_eq_right h1t, one_mul] using h1
      · rintro ⟨⟨_, hpn⟩, hpr⟩
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hr := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) a)).mp hpn
        have hbound := hr.trans (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR.le ha₁)
        refine ⟨⟨Nat.lt_succ_of_le (by exact_mod_cast hbound), hpr⟩, ?_⟩
        apply (div_le_iff₀ hlog).mpr
        have hh := Real.log_le_log hp0 hr
        rw [Real.log_rpow (zero_lt_one.trans hR)] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (min_le_left t 1) hlog.le)
    apply congrArg ENNReal.ofReal
    dsimp [W]
    rw [Finset.sum_div]
    exact Finset.sum_congr hP.symm (fun p _ => by unfold primePartSize; ring)
  · have hmin : min t 1 ≤ 0 := (min_le_left _ _).trans (le_of_not_gt ht)
    rw [ENNReal.ofReal_eq_zero.mpr hmin]
    apply tendsto_const_nhds.congr'
    filter_upwards [hj] with j hj'
    have hlog : 0 < Real.log (N j : ℕ) := Real.log_pos (by exact_mod_cast hj')
    have hP : (primesThrough (N j : ℕ)).filter (fun p => primePartSize (N j) p ∈ Iic t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, ht'⟩ := Finset.mem_filter.mp hp
      exact (div_pos (Finset.mem_filter.mp hp).2.log_pos hlog).not_ge
        (ht'.trans (le_of_not_gt ht))
    have how := congrArg (fun T : Finset ℕ =>
      ∑ p ∈ T, primePartSize (N j) p / (p : ℝ)) hP
    exact ENNReal.ofReal_zero.symm.trans
      (congrArg ENNReal.ofReal (how.trans Finset.sum_empty)).symm

private theorem primeSizeFinite_mass (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) :
    ((primeSizeFinite N g).map realSize : Measure ℝ) (Iic 1) =
      ((primeSizeFinite N g).mass : ℝ≥0∞) := by
  classical
  rw [FiniteMeasure.ennreal_mass]
  have hh := Measure.map_apply (μ := sizeWeighted (primeMarkMeasure N g))
    continuous_realSize.measurable (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
  rw [preimage_univ] at hh
  change ((sizeWeighted (primeMarkMeasure N g)).map realSize) (Iic 1) =
    sizeWeighted (primeMarkMeasure N g) univ
  rw [← hh, primeSizeWeighted_apply _ _ _ measurableSet_Iic,
    primeSizeWeighted_apply _ _ _ MeasurableSet.univ]
  congr 2
  rw [Finset.filter_true_of_mem]
  · simp
  · intro p hp
    obtain ⟨hpN, hpr⟩ := Finset.mem_filter.mp hp
    have hpN' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpN)
    have hlog := Real.log_pos (by exact_mod_cast hpr.one_lt.trans_le hpN' :
      (1 : ℝ) < (N : ℕ))
    exact (div_le_one hlog).mpr (Real.log_le_log (by exact_mod_cast hpr.pos)
      (by exact_mod_cast hpN'))

private theorem referenceSize_mass : referenceSize.mass = 1 := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  change ((volume : Measure ℝ).restrict (Icc 0 1)) univ = _
  simp [Real.volume_Icc]

set_option maxHeartbeats 550000 in
private theorem primeSize_tendsto (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => (primeSizeFinite (N j) (g j)).map realSize) atTop (𝓝 referenceSize) := by
  let v (j : ℕ) := (primeSizeFinite (N j) (g j)).map realSize
  have hc (t : ℝ) := primeSize_CDF N g hN t
  have hm : Tendsto (fun j => (v j).mass) atTop (𝓝 referenceSize.mass) := by
    apply ENNReal.tendsto_coe.mp
    simp only [FiniteMeasure.ennreal_mass]
    have hmass (j : ℕ) : (v j : Measure ℝ) univ = (v j : Measure ℝ) (Iic 1) := by
      rw [show (v j : Measure ℝ) univ = ((primeSizeFinite (N j) (g j)).mass : ℝ≥0∞) by
        rw [FiniteMeasure.ennreal_mass]
        change ((primeSizeFinite (N j) (g j) : Measure Rectangle).map realSize) univ = _
        rw [Measure.map_apply continuous_realSize.measurable MeasurableSet.univ, preimage_univ]
      ]
      exact (primeSizeFinite_mass (N j) (g j)).symm
    simp_rw [hmass]
    have h1 := hc 1
    rw [referenceSize_Iic, min_self, ENNReal.ofReal_one] at h1
    have hr : (referenceSize : Measure ℝ) univ = 1 := by
      rw [← FiniteMeasure.ennreal_mass, referenceSize_mass, ENNReal.coe_one]
    rwa [hr]
  apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass _ hm
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, a < b ∧ s = Ioc a b}
  have hpi : IsPiSystem S := by
    change IsPiSystem {s | ∃ a b : ℝ, a < b ∧ s = Ioc a b}
    convert isPiSystem_Ioc_mem (univ : Set ℝ) (univ : Set ℝ) using 1
    ext E
    simp [eq_comm]
  apply hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨c, hxc, hcb⟩ := exists_between hab.2
    exact ⟨Ioc a c, ⟨a, c, hab.1.trans hxc, rfl⟩, Ioc_mem_nhds hab.1 hxc,
      fun y hy => hs ⟨hy.1, hy.2.trans_lt hcb⟩⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    have hdiff (m : FiniteMeasure ℝ) :
        (m : Measure ℝ) (Ioc a b) = (m : Measure ℝ) (Iic b) - (m : Measure ℝ) (Iic a) := by
      rw [show Ioc a b = Iic b \ Iic a from by ext x; simp [and_comm]]
      exact measure_sdiff (Iic_subset_Iic.mpr hab.le)
        measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)
    have ht : Tendsto (fun j => v j (Ioc a b)) atTop (𝓝 (referenceSize (Ioc a b))) := by
      apply ENNReal.tendsto_coe.mp
      simp only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hdiff]
      exact ENNReal.Tendsto.sub (hc b) (hc a) (Or.inl (measure_ne_top _ _))
    have hne : referenceSize.mass ≠ 0 := by rw [referenceSize_mass]; exact one_ne_zero
    have hpos : ∀ᶠ j in atTop, 0 < (v j).mass :=
      (tendsto_order.mp hm).1 0 (pos_iff_ne_zero.mpr hne)
    have hinv := (hm.inv₀ hne).mul ht
    rw [← referenceSize.normalize_eq_of_nonzero
      ((FiniteMeasure.mass_nonzero_iff _).mp hne)] at hinv
    exact hinv.congr' (by
      filter_upwards [hpos] with j hj
      exact ((v j).normalize_eq_of_nonzero
        ((FiniteMeasure.mass_nonzero_iff _).mp hj.ne') _).symm)

set_option maxHeartbeats 550000 in
theorem primeMarkExtraction : primeMarkExtractionStatement := by
  intro N g hN _ _ hΔ
  obtain ⟨C, hC⟩ := hΔ
  let D := ((Real.pi / 2) ^ 2 * C).toNNReal
  have hd (j : ℕ) : angleEnergy (primeMarkMeasure (N j) (g j)) ≤ (D : ℝ≥0∞) :=
    (primeAngleEnergy_le (N j) (g j)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hC j) (sq_nonneg _)))
  have hs := primeSize_tendsto N g hN
  have hm (j : ℕ) : ((primeSizeFinite (N j) (g j)).map realSize).mass =
      (primeSizeFinite (N j) (g j)).mass := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass,
      FiniteMeasure.toMeasure_map, Measure.map_apply continuous_realSize.measurable MeasurableSet.univ,
      preimage_univ]
  obtain ⟨A, hA⟩ := hs.mass.bddAbove_range
  obtain ⟨φ, μ, B, γ, δ, hφ, hlim⟩ :=
    commonMarkExtraction (fun j => primeMarkMeasure (N j) (g j))
      (fun j => primeSizeFinite (N j) (g j)) (fun _ => rfl) A D
      (fun j => (hm j).symm.trans_le (hA (mem_range_self j))) hd hs
  refine ⟨φ, μ, B, γ, δ, hφ, hlim, 1, ?_⟩
  intro ε hε hε'
  have hband := middleEnergy_tendsto (fun j => (hd (φ j)).trans_lt ENNReal.coe_lt_top) hlim ε hε
  simp_rw [primeBand_energy] at hband
  have hnr : Tendsto (fun j => ((N (φ j) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)
  have herr : Tendsto (fun j => 12 * Real.pi ^ 2 / √(N (φ j) : ℕ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_const_nhds (x := 12 * Real.pi ^ 2)).mul
        ((Real.tendsto_sqrt_atTop.comp hnr).inv_tendsto_atTop)
  have he := ENNReal.tendsto_ofReal herr
  rw [ENNReal.ofReal_zero] at he
  have hb := hband.add he
  simp only [add_zero] at hb
  rw [ENNReal.coe_one, one_mul, ← hb.limsup_eq]
  apply limsup_le_limsup (Eventually.of_forall (fun j => ?_))
  have he0 : 0 ≤ 12 * Real.pi ^ 2 / √(N (φ j) : ℕ) := by positivity
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg (fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)))
    he0]
  exact ENNReal.ofReal_le_ofReal (primeMiddleMoment_le _ _ _ _ hε'.le)

open ShiftLimits.ListsSpec (LengthSequence)
open ShiftLimits.StickLawSpec (tupleSum)
open ShiftLimits.StickIntensitySpec (simplexIntensity)

private abbrev pdMeasure : Measure LengthSequence := NoiseSpec.poissonDirichletOne
private abbrev lenDensity (x : ℝ) : ℝ≥0∞ := (ENNReal.ofReal x)⁻¹

private theorem measurable_simplexDensity (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => if (∀ i, 0 < x i) ∧ (∑ i, x i) < 1 then
      ∏ i, (ENNReal.ofReal (x i))⁻¹ else 0) := by
  classical
  apply Measurable.ite
  · have h1 : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 < x i} := by
      have hs : {x : Fin n → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin n, {x | 0 < x i} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]
      rw [hs]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    exact h1.inter (measurableSet_lt (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
      measurable_const)
  · exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).ennreal_ofReal.inv
  · exact measurable_const

private theorem pd_first_lintegral (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hzero : ∀ x, x ∉ Ioo (0 : ℝ) 1 → f x = 0) :
    (∫⁻ a, ∑' i : ℕ, f (a i) ∂pdMeasure) = ∫⁻ x, lenDensity x * f x := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let ei : (Fin 1 ↪ ℕ) ≃ ℕ := {
    toFun h := h 0
    invFun n := ⟨fun _ => n, fun _ _ _ => Subsingleton.elim _ _⟩
    left_inv h := by ext i; fin_cases i; rfl
    right_inv _ := rfl }
  have h := poissonDirichletOneFactorialIntensity 1 (by decide)
    (f ∘ e) (hf.comp e.measurable)
  have ht (a : LengthSequence) : tupleSum 1 (fun i => a i) (f ∘ e) = ∑' i, f (a i) :=
    ei.tsum_eq (fun i => f (a i))
  simp_rw [ht] at h
  rw [h, simplexIntensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_simplexDensity 1) (hf.comp e.measurable)]
  have hvol : MeasurePreserving e := volume_preserving_funUnique (Fin 1) ℝ
  rw [hvol.lintegral_map_equiv (fun x => lenDensity x * f x) e]
  apply lintegral_congr
  intro x
  have hx : (∀ i : Fin 1, (0 : ℝ) < x i) ∧ (∑ i, x i) < 1 ↔ x 0 ∈ Ioo (0 : ℝ) 1 := by
    simp [Fin.forall_fin_one]
  by_cases hmem : x 0 ∈ Ioo (0 : ℝ) 1
  · simp [Pi.mul_apply, hx.mpr hmem, hmem.2, e, MeasurableEquiv.funUnique]
  · simp [Pi.mul_apply, hzero (x 0) hmem, e, MeasurableEquiv.funUnique]

private theorem pd_pair_lintegral (f g : ℝ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, x ∉ Ioo (0 : ℝ) (1 / 2) → f x = 0)
    (hg0 : ∀ x, x ∉ Ioo (0 : ℝ) (1 / 2) → g x = 0) :
    (∫⁻ a, tupleSum 2 (fun i => a i) (fun x => f (x 0) * g (x 1)) ∂pdMeasure) =
      (∫⁻ x, lenDensity x * f x) * (∫⁻ x, lenDensity x * g x) := by
  have hf' : Measurable (fun x => lenDensity x * f x) := measurable_id.ennreal_ofReal.inv.mul hf
  have hg' : Measurable (fun x => lenDensity x * g x) := measurable_id.ennreal_ofReal.inv.mul hg
  have hfg : Measurable (fun x : Fin 2 → ℝ => f (x 0) * g (x 1)) :=
    (hf.comp (measurable_pi_apply 0)).mul (hg.comp (measurable_pi_apply 1))
  rw [poissonDirichletOneFactorialIntensity 2 (by decide) _ hfg, simplexIntensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_simplexDensity 2) hfg]
  rw [← lintegral_prod_mul hf'.aemeasurable hg'.aemeasurable]
  have hvol := measurePreserving_finTwoArrow (volume : Measure ℝ)
  rw [hvol.lintegral_map_equiv
    (fun p : ℝ × ℝ => (lenDensity p.1 * f p.1) * (lenDensity p.2 * g p.2))
    MeasurableEquiv.finTwoArrow]
  apply lintegral_congr
  intro x
  change ((if (∀ i : Fin 2, (0 : ℝ) < x i) ∧ (∑ i, x i) < 1 then
      ∏ i, (ENNReal.ofReal (x i))⁻¹ else 0) * (f (x 0) * g (x 1))) =
    (lenDensity (x 0) * f (x 0)) * (lenDensity (x 1) * g (x 1))
  by_cases h0 : x 0 ∈ Ioo (0 : ℝ) (1 / 2)
  · by_cases h1 : x 1 ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [ite_eq_left ⟨Fin.forall_fin_two.mpr ⟨h0.1, h1.1⟩, by
        rw [Fin.sum_univ_two]
        linarith [h0.2, h1.2]⟩, Fin.prod_univ_two]
      ac_rfl
    · simp [hg0 _ h1]
  · simp [hf0 _ h0]

private def pairOffDiagonal : (Fin 2 ↪ ℕ) ≃ {p : ℕ × ℕ // p.1 ≠ p.2} where
  toFun e := ⟨(e 0, e 1), fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)⟩
  invFun p := ⟨![p.val.1, p.val.2], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p.property, Ne.symm p.property]⟩
  left_inv e := by ext i; fin_cases i <;> rfl
  right_inv p := by apply Subtype.ext; rfl

private theorem pd_square_pointwise (f : ℝ → ℝ≥0∞) (a : LengthSequence) :
    (∑' i : ℕ, f (a i)) ^ 2 =
      (∑' i : ℕ, f (a i) ^ 2) +
        tupleSum 2 (fun i => a i) (fun x => f (x 0) * f (x 1)) := by
  classical
  let F : ℕ × ℕ → ℝ≥0∞ := fun p => f (a p.1) * f (a p.2)
  let diag : Set (ℕ × ℕ) := {p | p.1 = p.2}
  let e : ℕ ≃ diag := {
    toFun i := ⟨(i, i), rfl⟩
    invFun p := p.val.1
    left_inv _ := rfl
    right_inv p := Subtype.ext (Prod.ext rfl p.property) }
  have hp : (∑' i : ℕ, f (a i)) ^ 2 = ∑' p, F p := by
    rw [pow_two, ENNReal.tsum_prod']
    simp_rw [F, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_comm
  have hd : (∑' i : ℕ, f (a i) ^ 2) = ∑' p : diag, F p := by
    simpa only [pow_two, F, e, Equiv.coe_fn_mk] using e.tsum_eq (fun p : diag => F p)
  have ho := pairOffDiagonal.tsum_eq (fun p => F p)
  change (∑' h : Fin 2 ↪ ℕ, f (a (h 0)) * f (a (h 1))) =
    (∑' p : ↥diagᶜ, F p) at ho
  rw [hp, tupleSum, ho, hd]
  simp_rw [tsum_subtype, ← ENNReal.tsum_add]
  apply tsum_congr
  intro p
  by_cases hp' : p ∈ diag <;> simp [hp']

private theorem pd_square_lintegral (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hf0 : ∀ x, x ∉ Ioo (0 : ℝ) (1 / 2) → f x = 0) :
    (∫⁻ a, (∑' i : ℕ, f (a i)) ^ 2 ∂pdMeasure) =
      (∫⁻ x, lenDensity x * f x ^ 2) + (∫⁻ x, lenDensity x * f x) ^ 2 := by
  simp_rw [pd_square_pointwise]
  have hm : Measurable fun a : LengthSequence => ∑' i : ℕ, f (a i) ^ 2 :=
    Measurable.tsum fun i => (hf.comp (lp.lipschitzWith_one_eval 1 i).continuous.measurable).pow_const 2
  rw [lintegral_add_left hm, pd_first_lintegral (fun x => f x ^ 2) (hf.pow_const 2),
    pd_pair_lintegral f f hf hf hf0 hf0, pow_two (∫⁻ x, lenDensity x * f x)]
  intro x hx
  rw [hf0 x (fun h => hx ⟨h.1, h.2.trans (by norm_num)⟩), zero_pow (by decide)]

private def pdSum (f : ℝ → ℝ≥0∞) (a : LengthSequence) : ℝ :=
  (∑' i : ℕ, f (a i)).toReal

private def lengthIntegral (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, lenDensity x * f x

private theorem pd_nonnegative_variance (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hzero : ∀ x, x ∉ Ioo (0 : ℝ) (1 / 2) → f x = 0)
    (hf1 : lengthIntegral f ≠ ∞) (hf2 : lengthIntegral (fun x => f x ^ 2) ≠ ∞) :
    let m := (lengthIntegral f).toReal
    Integrable (fun a => (pdSum f a - m) ^ 2) pdMeasure ∧
      (∫ a, (pdSum f a - m) ^ 2 ∂pdMeasure) = (lengthIntegral (fun x => f x ^ 2)).toReal := by
  let m := (lengthIntegral f).toReal
  let S (a : LengthSequence) := ∑' i : ℕ, f (a i)
  have hm : Measurable S := Measurable.tsum fun i =>
    hf.comp (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hfirst : (∫⁻ a, S a ∂pdMeasure) = lengthIntegral f :=
    pd_first_lintegral f hf (fun x hx => hzero x (fun h => hx ⟨h.1, h.2.trans (by norm_num)⟩))
  have hsecond : (∫⁻ a, S a ^ 2 ∂pdMeasure) =
      lengthIntegral (fun x => f x ^ 2) + lengthIntegral f ^ 2 := pd_square_lintegral f hf hzero
  have h1 : (∫⁻ a, S a ∂pdMeasure) ≠ ∞ := hfirst ▸ hf1
  have h2 : (∫⁻ a, S a ^ 2 ∂pdMeasure) ≠ ∞ := by
    rw [hsecond]
    exact ENNReal.add_ne_top.mpr ⟨hf2, ENNReal.pow_ne_top hf1⟩
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable h1
  have hi2 := integrable_toReal_of_lintegral_ne_top (hm.pow_const 2).aemeasurable h2
  simp only [ENNReal.toReal_pow] at hi2
  have hI : (∫ a, (S a).toReal ∂pdMeasure) = m := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm h1), hfirst]
  have hI2 : (∫ a, (S a).toReal ^ 2 ∂pdMeasure) =
      (lengthIntegral (fun x => f x ^ 2)).toReal + m ^ 2 := by
    simp_rw [← ENNReal.toReal_pow]
    rw [integral_toReal (hm.pow_const 2).aemeasurable (ae_lt_top (hm.pow_const 2) h2),
      hsecond, ENNReal.toReal_add hf2 (ENNReal.pow_ne_top hf1), ENNReal.toReal_pow]
  have hidentity (a : LengthSequence) :
      (pdSum f a - m) ^ 2 = (S a).toReal ^ 2 - (2 * m) * (S a).toReal + m ^ 2 := by
    change ((S a).toReal - m) ^ 2 = _
    ring
  change Integrable (fun a => (pdSum f a - m) ^ 2) pdMeasure ∧
    (∫ a, (pdSum f a - m) ^ 2 ∂pdMeasure) = _
  simp_rw [hidentity]
  refine ⟨(hi2.sub (hi.const_mul _)).add (integrable_const _), ?_⟩
  calc
    _ = (∫ a, (S a).toReal ^ 2 - (2 * m) * (S a).toReal ∂pdMeasure) +
        (∫ _ : LengthSequence, m ^ 2 ∂pdMeasure) :=
      integral_add (hi2.sub (hi.const_mul (2 * m))) (integrable_const (m ^ 2))
    _ = ((∫ a, (S a).toReal ^ 2 ∂pdMeasure) -
        (∫ a, (2 * m) * (S a).toReal ∂pdMeasure)) + (∫ _ : LengthSequence, m ^ 2 ∂pdMeasure) :=
      congrArg (fun u : ℝ => u + (∫ _ : LengthSequence, m ^ 2 ∂pdMeasure))
        (integral_sub hi2 (hi.const_mul (2 * m)))
    _ = _ := by
      rw [integral_const_mul, hI, hI2, integral_const]
      simp [measureReal_def]
      ring

private def stepBandMeasure (K : NoiseSpec.PartSize → Circle) (δ ε : ℝ) : Measure MarkedPart :=
  (stepMarkMeasure K).restrict (markStrip δ \ markStrip ε)

private theorem stepBand_lintegral {K : NoiseSpec.PartSize → Circle} (hK : NoiseSpec.IsIntervalStepMark K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ≤ 1) (F : Angle → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z.2 ∂stepBandMeasure K δ ε) =
      lengthIntegral ((Ioc δ ε).indicator
        (fun x => F (principalAngle (NoiseSpec.extendMark K x)))) := by
  let v : NoiseSpec.PartSize → ℝ := Subtype.val
  let G : NoiseSpec.PartSize → MarkedPart := fun x => (x, principalAngle (K x))
  let A : Set ℝ := Ioc δ ε
  let W : ℝ → ℝ≥0∞ := fun x => F (principalAngle (NoiseSpec.extendMark K x))
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe measurableSet_Ioc
  have hW : Measurable W := hF.comp
    (((Complex.measurable_arg.comp measurable_subtype_coe).subtype_mk).comp (measurableExtendMark hK))
  have hG := stepGraph_measurable hK
  have hEA : MeasurableSet A := measurableSet_Ioc
  have heq : G ⁻¹' (markStrip δ \ markStrip ε) = v ⁻¹' A := by
    ext x
    change (δ < (x : ℝ) ∧ ¬ ε < (x : ℝ)) ↔ _
    simp [A, v]
  have hF' : Measurable (fun z : MarkedPart => F z.2) := hF.comp measurable_snd
  have hstrip (a : ℝ) : MeasurableSet (markStrip a) :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioi
  change (∫⁻ z, F z.2 ∂(sizeIntensity.map G).restrict (markStrip δ \ markStrip ε)) = _
  rw [Measure.restrict_map hG ((hstrip δ).diff (hstrip ε)),
    lintegral_map hF' hG, heq]
  have hWv (x : NoiseSpec.PartSize) : F (G x).2 = W (v x) := by
    change F (principalAngle (K x)) = F (principalAngle (NoiseSpec.extendMark K (x : ℝ)))
    rw [NoiseSpec.extendMark, dite_eq_left x.property]
  change (∫⁻ x, F (G x).2 ∂sizeIntensity.restrict (v ⁻¹' A)) = _
  simp_rw [hWv]
  rw [← lintegral_map hW hv.measurable, ← Measure.restrict_map hv.measurable hEA]
  have hvmap : sizeIntensity.map v = ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
      (fun x => ENNReal.ofReal x⁻¹) := by
    unfold sizeIntensity
    change ((volume.comap v).withDensity ((fun x : ℝ => ENNReal.ofReal x⁻¹) ∘ v)).map v = _
    have hw : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := measurable_id.inv.ennreal_ofReal
    rw [map_withDensity_comp hv.measurable _ hw, hv.map_comap,
      show range v = Ioc 0 1 from Subtype.range_coe]
  have ha : A ⊆ Ioc (0 : ℝ) 1 := fun x hx => ⟨hδ.trans hx.1, hx.2.trans hε⟩
  have hw : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := measurable_id.inv.ennreal_ofReal
  rw [hvmap, restrict_withDensity hEA, Measure.restrict_restrict_of_subset ha,
    lintegral_withDensity_eq_lintegral_mul _ hw hW, lengthIntegral]
  have hmul : (fun x => lenDensity x * A.indicator W x) =
      A.indicator (fun x => lenDensity x * W x) := by
    funext x
    by_cases h : x ∈ A <;> simp [h]
  rw [hmul, lintegral_indicator hEA]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hEA] with x hx
  rw [Pi.mul_apply, ENNReal.ofReal_inv_of_pos (hδ.trans hx.1)]

private theorem lengthIntegral_band_ne_top {δ ε : ℝ} (hδ : 0 < δ) (F : ℝ → ℝ≥0∞)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hF : ∀ x, F x ≤ C) :
    lengthIntegral ((Ioc δ ε).indicator F) ≠ ∞ := by
  have hmul : (fun x => lenDensity x * (Ioc δ ε).indicator F x) =
      (Ioc δ ε).indicator (fun x => lenDensity x * F x) := by
    funext x
    by_cases h : x ∈ Ioc δ ε <;> simp [h]
  unfold lengthIntegral
  rw [hmul, lintegral_indicator measurableSet_Ioc]
  refine ne_of_lt ((lintegral_mono_ae ?_).trans_lt
    (show (∫⁻ _ : ℝ in Ioc δ ε, (ENNReal.ofReal δ)⁻¹ * C) < ∞ by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hδ)) hC.lt_top)
        ENNReal.ofReal_lt_top))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hx.1.le)) (hF x)

private def stepBandPart (K : NoiseSpec.PartSize → Circle) (δ ε u : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioc δ ε).indicator (fun x =>
    ENNReal.ofReal (u * (principalAngle (NoiseSpec.extendMark K x) : ℝ)))

private theorem stepBandPart_sq (K : NoiseSpec.PartSize → Circle) (δ ε u x : ℝ) :
    stepBandPart K δ ε u x ^ 2 =
      (Ioc δ ε).indicator (fun x =>
        ENNReal.ofReal (u * (principalAngle (NoiseSpec.extendMark K x) : ℝ)) ^ 2) x := by
  by_cases h : x ∈ Ioc δ ε <;> simp [stepBandPart, h]

private theorem stepBandPart_measure (K : NoiseSpec.PartSize → Circle)
    (hK : NoiseSpec.IsIntervalStepMark K) {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ≤ 1) (u : ℝ) :
    (∫⁻ z, ENNReal.ofReal (u * (z.2 : ℝ)) ∂stepBandMeasure K δ ε) =
      lengthIntegral (stepBandPart K δ ε u) :=
  stepBand_lintegral hK hδ hε (fun θ : Angle => ENNReal.ofReal (u * (θ : ℝ))) (by fun_prop)

private theorem stepBandPart_secondMeasure (K : NoiseSpec.PartSize → Circle)
    (hK : NoiseSpec.IsIntervalStepMark K) {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ≤ 1) (u : ℝ) :
    (∫⁻ z, ENNReal.ofReal (u * (z.2 : ℝ)) ^ 2 ∂stepBandMeasure K δ ε) =
      lengthIntegral (fun x => stepBandPart K δ ε u x ^ 2) := by
  simp_rw [stepBandPart_sq]
  exact stepBand_lintegral hK hδ hε (fun θ : Angle => ENNReal.ofReal (u * (θ : ℝ)) ^ 2) (by fun_prop)

private theorem stepBandPart_sum (K : NoiseSpec.PartSize → Circle) (δ ε : ℝ) (hδ : 0 < δ)
    (a : LengthSequence) :
    (∑ᶠ i : ℕ, if δ < a i ∧ a i ≤ ε then (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)
      else 0) = pdSum (stepBandPart K δ ε 1) a - pdSum (stepBandPart K δ ε (-1)) a := by
  classical
  let s : Set ℕ := {i | δ ≤ ‖a i‖}
  have hs : s.Finite := by
    have h := (lp.memℓp a).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
    simpa [s, not_lt] using
      (eventually_cofinite.mp (h.tendsto_cofinite_zero.eventually_lt_const hδ))
  let T := hs.toFinset
  have hout (i : ℕ) (hi : i ∉ T) : ¬ (δ < a i ∧ a i ≤ ε) := by
    have hnorm : ¬ δ ≤ ‖a i‖ := by simpa [T, s] using hi
    exact fun h => hnorm (h.1.le.trans (le_abs_self _))
  have hout' (u : ℝ) (i : ℕ) (hi : i ∉ T) : stepBandPart K δ ε u (a i) = 0 := by
    rw [stepBandPart, indicator_of_notMem]
    exact hout i hi
  let F (i : ℕ) : ℝ := if δ < a i ∧ a i ≤ ε then
    (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ) else 0
  have hsupp : Function.support F ⊆ (T : Set ℕ) := by
    intro i hi
    by_contra hn
    exact hi (ite_eq_right (hout i hn))
  change (∑ᶠ i, F i) = _
  rw [finsum_eq_finsetSum_of_support_subset F hsupp]
  unfold pdSum
  rw [tsum_eq_sum (hout' 1), tsum_eq_sum (hout' (-1))]
  have ht (u : ℝ) (i : ℕ) : stepBandPart K δ ε u (a i) ≠ ∞ := by
    by_cases h : a i ∈ Ioc δ ε <;> simp [stepBandPart, h]
  rw [ENNReal.toReal_sum (fun i _ => ht 1 i), ENNReal.toReal_sum (fun i _ => ht (-1) i),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : δ < a i ∧ a i ≤ ε
  · simp only [F, stepBandPart, indicator_of_mem (show a i ∈ Ioc δ ε from h),
      ite_eq_left h, one_mul, neg_one_mul, ENNReal.toReal_ofReal']
    exact (max_zero_sub_max_neg_zero_eq_self
      (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)).symm
  · simp [F, stepBandPart, h]

set_option maxHeartbeats 650000 in
private theorem stepMiddleMoment_le (K : NoiseSpec.PartSize → Circle)
    (hK : NoiseSpec.IsIntervalStepMark K) (δ ε : ℝ) (hδ : 0 < δ) (hε : ε < 1 / 4) :
    ENNReal.ofReal (stepMiddleMoment K δ ε) ≤
      2 * angleEnergy (stepBandMeasure K δ ε) := by
  let m := stepBandMeasure K δ ε
  let f := stepBandPart K δ ε 1
  let g := stepBandPart K δ ε (-1)
  have he : ε ≤ 1 := by linarith
  have hx : Measurable (fun x => (principalAngle (NoiseSpec.extendMark K x) : ℝ)) :=
    Complex.measurable_arg.comp (measurable_subtype_coe.comp (measurableExtendMark hK))
  have hf (u : ℝ) : Measurable (stepBandPart K δ ε u) :=
    ((measurable_const.mul hx).ennreal_ofReal).indicator measurableSet_Ioc
  have hzero (u : ℝ) (x : ℝ) (hh : x ∉ Ioo (0 : ℝ) (1 / 2)) : stepBandPart K δ ε u x = 0 :=
    indicator_of_notMem (fun h => hh ⟨hδ.trans h.1, h.2.trans_lt (hε.trans (by norm_num))⟩) _
  have hbound (u : ℝ) (hu : |u| = 1) (x : ℝ) :
      ENNReal.ofReal (u * (principalAngle (NoiseSpec.extendMark K x) : ℝ)) ≤ ENNReal.ofReal Real.pi := by
    apply ENNReal.ofReal_le_ofReal
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hu, one_mul]
    exact abs_principalAngle_le _
  have hfin1 (u : ℝ) (hu : |u| = 1) : lengthIntegral (stepBandPart K δ ε u) ≠ ∞ :=
    lengthIntegral_band_ne_top hδ _ _ ENNReal.ofReal_ne_top (hbound u hu)
  have hfin2 (u : ℝ) (hu : |u| = 1) :
      lengthIntegral (fun x => stepBandPart K δ ε u x ^ 2) ≠ ∞ := by
    simp_rw [stepBandPart_sq]
    exact lengthIntegral_band_ne_top hδ _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (fun x => pow_le_pow_left' (hbound u hu x) 2)
  have hU : m univ ≠ ∞ := by
    have h := stepBand_lintegral hK hδ he (fun _ => 1) measurable_const
    rw [lintegral_const, one_mul] at h
    exact h ▸ lengthIntegral_band_ne_top hδ (fun _ => 1) 1 ENNReal.one_ne_top (fun _ => le_rfl)
  let : IsFiniteMeasure m := ⟨hU.lt_top⟩
  have hI : Integrable (fun z : MarkedPart => (z.2 : ℝ)) m := by
    apply Integrable.of_bound (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable Real.pi
    exact Eventually.of_forall (fun z => abs_le.mpr z.2.property)
  have hcentre : angleCentre m = (lengthIntegral f).toReal - (lengthIntegral g).toReal := by
    unfold angleCentre
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI]
    simpa only [one_mul, neg_one_mul] using congrArg₂ (· - ·)
      (congrArg ENNReal.toReal (stepBandPart_measure K hK hδ he 1))
      (congrArg ENNReal.toReal (stepBandPart_measure K hK hδ he (-1)))
  have henergy : angleEnergy m =
      lengthIntegral (fun x => f x ^ 2) + lengthIntegral (fun x => g x ^ 2) := by
    rw [← stepBandPart_secondMeasure K hK hδ he 1, ← stepBandPart_secondMeasure K hK hδ he (-1),
      ← lintegral_add_left (by fun_prop)]
    apply lintegral_congr
    intro z
    rw [one_mul, neg_one_mul]
    rcases le_total (0 : ℝ) (z.2 : ℝ) with hz | hz
    · simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hz), ENNReal.ofReal_pow hz]
    · simp [ENNReal.ofReal_eq_zero.mpr hz, ← ENNReal.ofReal_pow (neg_nonneg.mpr hz)]
  obtain ⟨hIf, hfvar⟩ := pd_nonnegative_variance f (hf 1) (hzero 1)
    (hfin1 1 (by simp)) (hfin2 1 (by simp))
  obtain ⟨hIg, hgvar⟩ := pd_nonnegative_variance g (hf (-1)) (hzero (-1))
    (hfin1 (-1) (by simp)) (hfin2 (-1) (by simp))
  let U (a : LengthSequence) := pdSum f a - (lengthIntegral f).toReal
  let V (a : LengthSequence) := pdSum g a - (lengthIntegral g).toReal
  have hvar : stepMiddleMoment K δ ε ≤ 2 *
      ((lengthIntegral (fun x => f x ^ 2)).toReal + (lengthIntegral (fun x => g x ^ 2)).toReal) := by
    unfold stepMiddleMoment
    change (∫ a, (_ - angleCentre m) ^ 2 ∂pdMeasure) ≤ _
    simp_rw [stepBandPart_sum K δ ε hδ, hcentre]
    have hle (a : LengthSequence) :
        ((pdSum f a - pdSum g a) - ((lengthIntegral f).toReal - (lengthIntegral g).toReal)) ^ 2
          ≤ (2 : ℝ) * (U a ^ 2 + V a ^ 2) := by
      dsimp [U, V]
      nlinarith [sq_nonneg (pdSum f a - (lengthIntegral f).toReal +
        (pdSum g a - (lengthIntegral g).toReal))]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun a => sq_nonneg _)
      ((hIf.add hIg).const_mul 2) (Eventually.of_forall hle)).trans_eq ?_
    have hadd : (∫ a, U a ^ 2 + V a ^ 2 ∂pdMeasure) =
        (∫ a, U a ^ 2 ∂pdMeasure) + (∫ a, V a ^ 2 ∂pdMeasure) := integral_add hIf hIg
    exact (integral_const_mul 2 (fun a => U a ^ 2 + V a ^ 2)).trans
      (congrArg (fun t : ℝ => 2 * t) (hadd.trans (congrArg₂ (· + ·) hfvar hgvar)))
  have hf2 := hfin2 1 (by simp)
  have hg2 := hfin2 (-1) (by simp)
  rw [henergy]
  refine (ENNReal.ofReal_le_ofReal hvar).trans_eq ?_
  rw [← ENNReal.toReal_add hf2 hg2, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hf2, hg2⟩)]
  norm_num [f, g]

theorem stepMarkExtraction : stepMarkExtractionStatement := by
  intro K hK hD
  obtain ⟨D, hD⟩ := hD
  obtain ⟨φ, μ, B, γ, δ, hφ, hlim⟩ := stepMarkLimitsSubsequence K hK D hD
  refine ⟨φ, μ, B, γ, δ, hφ, hlim, 2, ?_⟩
  intro ε hε hε'
  have hband := middleEnergy_tendsto (fun j => (hD (φ j)).trans_lt ENNReal.coe_lt_top) hlim ε hε
  have hpos := hlim.2.2.2.2.1
  have heq (j : ℕ) : squaredAngleMeasure (stepMarkMeasure (K (φ j))) (lowerSize ε \ lowerSize (δ j)) =
      angleEnergy (stepBandMeasure (K (φ j)) (δ j) ε) := by
    have hs : includePositive ⁻¹' (lowerSize ε \ lowerSize (δ j)) = markStrip (δ j) \ markStrip ε := by
      ext z
      change ((z.1 : ℝ) ≤ ε ∧ ¬ (z.1 : ℝ) ≤ δ j) ↔
        (δ j < (z.1 : ℝ) ∧ ¬ ε < (z.1 : ℝ))
      simp [and_comm, not_le, not_lt]
    have hh := (lowerSize_closed ε).measurableSet.diff (lowerSize_closed (δ j)).measurableSet
    rw [squaredAngleMeasure, Measure.map_apply measurable_includePositive hh,
      withDensity_apply _ (measurable_includePositive hh), hs]
    rfl
  simp_rw [heq] at hband
  have hb : Tendsto (fun j => (2 : ℝ≥0∞) * angleEnergy (stepBandMeasure (K (φ j)) (δ j) ε))
      atTop (𝓝 (2 * angleEnergy (μ.restrict (markStrip ε)ᶜ))) :=
    ENNReal.Tendsto.const_mul hband (Or.inr (by norm_num))
  rw [ENNReal.coe_ofNat, ← hb.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun j =>
    stepMiddleMoment_le _ (hK (φ j)) _ _ (hpos j) hε')

end

end ComplexShiftLimits
