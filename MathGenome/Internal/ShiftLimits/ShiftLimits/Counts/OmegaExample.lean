import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.OmegaExample
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts

import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.Thresholds
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ShiftLimits.Counts.OmegaExample

open MarksSpec OmegaExampleSpec ThresholdsSpec

noncomputable section

private theorem mem_cutoff_primes {N p : ℕ} :
    p ∈ MarksSpec.primesUpTo N ↔ p.Prime ∧ p ≤ N := by
  simp [MarksSpec.primesUpTo, and_comm]

private theorem mertens_difference {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ B : ℝ, Tendsto (fun j => MarksSpec.reciprocalPrimeMass (MarksSpec.primesUpTo (N j)) - logLog (N j))
      atTop (𝓝 B) := by
  obtain ⟨B, C, _, hM⟩ := OrdinaryV89.PrimeCounts.reciprocalMertens
  have hcast : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hbound : ∀ᶠ j in atTop,
      |MarksSpec.reciprocalPrimeMass (MarksSpec.primesUpTo (N j)) - logLog (N j) - B| ≤
        C / Real.log (N j : ℝ) := by
    filter_upwards [hcast.eventually_ge_atTop 2] with j hj
    have hset : MarksSpec.primesUpTo (N j) = LocalUniformity.primesUpTo (N j : ℝ) := by
      ext p
      rw [mem_cutoff_primes, LocalUniformity.mem_primesUpTo]
      norm_cast
    simpa only [logLog, MarksSpec.reciprocalPrimeMass, hset, one_div] using hM (N j : ℝ) hj
  have hz : Tendsto (fun j => C / Real.log (N j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hcast)
  refine ⟨B, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hz

private theorem logLog_atTop {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => logLog (N j)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))

theorem omegaScaling : omegaScalingStatement := by
  intro N hN
  obtain ⟨B, hB⟩ := mertens_difference hN
  have hL := logLog_atTop hN
  have hs : Tendsto (fun j => Real.sqrt (logLog (N j))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hL
  refine ⟨?_, ?_, hB.div_atTop hs⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => by
      unfold MarksSpec.maxPrimeMarkNorm
      positivity) _ (tendsto_inv_atTop_zero.comp hs)
    exact Eventually.of_forall fun j => by
      have hn (p : ℕ) : ‖omegaMarks (N j) p‖ = (Real.sqrt (logLog (N j)))⁻¹ := by
        rw [PiLp.norm_eq_of_L2]
        simp [omegaMarks]
      have hb : ∀ p, ‖omegaMarks (N j) p‖₊ ≤ (‖omegaMarks (N j) 0‖₊) :=
        fun p => by exact_mod_cast (hn p).le.trans (hn 0).ge
      have hsup := Finset.sup_le (s := MarksSpec.primesUpTo (N j)) (f := fun p => ‖omegaMarks (N j) p‖₊)
        (fun p _ => hb p)
      exact (show _ ≤ ‖omegaMarks (N j) 0‖ from hsup).trans (hn 0).le
  · intro i k
    have hr := hB.div_atTop hL
    have ht := hr.const_add (1 : ℝ)
    apply (show Tendsto _ _ (𝓝 (omegaCovariance i k)) from by
      simpa [omegaCovariance] using ht).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with j hj
    have hsq : (Real.sqrt (logLog (N j))) ^ 2 = logLog (N j) := Real.sq_sqrt hj.le
    have h :
        (Real.sqrt (logLog (N j)))⁻¹ * (Real.sqrt (logLog (N j)))⁻¹ =
          (logLog (N j))⁻¹ := by rw [← mul_inv, ← pow_two, hsq]
    change 1 + (MarksSpec.reciprocalPrimeMass (MarksSpec.primesUpTo (N j)) - logLog (N j)) / logLog (N j) =
      ∑ p ∈ MarksSpec.primesUpTo (N j),
        ((Real.sqrt (logLog (N j)))⁻¹ * (Real.sqrt (logLog (N j)))⁻¹) / (p : ℝ)
    simp_rw [h]
    have heq (p : ℕ) : (logLog (N j))⁻¹ / (p : ℝ) = (1 / (p : ℝ)) / logLog (N j) := by
      simp only [div_eq_mul_inv, one_mul]
      exact mul_comm _ _
    simp_rw [heq]
    rw [← Finset.sum_div, ← MarksSpec.reciprocalPrimeMass]
    field_simp
    ring

private theorem center_eq {N : ℕ+} {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    normalizedOmega N n =
      MarksSpec.centeredMarkSum N (omegaMarks N) n 0 +
        (MarksSpec.reciprocalPrimeMass (MarksSpec.primesUpTo N) - logLog N) / Real.sqrt (logLog N) := by
  classical
  have hset : (MarksSpec.primesUpTo (N : ℕ)).filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    rw [Finset.mem_filter, mem_cutoff_primes, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp, _⟩, hdvd⟩ => ⟨hp, hdvd, by omega⟩,
      fun ⟨hp, hdvd, _⟩ => ⟨⟨hp, (Nat.le_of_dvd (by omega) hdvd).trans hnN⟩, hdvd⟩⟩
  have hcount : (∑ p ∈ MarksSpec.primesUpTo (N : ℕ), if p ∣ n then (1 : ℝ) else 0) =
      (MarksSpec.distinctPrimeCount n : ℝ) := by rw [Finset.sum_boole, hset, MarksSpec.distinctPrimeCount]
  unfold normalizedOmega MarksSpec.centeredMarkSum
  change _ = (EuclideanSpace.proj (0 : Fin 1)) (∑ p ∈ MarksSpec.primesUpTo (N : ℕ),
    ((if p ∣ n then (1 : ℝ) else 0) - (1 : ℝ) / p) • omegaMarks N p) + _
  rw [map_sum]
  change _ = (∑ p ∈ MarksSpec.primesUpTo (N : ℕ),
      ((if p ∣ n then (1 : ℝ) else 0) - (1 : ℝ) / p) *
        (Real.sqrt (logLog N))⁻¹) + _
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hcount, ← MarksSpec.reciprocalPrimeMass]
  simp only [div_eq_mul_inv]
  ring

private theorem covariance_eq_one : omegaCovariance = 1 := by
  ext i k
  have : i = k := Subsingleton.elim _ _
  simp [omegaCovariance, Matrix.one_apply, this]

private theorem normal_projection :
    MeasurePreserving (fun v : MarkVector 1 => v 0)
      (MarksSpec.markGaussian omegaCovariance : Measure (MarkVector 1)) (gaussianReal 0 1) := by
  have hpos : omegaCovariance.PosSemidef :=
    covariance_eq_one ▸ Matrix.PosSemidef.one
  simpa [omegaCovariance, MarksSpec.markGaussian] using
    (measurePreserving_eval_multivariateGaussian (μ := (0 : MarkVector 1)) hpos (i := 0))

private theorem continuous_normal_cdf : Continuous (cdf (gaussianReal 0 1)) := by
  let f := cdf (gaussianReal 0 1)
  let : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hn : f.measure {x} = 0 := by
    rw [measure_cdf]
    simp
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hn
  apply f.mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [f.rightLim_eq]
  exact le_antisymm (f.mono.leftLim_le le_rfl) (sub_nonpos.mp hn)

private def markEvent {H K : Finset ℤ} (x : K → ℝ)
    (h : (H ∪ K : Finset ℤ)) : Set (MarkVector 1) :=
  if hk : (h : ℤ) ∈ K then (fun v : MarkVector 1 => v 0) ⁻¹' Set.Iic (x ⟨h, hk⟩)
  else Set.univ

private def cutoffExponent (H K : Finset ℤ) (h : (H ∪ K : Finset ℤ)) : ℝ :=
  if (h : ℤ) ∈ H then 1 / 2 else 1

private theorem markEvent_continuity {H K : Finset ℤ} (x : K → ℝ)
    (h : (H ∪ K : Finset ℤ)) :
    MeasurableSet (markEvent x h) ∧
      (MarksSpec.markGaussian omegaCovariance : Measure (MarkVector 1)) (frontier (markEvent x h)) = 0 := by
  let : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  by_cases hk : (h : ℤ) ∈ K
  · rw [markEvent, dite_eq_left hk]
    refine ⟨normal_projection.measurable measurableSet_Iic, ?_⟩
    have hc : Continuous (fun v : MarkVector 1 => v 0) := by fun_prop
    apply measure_mono_null (hc.frontier_preimage_subset _)
    rw [frontier_Iic, normal_projection.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    simp
  · simp [markEvent, hk]

private theorem threshold_omega_limit (H K : Finset ℤ) (x : K → ℝ) :
    thresholdLimit omegaCovariance (H ∪ K) (cutoffExponent H K) (markEvent x) = omegaLimit H K x := by
  classical
  let A (h : ℤ) := if h ∈ H then 1 - Real.log 2 else (1 : ℝ)
  let F (h : ℤ) := if hk : h ∈ K then cdf (gaussianReal 0 1) (x ⟨h, hk⟩) else 1
  have hA (h : (H ∪ K : Finset ℤ)) : 1 + Real.log (cutoffExponent H K h) = A h := by
    by_cases hh : (h : ℤ) ∈ H <;>
      simp [cutoffExponent, A, hh, sub_eq_add_neg]
  have hF (h : (H ∪ K : Finset ℤ)) :
      (MarksSpec.markGaussian omegaCovariance : Measure (MarkVector 1)).real (markEvent x h) = F h := by
    by_cases hk : (h : ℤ) ∈ K
    · rw [markEvent, dite_eq_left hk, measureReal_def,
        normal_projection.measure_preimage measurableSet_Iic.nullMeasurableSet]
      simp [F, hk, cdf_eq_real, measureReal_def]
    · simp [markEvent, F, hk]
  simp only [thresholdLimit, hA, hF, Finset.prod_mul_distrib]
  rw [Finset.prod_coe_sort, Finset.prod_coe_sort,
    ← Finset.prod_subset Finset.subset_union_left (f := A) (fun h _ hh => by simp [A, hh]),
    ← Finset.prod_subset Finset.subset_union_right (f := F) (fun h _ hh => by simp [F, hh])]
  have ha : ∏ h ∈ H, A h = (1 - Real.log 2) ^ H.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (by simp +contextual [A])
  rw [ha, ← Finset.prod_coe_sort K F]
  simp [F, omegaLimit]

private theorem largest_le_cutoff {N : ℕ+} {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    (MarksSpec.largestPrimeFactor n : ℝ) ≤ (N : ℝ) := by
  have hb : MarksSpec.largestPrimeFactor n ≤ (N : ℕ) := by
    refine max_le N.property (Finset.sup_le ?_)
    intro p hp
    exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnN
  exact_mod_cast hb

private def omegaCenteredEvent (N : ℕ+) (H K : Finset ℤ) (x : K → ℝ)
    (outside : ℤ → ℤ → Prop) : Set ℕ :=
  {n | ∀ h : (H ∪ K : Finset ℤ), let m := (n : ℤ) + h
    if 1 ≤ m ∧ m ≤ ((N : ℕ) : ℤ) then
      ((h : ℤ) ∈ H → (MarksSpec.largestPrimeFactor m.toNat : ℝ) ≤ Real.sqrt (N : ℝ)) ∧
      (∀ hk : (h : ℤ) ∈ K, MarksSpec.centeredMarkSum N (omegaMarks N) m.toNat 0 ≤ x ⟨h, hk⟩)
    else outside h m}

private theorem threshold_event_eq (N : ℕ+) (H K : Finset ℤ) (x : K → ℝ)
    (outside : ℤ → ℤ → Prop) :
    thresholdEvent N (omegaMarks N) (H ∪ K) (markEvent x)
      (fun h n => (MarksSpec.largestPrimeFactor n : ℝ) ≤ (N : ℝ) ^ cutoffExponent H K h) outside =
      omegaCenteredEvent N H K x outside := by
  ext n
  simp only [thresholdEvent, omegaCenteredEvent, Set.mem_ofPred_eq]
  apply forall_congr'
  intro h
  split_ifs with hm
  · have hn : 1 ≤ ((n : ℤ) + h).toNat := by omega
    have hnN : ((n : ℤ) + h).toNat ≤ (N : ℕ) := by omega
    have hcap := largest_le_cutoff hn hnN
    apply and_congr
    · by_cases hh : (h : ℤ) ∈ H
      · rw [cutoffExponent, ite_eq_left hh, ← Real.sqrt_eq_rpow]
        simp [hh]
      · simp [cutoffExponent, hh, hcap]
    · by_cases hk : (h : ℤ) ∈ K <;> simp [markEvent, hk]
  · rfl

private theorem recenter_bounds (N : ℕ+) (H K : Finset ℤ) (x : K → ℝ)
    (outside : ℤ → ℤ → Prop) (ε : ℝ)
    (hε : |(MarksSpec.reciprocalPrimeMass (MarksSpec.primesUpTo N) - logLog N) /
      Real.sqrt (logLog N)| ≤ ε) :
    omegaCenteredEvent N H K (fun h => x h - ε) outside ⊆ omegaEvent N H K x outside ∧
      omegaEvent N H K x outside ⊆ omegaCenteredEvent N H K (fun h => x h + ε) outside := by
  rcases abs_le.mp hε with ⟨hl, hu⟩
  constructor
  · intro n hn h
    specialize hn h
    dsimp only [omegaCenteredEvent, omegaEvent, Set.mem_ofPred_eq] at hn ⊢
    split_ifs at hn ⊢ with hm
    · refine ⟨hn.1, fun hk => ?_⟩
      rw [center_eq (by omega) (by omega)]
      have hx := hn.2 hk
      linarith
    · exact hn
  · intro n hn h
    specialize hn h
    dsimp only [omegaCenteredEvent, omegaEvent, Set.mem_ofPred_eq] at hn ⊢
    split_ifs at hn ⊢ with hm
    · refine ⟨hn.1, fun hk => ?_⟩
      have hx := hn.2 hk
      rw [center_eq (by omega) (by omega)] at hx
      linarith
    · exact hn

/-- The joint limit for the largest prime factor and the normalized distinct prime count. -/
theorem omegaExample : omegaExampleStatement := by
  intro N hN H K x outside
  obtain ⟨hmax, hmoment, hcenter⟩ := omegaScaling N hN
  let M : MarkData N 1 := ⟨fun j => omegaMarks (N j), omegaCovariance, hN, hmax, hmoment⟩
  let U (j : ℕ) : Measure ℕ := ProcessSpec.uniformPrefix (N j)
  let Q (y : K → ℝ) (j : ℕ) := (U j).real (omegaCenteredEvent (N j) H K y (outside j))
  have hQ (y : K → ℝ) : Tendsto (Q y) atTop (𝓝 (omegaLimit H K y)) := by
    have ht := Thresholds.cutoffThreshold M (H ∪ K) (cutoffExponent H K) (markEvent y) outside
      (fun h => by unfold cutoffExponent; split <;> norm_num) (markEvent_continuity y)
    change Tendsto (fun j => (U j).real
      (thresholdEvent (N j) (omegaMarks (N j)) (H ∪ K) (markEvent y)
        (fun h n => (MarksSpec.largestPrimeFactor n : ℝ) ≤ (N j : ℝ) ^ cutoffExponent H K h) (outside j)))
      atTop (𝓝 (thresholdLimit omegaCovariance (H ∪ K) (cutoffExponent H K) (markEvent y))) at ht
    simp_rw [threshold_event_eq, threshold_omega_limit] at ht
    exact ht
  have hb (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, Q (fun h => x h - ε) j ≤ (U j).real (omegaEvent (N j) H K x (outside j)) ∧
        (U j).real (omegaEvent (N j) H K x (outside j)) ≤ Q (fun h => x h + ε) j := by
    filter_upwards [hcenter.abs.eventually_lt_const (show |(0 : ℝ)| < ε by simpa)] with j hj
    obtain ⟨hlo, hhi⟩ := recenter_bounds (N j) H K x (outside j) ε hj.le
    have : IsProbabilityMeasure (U j) := inferInstanceAs
      (IsProbabilityMeasure ((ProcessSpec.uniformPrefix (N j)) : Measure ℕ))
    exact ⟨measureReal_mono hlo, measureReal_mono hhi⟩
  have hc (f : K → ℝ → ℝ) (hf : ∀ h, Continuous (f h)) :
      Continuous (fun ε => omegaLimit H K (fun h => f h ε)) := by
    exact continuous_const.mul (continuous_finsetProd _ fun h _ => continuous_normal_cdf.comp (hf h))
  have hminus : Tendsto (fun ε : ℝ => omegaLimit H K (fun h => x h - ε)) (𝓝[>] 0)
      (𝓝 (omegaLimit H K x)) := by
    have ht := (hc (fun h ε => x h - ε) (fun _ => by fun_prop)).continuousAt (x := 0)
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  have hplus : Tendsto (fun ε : ℝ => omegaLimit H K (fun h => x h + ε)) (𝓝[>] 0)
      (𝓝 (omegaLimit H K x)) := by
    have ht := (hc (fun h ε => x h + ε) (fun _ => by fun_prop)).continuousAt (x := 0)
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨ε, hε, haε⟩ := (eventually_mem_nhdsWithin.and (hminus.eventually_const_lt ha)).exists
    filter_upwards [(hQ _).eventually_const_lt haε, hb ε hε] with j hj hbj
    exact hj.trans_le hbj.1
  · intro b hb'
    obtain ⟨ε, hε, hbε⟩ := (eventually_mem_nhdsWithin.and (hplus.eventually_lt_const hb')).exists
    filter_upwards [(hQ _).eventually_lt_const hbε, hb ε hε] with j hj hbj
    exact hbj.2.trans_lt hj

end

end ShiftLimits.Counts.OmegaExample
