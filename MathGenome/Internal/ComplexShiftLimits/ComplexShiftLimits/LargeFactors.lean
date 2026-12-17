import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LargeFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionCounts
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators BoundedContinuousFunction
open ShiftLimits.ListsSpec ShiftLimits.BinLawsSpec ShiftLimits.BinIntensitySpec

namespace ComplexShiftLimits.LargeFactors

open LargeFactorsSpec
open ShiftLimits (Phase)
open ComplexShiftLimits.ShiftSpec (uniformPrefix)

noncomputable section

abbrev distinctFactorLengths := LargeFactorsSpec.distinctFactorLengths
abbrev factorLengths := LargeFactorsSpec.factorLengths
abbrev closedFactorLengths := LargeFactorsSpec.closedFactorLengths
abbrev siteLaw := @LargeFactorsSpec.siteLaw
abbrev stepPhase := LargeFactorsSpec.stepPhase

open private uniformPrefix_real_apply uniformPrefix_bad_zero BadSite Repeated
  stickBinCounts_prime goodList_primeFactorLengthsAt ae_goodList GoodList GoodList.entry_le_one
  above_of_antitone
  factorPiece factorPiece_of_lt factorPiece_of_ge factorPiece_nonneg factorPiece_memℓp
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists
open private mem_largePrimes prefix_multiples piece_le_of_le
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity
open private integral_uniformPrefix_eq_sum
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
open private measurable_stickBinCounts
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws

private theorem cutoff_tendsto : Tendsto (fun N : ℕ+ => (N : ℕ)) atTop atTop :=
  tendsto_atTop.mpr fun k => eventually_ge_atTop (⟨k + 1, by omega⟩ : ℕ+) |>.mono
    fun N h => (Nat.le_succ k).trans h

private theorem cutoff_error (C : ℝ) :
    Tendsto (fun N : ℕ+ => C / (N : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp cutoff_tendsto)

private theorem integral_prefix (N : ℕ+) (f : ℕ → ℝ) :
    (∫ n, f n ∂(uniformPrefix N : Measure ℕ)) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ), f n) / (N : ℝ) := by
  rw [integral_uniformPrefix_eq_sum, show Finset.Icc 1 (N : ℕ) = Finset.Ico 1 ((N : ℕ) + 1)
    by ext n; simp, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm]

private theorem signedMean_real (N : ℕ+) (f : ℤ → ℝ) (h : ℤ) :
    ShiftLimits.ShiftEndpointSpec.signedMean N (fun m => (f (m + h) : ℂ)) =
      Complex.ofReal (∫ n, f ((n : ℤ) + h) ∂(uniformPrefix N : Measure ℕ)) := by
  rw [integral_prefix]
  simp [ShiftLimits.ShiftEndpointSpec.signedMean, Phase.mean, Complex.ofReal_div]

private theorem integral_translate_bound (N : ℕ+) (f : ℤ → ℝ) (M : ℝ) (h : ℤ)
    (hf : ∀ m, |f m| ≤ M) :
    |(∫ n, f ((n : ℤ) + h) ∂(uniformPrefix N : Measure ℕ)) -
      (∫ n, f (n : ℤ) ∂(uniformPrefix N : Measure ℕ))| ≤
      2 * (h.natAbs : ℝ) * M / (N : ℝ) := by
  have hb := ShiftLimits.ShiftEndpoints.norm_signedMean_translate_sub_le (N : ℕ)
    (fun m => (f m : ℂ)) M h (fun m => by simpa using hf m)
  change ‖ShiftLimits.ShiftEndpointSpec.signedMean N _ - ShiftLimits.ShiftEndpointSpec.signedMean N _‖ ≤ _ at hb
  rw [signedMean_real, ← show ShiftLimits.ShiftEndpointSpec.signedMean N (fun m => (f (m + 0) : ℂ)) =
    ShiftLimits.ShiftEndpointSpec.signedMean N (fun m => (f m : ℂ)) by simp, signedMean_real] at hb
  simpa only [add_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hb

private theorem eventIntegral (N : ℕ+) (P : ℕ → Prop) [DecidablePred P] :
    (∫ n, if P n then (1 : ℝ) else 0 ∂(uniformPrefix N : Measure ℕ)) =
      (uniformPrefix N : Measure ℕ).real {n | P n} := by
  rw [integral_prefix, uniformPrefix_real_apply, Finset.natCast_card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : P n <;> simp [hn]

private theorem event_translate_bound (N : ℕ+) (P : ℤ → Prop) (h : ℤ) :
    |(uniformPrefix N : Measure ℕ).real {n | P ((n : ℤ) + h)} -
      (uniformPrefix N : Measure ℕ).real {n | P (n : ℤ)}| ≤
      2 * (h.natAbs : ℝ) / (N : ℝ) := by
  classical
  simpa only [eventIntegral, mul_one] using
    integral_translate_bound N (fun m => if P m then 1 else 0) 1 h
      (fun m => by split <;> simp)

private theorem tendsto_siteLaw_shift {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] {F : ℕ+ → ℤ → E} {ν : ProbabilityMeasure E}
    (h₀ : Tendsto (fun N => siteLaw F N 0) atTop (𝓝 ν)) (h : ℤ) :
    Tendsto (fun N => siteLaw F N h) atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hmap (N : ℕ+) (k : ℤ) :
      (∫ x, f x ∂(siteLaw F N k : Measure E)) =
        ∫ n, f (F N ((n : ℤ) + k)) ∂(uniformPrefix N : Measure ℕ) := by
    rw [siteLaw, LargeFactorsSpec.siteLaw, ProbabilityMeasure.toMeasure_map,
      integral_map Measurable.of_discrete.aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h₀ f
  simp only [hmap, add_zero] at ht ⊢
  have hd : Tendsto (fun N =>
      (∫ n, f (F N ((n : ℤ) + h)) ∂(uniformPrefix N : Measure ℕ)) -
      (∫ n, f (F N (n : ℤ)) ∂(uniformPrefix N : Measure ℕ))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun N => by
      simpa only [Real.norm_eq_abs] using integral_translate_bound N (fun m => f (F N m))
        ‖f‖ h (fun m => by simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm (F N m)))
      (cutoff_error _)
  simpa only [sub_add_cancel, zero_add] using hd.add ht

private theorem distinctInput_memℓp (N n : ℕ) :
    Memℓp (fun p => if p ∈ n.primeFactors then piece N p else 0) 1 := by
  apply memℓp_gen
  exact summable_of_ne_finset_zero (s := n.primeFactors) fun p hp => by simp [hp]

private theorem distinctInput_nonneg (N n p : ℕ) :
    0 ≤ (if p ∈ n.primeFactors then piece N p else 0) := by
  split
  · rename_i hp
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  · exact le_rfl

private theorem distinct_ranked (N n : ℕ) (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N) :
    PartitionCountsSpec.RankedPartition (distinctFactorLengths N n) := by
  change PartitionCountsSpec.RankedPartition
    (rankedLengths fun p => if p ∈ n.primeFactors then piece N p else 0)
  refine ⟨ShiftLimits.rankedLengths_nonneg (distinctInput_memℓp N n) (distinctInput_nonneg N n),
    ShiftLimits.rankedLengths_antitone (distinctInput_memℓp N n) (distinctInput_nonneg N n), ?_⟩
  rw [ShiftLimits.tsum_rankedLengths (distinctInput_memℓp N n) (distinctInput_nonneg N n),
    tsum_eq_sum (s := n.primeFactors) (fun p hp => ite_eq_right (by simpa using hp))]
  simp only [Finset.sum_ite_mem, Finset.inter_self, piece, ← Finset.sum_div]
  rw [← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero), ← Nat.cast_prod]
  let Q := ∏ p ∈ n.primeFactors, p
  have hQ : 0 < Q := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn
  exact (piece_le_of_le hN hQ
    ((Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans hnN))

private theorem distinct_counts {r : ℕ} {B : Fin r → Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hB : IsBinning δ B) (N n : ℕ) :
    stickBinCounts B (distinctFactorLengths N n) = primeBinCounts B N n := by
  classical
  funext j
  let a : ℕ → ℝ := fun p => if p ∈ n.primeFactors then piece N p else 0
  let R := rankedLengths a
  obtain ⟨e, he⟩ := ShiftLimits.rankedLengths_positive_equiv (a := a)
    (distinctInput_memℓp N n) (distinctInput_nonneg N n)
  have hp {y : ℝ} (hy : y ∈ B j) : 0 < y := hδ.trans (hB.1 j hy).1
  have hiff (i : {i : ℕ // 0 < R i}) : R i ∈ B j ↔ a (e i) ∈ B j := by rw [← he i]
  let e' : {i : {i : ℕ // 0 < R i} // R i ∈ B j} ≃
      {i : {i : ℕ // 0 < a i} // a i ∈ B j} := e.subtypeEquiv hiff
  let f (b : ℕ → ℝ) : {i : ℕ // b i ∈ B j} ≃ {i : {i : ℕ // 0 < b i} // b i ∈ B j} :=
    ⟨fun i => ⟨⟨i, hp i.property⟩, i.property⟩, fun i => ⟨i.1, i.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc := Nat.card_congr ((f R).trans (e'.trans (f a).symm))
  change Nat.card ↥{i | R i ∈ B j} = Nat.card ↥{i | a i ∈ B j} at hc
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  change {i | R i ∈ B j}.ncard = _
  rw [hc]
  have hs : {i | a i ∈ B j} =
      ((n.primeFactors.filter (fun p => piece N p ∈ B j) : Finset ℕ) : Set ℕ) := by
    ext p
    by_cases h : p ∈ n.primeFactors
    · simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, a, h, true_and, ite_true]
    · simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, a, h, false_and, ite_false,
        show 0 ∉ B j from fun h0 => (lt_irrefl _ (hp h0))]
  rw [hs, Set.ncard_coe_finset]
  rfl

private theorem event_diff_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {A B D : Set α} (hAB : A ⊆ B ∪ D) (hBA : B ⊆ A ∪ D) :
    |μ.real A - μ.real B| ≤ μ.real D := by
  have h₁ := (measureReal_mono (μ := μ) hAB).trans (measureReal_union_le B D)
  have h₂ := (measureReal_mono (μ := μ) hBA).trans (measureReal_union_le A D)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem site_pointMass {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (F : ℕ+ → ℤ → E) (N : ℕ+) (h : ℤ) (x : E) :
    (siteLaw F N h : Measure E).real {x} =
      (uniformPrefix N : Measure ℕ).real {n | F N ((n : ℤ) + h) = x} := by
  rw [measureReal_def, siteLaw, LargeFactorsSpec.siteLaw,
    ProbabilityMeasure.map_apply' _ Measurable.of_discrete.aemeasurable (measurableSet_singleton x)]
  rfl

private theorem prefix_factorCounts_bound {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hδ : 0 < δ) (hB : IsBinning δ B) (b : Bool) (N : ℕ+) (x : Fin r → ℕ) :
    |(siteLaw (fun M m => stickBinCounts B (factorLengths b M m.toNat)) N 0 :
        Measure (Fin r → ℕ)).real {x} - primePointMass B x N| ≤
      repeatedLargePrimeProbability δ N := by
  classical
  rw [site_pointMass, ← uniformPrefix_bad_zero]
  have hp : primePointMass B x N = (uniformPrefix N : Measure ℕ).real
      {n | primeBinCounts B N n = x} := by rw [uniformPrefix_real_apply]; simp only [primePointMass, Set.mem_ofPred_eq]
  rw [hp]
  apply event_diff_le
  all_goals
    intro n hn
    by_cases hb : BadSite δ N (n : ℤ)
    · exact Or.inr hb
    have hw : 1 ≤ (n : ℤ) ∧ (n : ℤ) ≤ (N : ℕ) := by
      by_contra hc
      exact hb (Or.inl hc)
    have hn₀ : 0 < n := by omega
    have hnN : n ≤ (N : ℕ) := by omega
    have hnrep : ¬ Repeated δ N n := fun hr => hb (Or.inr (by simpa using hr))
    have he : stickBinCounts B (factorLengths b N n) = primeBinCounts B N n := by
      cases b
      · exact distinct_counts hδ hB N n
      · exact stickBinCounts_prime hδ hB hn₀ hnN hnrep
    exact Or.inl (by simpa [← he] using hn)

private theorem prefix_factorCounts {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hB : IsBinning δ B) (b : Bool) (x : Fin r → ℕ) :
    Tendsto (fun N : ℕ+ => (siteLaw (fun M m => stickBinCounts B
      (factorLengths b M m.toNat)) N 0 : Measure (Fin r → ℕ)).real {x})
      atTop (𝓝 (stickPointMass B x)) := by
  have hpt := ((ShiftLimits.BinLaws.binLaws δ r B hδ hδ₁ hB).2.2 x).comp cutoff_tendsto
  have hrep := (ShiftLimits.BinIntensity.repeatedLargePrimeProbabilityLimit δ hδ hδ₁).comp
    cutoff_tendsto
  have hd := squeeze_zero (fun N : ℕ+ => abs_nonneg _) (prefix_factorCounts_bound hδ hB b · x) hrep
  rw [← show norm = abs from funext Real.norm_eq_abs, ← tendsto_zero_iff_norm_tendsto_zero] at hd
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hd.add hpt

theorem largeFactorCounts : largeFactorCountsStatement := by
  intro b h δ r B hδ hδ₁ hB x
  have ht := prefix_factorCounts hδ hδ₁ hB b x
  simp only [site_pointMass, add_zero] at ht ⊢
  have hd := squeeze_zero (fun N : ℕ+ => abs_nonneg _) (fun N =>
    event_translate_bound N (fun m => stickBinCounts B (factorLengths b N m.toNat) = x) h)
    (cutoff_error (2 * (h.natAbs : ℝ)))
  rw [← show norm = abs from funext Real.norm_eq_abs, ← tendsto_zero_iff_norm_tendsto_zero] at hd
  simpa only [sub_add_cancel, zero_add] using hd.add ht

private def baseLaw (b : Bool) (N : ℕ+) : ProbabilityMeasure LengthSequence :=
  siteLaw (fun M m => factorLengths b M m.toNat) N 0

private theorem prefix_ae (N : ℕ+) :
    ∀ᵐ n ∂(uniformPrefix N : Measure ℕ), n ∈ Icc 1 (N : ℕ) :=
  ProbabilityTheory.ae_cond_mem measurableSet_Icc

private theorem baseLaw_ranked (b : Bool) (N : ℕ+) :
    ∀ᵐ a ∂(baseLaw b N : Measure LengthSequence), PartitionCountsSpec.RankedPartition a := by
  have hmeas (i : ℕ) : Measurable (fun a : LengthSequence => a i) :=
    (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hS : MeasurableSet {a | PartitionCountsSpec.RankedPartition a} := by
    change MeasurableSet ({a : LengthSequence | ∀ i, 0 ≤ a i} ∩
      ({a : LengthSequence | ∀ i j : ℕ, i ≤ j → a j ≤ a i} ∩ {a | (∑' i, a i) ≤ 1}))
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter (fun i => measurableSet_le measurable_const (hmeas i))
    · simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter (fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun (_ : i ≤ j) => measurableSet_le (hmeas j) (hmeas i))
    · exact measurableSet_le (Measurable.tsum hmeas) measurable_const
  change ∀ᵐ a ∂(((uniformPrefix N).map (fun n : ℕ => factorLengths b N n) :
    ProbabilityMeasure LengthSequence) : Measure LengthSequence), _
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff Measurable.of_discrete.aemeasurable hS]
  filter_upwards [prefix_ae N] with n hn
  obtain ⟨hn₀, hnN⟩ := hn
  by_cases hN : 1 < (N : ℕ)
  · cases b
    · exact distinct_ranked N n hN hn₀ hnN
    · exact goodList_primeFactorLengthsAt hN hn₀ hnN
  · have he : n = 1 := by omega
    subst n
    have hz₀ : rankedLengths (fun _ : ℕ => (0 : ℝ)) = 0 := by
      apply lp.ext
      funext i
      change ShiftLimits.rankedLengths (fun _ : ℕ => (0 : ℝ)) i = 0
      have hm : Memℓp (fun _ : ℕ => (0 : ℝ)) 1 := by
        change Memℓp (0 : ∀ _ : ℕ, ℝ) 1
        exact zero_memℓp
      rw [ShiftLimits.rankedLengths_apply hm (fun _ => le_rfl)]
      simp [ShiftLimits.rankedLength, rankedLength]
    have hz : factorLengths b N 1 = 0 := by
      cases b <;> simpa [factorLengths, LargeFactorsSpec.factorLengths,
        LargeFactorsSpec.distinctFactorLengths, primeFactorLengthsAt] using hz₀
    change PartitionCountsSpec.RankedPartition (factorLengths b N 1)
    simp [hz, PartitionCountsSpec.RankedPartition, antitone_const]

private theorem succPNat_tendsto :
    Tendsto (fun j : ℕ => (⟨j + 1, by omega⟩ : ℕ+)) atTop atTop :=
  tendsto_atTop.mpr fun M => (eventually_ge_atTop (M : ℕ)).mono
    fun _ hn => Nat.le_succ_of_le hn

private theorem baseCounts (b : Bool) :
    PartitionCountsSpec.CountsConverge
      (fun j : ℕ => (baseLaw b ⟨j + 1, by omega⟩).toFiniteMeasure)
      (NoiseSpec.poissonDirichletOne.toFiniteMeasure) := by
  intro δ hδ hδ₁ r B hB x
  have ht := (prefix_factorCounts hδ hδ₁ hB b x).comp succPNat_tendsto
  have he (N : ℕ+) : PartitionCountsSpec.countMass B x (baseLaw b N).toFiniteMeasure =
      (siteLaw (fun M m => stickBinCounts B (factorLengths b M m.toNat)) N 0 :
        Measure (Fin r → ℕ)).real {x} := by
    rw [site_pointMass]
    change (baseLaw b N : Measure LengthSequence).real _ = _
    have hm : MeasurableSet {a | stickBinCounts B a = x} :=
      (measurable_stickBinCounts hB) (measurableSet_singleton x)
    rw [measureReal_def, baseLaw, siteLaw, LargeFactorsSpec.siteLaw,
      ProbabilityMeasure.map_apply' _ Measurable.of_discrete.aemeasurable hm]
    rfl
  change Tendsto (fun j => PartitionCountsSpec.countMass B x
    (baseLaw b ⟨j + 1, by omega⟩).toFiniteMeasure) atTop (𝓝 (stickPointMass B x))
  exact ht.congr (fun _ => (he _).symm)

private theorem pred_tendsto : Tendsto (fun N : ℕ+ => (N : ℕ) - 1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [cutoff_tendsto.eventually (eventually_ge_atTop (j + 1))] with N hN
  omega

private theorem baseLaw_tendsto (b : Bool) :
    Tendsto (baseLaw b) atTop (𝓝 NoiseSpec.poissonDirichletOne) := by
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  have ht := ComplexShiftLimits.partitionConvergenceOfMassOne
    (fun j => (baseLaw b ⟨j + 1, by omega⟩).toFiniteMeasure)
    NoiseSpec.poissonDirichletOne.toFiniteMeasure
    (fun j => baseLaw_ranked b ⟨j + 1, by omega⟩)
    (ae_goodList.and ((ComplexShiftLimits.poissonDirichletOneParts).mono fun a ha => ha.2))
    (baseCounts b)
  refine (ht.comp pred_tendsto).congr fun N => ?_
  have he : (⟨(N : ℕ) - 1 + 1, by omega⟩ : ℕ+) = N :=
    Subtype.ext (Nat.sub_add_cancel N.pos)
  change (baseLaw b _).toFiniteMeasure = _
  rw [he]
  rfl

private theorem baseClosed_eq (b : Bool) (N : ℕ+) (δ : ℝ) :
    siteLaw (fun M m => closedFactorLengths b δ M m.toNat) N 0 =
      (baseLaw b N).map (PartitionCountsSpec.truncateLengthsClosed δ) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [baseLaw, siteLaw, LargeFactorsSpec.siteLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (ComplexShiftLimits.measurable_truncateLengthsClosed δ) Measurable.of_discrete]
  have hs : ∀ᵐ n ∂(uniformPrefix N : Measure ℕ), n ≤ (N : ℕ) :=
    (prefix_ae N).mono fun _ hn => hn.2
  apply Measure.map_congr
  filter_upwards [hs] with n hn
  simp [closedFactorLengths, LargeFactorsSpec.closedFactorLengths, hn]

theorem closedLargeFactors : closedLargeFactorsStatement := by
  intro b h δ hδ
  apply tendsto_siteLaw_shift _ h
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  have hae := ComplexShiftLimits.poissonDirichletOneAvoidsEndpoint δ
  have ht := ComplexShiftLimits.closedTruncationConvergence
    (fun j => (baseLaw b ⟨j + 1, by omega⟩).toFiniteMeasure)
    NoiseSpec.poissonDirichletOne.toFiniteMeasure
    (fun j => baseLaw_ranked b ⟨j + 1, by omega⟩) ae_goodList (baseCounts b) δ hδ hae
  rw [← ComplexShiftLimits.truncateLengthsClosed_map_eq
    NoiseSpec.poissonDirichletOne.toFiniteMeasure δ hae] at ht
  have hmap (μ : ProbabilityMeasure LengthSequence) :
      (μ.map (PartitionCountsSpec.truncateLengthsClosed δ)).toFiniteMeasure =
        μ.toFiniteMeasure.map (PartitionCountsSpec.truncateLengthsClosed δ) := rfl
  have ht' := ht.comp pred_tendsto
  simp only [Function.comp_def, ← hmap] at ht' ⊢
  refine ht'.congr fun N => ?_
  rw [baseClosed_eq]
  have he : (⟨(N : ℕ) - 1 + 1, by omega⟩ : ℕ+) = N :=
    Subtype.ext (Nat.sub_add_cancel N.pos)
  rw [he]

private theorem prefix_repetition_le_finset (N : ℕ+) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 0 < p) :
    (uniformPrefix N : Measure ℕ).real {n | ∃ p ∈ P, p ^ 2 ∣ n} ≤
      ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
  classical
  let S := Finset.Icc 1 (N : ℕ)
  let D (p : ℕ) := S.filter (fun n => p ^ 2 ∣ n)
  rw [uniformPrefix_real_apply]
  have he (d : DecidablePred (fun n : ℕ => n ∈ {n | ∃ p ∈ P, p ^ 2 ∣ n})) :
      @Finset.filter ℕ (fun n => n ∈ {n | ∃ p ∈ P, p ^ 2 ∣ n}) d S = P.biUnion D := by
    ext n
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_biUnion, D]
    exact ⟨fun ⟨hn, p, hp, hd⟩ => ⟨p, hp, hn, hd⟩,
      fun ⟨p, hp, hn, hd⟩ => ⟨hn, p, hp, hd⟩⟩
  rw [he _]
  calc
    _ ≤ (↑(∑ p ∈ P, (D p).card) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
    _ = (∑ p ∈ P, (((N : ℕ) / p ^ 2 : ℕ) : ℝ)) / (N : ℝ) := by
      push_cast
      simp [D, S, prefix_multiples]
    _ ≤ _ := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro p hP
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ (by positivity : 0 < (N : ℝ))
        (sq_pos_of_pos (by exact_mod_cast hp p hP : 0 < (p : ℝ)))).2
      norm_cast
      simpa using Nat.div_mul_le_self (N : ℕ) (p ^ 2)

private theorem prefix_event_contained (N : ℕ+) {A B : Set ℕ}
    (hAB : ∀ n ∈ Finset.Icc 1 (N : ℕ), n ∈ A → n ∈ B) :
    (uniformPrefix N : Measure ℕ).real A ≤ (uniformPrefix N : Measure ℕ).real B := by
  classical
  rw [uniformPrefix_real_apply, uniformPrefix_real_apply]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card fun n hn =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
      hAB n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2⟩)

theorem repetitionBound : repetitionBoundStatement := by
  classical
  intro δ N h _
  let P := (Finset.range ((N : ℕ) + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ δ ≤ (p : ℝ))
  have hb := (abs_le.mp (event_translate_bound N (repeatedRetained δ N) h)).2
  have hsub : (uniformPrefix N : Measure ℕ).real {n | repeatedRetained δ N (n : ℤ)}
      ≤ (uniformPrefix N : Measure ℕ).real {n | ∃ p ∈ P, p ^ 2 ∣ n} := by
    apply prefix_event_contained
    intro n hn hnrep
    obtain ⟨_, p, hpf, hpiece, hd⟩ := hnrep
    rw [Int.toNat_natCast] at hpf hd
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
    have h₁ : 0 < n := (Finset.mem_Icc.mp hn).1
    have h₂ : p ≤ (N : ℕ) := (Nat.le_of_dvd h₁ hpn).trans (Finset.mem_Icc.mp hn).2
    have hN : 1 < (N : ℝ) := by exact_mod_cast hpp.one_lt.trans_le h₂
    have hlog := (le_div_iff₀ (Real.log_pos hN)).mp hpiece.1
    have hp : (N : ℝ) ^ δ ≤ (p : ℝ) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hN), mul_comm, ← Real.exp_log
        (show 0 < (p : ℝ) by exact_mod_cast hpp.pos), Real.exp_le_exp]
      exact hlog
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, hp⟩, hd⟩
  have hs := hsub.trans (prefix_repetition_le_finset N P
    (fun p hp => (Finset.mem_filter.mp hp).2.1.pos))
  dsimp only [P] at hs
  linarith

theorem repeatedRetainedLimit : repeatedRetainedLimitStatement := by
  intro h δ hδ
  let c := min (δ / 2) (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcδ : c < δ := (min_le_left _ _).trans_lt (by linarith)
  have hc₁ : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hb (N : ℕ+) :
      (uniformPrefix N : Measure ℕ).real {n | repeatedRetained δ N (n : ℤ)} ≤
        repeatedLargePrimeProbability c N := by
    rw [← uniformPrefix_bad_zero]
    apply prefix_event_contained
    intro n hn hnrep
    obtain ⟨_, p, hpf, hpiece, hd⟩ := hnrep
    rw [Int.toNat_natCast] at hpf hd
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hpf
    have h₁ : 0 < n := (Finset.mem_Icc.mp hn).1
    have h₂ : p ≤ (N : ℕ) := (Nat.le_of_dvd h₁ hpn).trans (Finset.mem_Icc.mp hn).2
    exact Or.inr ⟨p, mem_largePrimes.mpr ⟨h₂, hpp, hcδ.trans_le hpiece.1⟩,
      by simpa using hd⟩
  have ht := (ShiftLimits.BinIntensity.repeatedLargePrimeProbabilityLimit c hc hc₁).comp
    cutoff_tendsto
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_)
    (by simpa only [zero_add] using ht.add (cutoff_error (2 * (h.natAbs : ℝ))))
  simp only [Function.comp_apply]
  linarith [hb N, (abs_le.mp (event_translate_bound N (repeatedRetained δ N) h)).2]

/-- Closed truncations of ranked lists are recovered from the counts in upper intervals. -/
private theorem closed_eq_of_binCounts {a b : LengthSequence} {c δ : ℝ}
    (hcδ : c < δ) (ha : GoodList a) (hb : GoodList b)
    (hcount : ∀ B : Fin 1 → Set ℝ, IsBinning c B → stickBinCounts B a = stickBinCounts B b) :
    PartitionCountsSpec.truncateLengthsClosed δ a =
      PartitionCountsSpec.truncateLengthsClosed δ b := by
  let cut := PartitionCountsSpec.truncateLengthsClosed δ
  have ht (z : LengthSequence) (hz : GoodList z) : Antitone (cut z : ℕ → ℝ) := by
    intro i j hij
    change cut z j ≤ cut z i
    rw [ComplexShiftLimits.truncateLengthsClosed_apply,
      ComplexShiftLimits.truncateLengthsClosed_apply]
    by_cases hj : δ ≤ z j
    · simp only [hj, hj.trans (hz.2.1 hij), ite_true]
      exact hz.2.1 hij
    · rw [ite_eq_right hj]
      split
      · exact hz.1 i
      · exact le_rfl
  have hn (z : LengthSequence) (hz : GoodList z) (i : ℕ) : 0 ≤ cut z i := by
    rw [ComplexShiftLimits.truncateLengthsClosed_apply]
    split
    · exact hz.1 i
    · exact le_rfl
  apply lp.ext
  funext i
  have hiff (t : ℝ) (hpos : 0 < t) : t < cut a i ↔ t < cut b i := by
    let B : Fin 1 → Set ℝ := fun _ => Icc δ 1 ∩ Ioi t
    have hB : IsBinning c B := by
      refine ⟨fun _ _ hy => ⟨hcδ.trans_le hy.1.1, hy.1.2⟩,
        fun j k hjk => (hjk (Subsingleton.elim j k)).elim, ?_⟩
      intro j
      by_cases hd : t < δ
      · refine ⟨δ, 1, Or.inl ?_⟩
        exact inter_eq_left.mpr fun x hx => hd.trans_le hx.1
      · refine ⟨t, 1, Or.inr (Or.inr (Or.inl ?_))⟩
        ext x
        exact ⟨fun hx => ⟨hx.2, hx.1.2⟩,
          fun hx => ⟨⟨(le_of_not_gt hd).trans hx.1.le, hx.2⟩, hx.1⟩⟩
    have hcard (z : LengthSequence) (hz : GoodList z) :
        {k | t < cut z k}.ncard = stickBinCounts B z 0 := by
      unfold stickBinCounts
      congr 1
      ext k
      change t < cut z k ↔ z k ∈ Icc δ 1 ∩ Ioi t
      rw [ComplexShiftLimits.truncateLengthsClosed_apply]
      by_cases hh : δ ≤ z k
      · simp [hh, GoodList.entry_le_one hz k]
      · simp [hh, hpos.not_gt]
    rw [above_of_antitone (ht a ha) hpos, above_of_antitone (ht b hb) hpos,
      hcard a ha, hcard b hb, hcount B hB]
  change cut a i = cut b i
  rcases lt_trichotomy (cut a i) (cut b i) with h | h | h
  · have hmid := (hiff ((cut a i + cut b i) / 2) (by linarith [hn a ha i])).mpr (by linarith)
    linarith
  · exact h
  · have hmid := (hiff ((cut a i + cut b i) / 2) (by linarith [hn b hb i])).mp (by linarith)
    linarith

theorem closedFactorLengthsAgree : closedFactorLengthsAgreeStatement := by
  intro h δ hδ
  let c := min (δ / 2) (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcδ : c < δ := (min_le_left _ _).trans_lt (by linarith)
  have hc₁ : c < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let P (N : ℕ+) (m : ℤ) : Prop :=
    closedFactorLengths true δ N m.toNat ≠ closedFactorLengths false δ N m.toNat
  have hb (N : ℕ+) (hN : 1 < (N : ℕ)) :
      (uniformPrefix N : Measure ℕ).real {n | P N (n : ℤ)} ≤
        repeatedLargePrimeProbability c N := by
    rw [← uniformPrefix_bad_zero]
    apply prefix_event_contained
    intro n hn hp
    by_contra! hbad
    obtain ⟨hn₀, hnN⟩ := Finset.mem_Icc.mp hn
    have hnrep : ¬ Repeated c N n := fun hrep => hbad (Or.inr (by simpa using hrep))
    apply hp
    simp only [Int.toNat_natCast, closedFactorLengths, LargeFactorsSpec.closedFactorLengths,
      LargeFactorsSpec.factorLengths, hnN, ite_true, Bool.false_eq_true, ite_false]
    exact closed_eq_of_binCounts hcδ (goodList_primeFactorLengthsAt hN hn₀ hnN)
      (distinct_ranked N n hN hn₀ hnN) fun B hB =>
        (stickBinCounts_prime hc hB hn₀ hnN hnrep).trans (distinct_counts hc hB N n).symm
  have hlim := (ShiftLimits.BinIntensity.repeatedLargePrimeProbabilityLimit c hc hc₁).comp
    cutoff_tendsto
  show Tendsto (fun N : ℕ+ => (uniformPrefix N : Measure ℕ).real {n | P N ((n : ℤ) + h)})
    atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [zero_add] using hlim.add (cutoff_error (2 * (h.natAbs : ℝ))))
  filter_upwards [cutoff_tendsto.eventually (eventually_ge_atTop 2)] with N hN
  simp only [Function.comp_apply]
  linarith [hb N hN, (abs_le.mp (event_translate_bound N (P N) h)).2]


open NoiseSpec (PartSize IsIntervalStepMark)

private theorem extendMark_eq_one {K : PartSize → Circle} {d : ℝ}
    (hd : ∀ x : PartSize, (x : ℝ) ≤ d → K x = 1) {x : ℝ} (hx : x ≤ d) :
    NoiseSpec.extendMark K x = 1 := by
  unfold NoiseSpec.extendMark
  split
  · exact hd _ hx
  · rfl

private theorem eventually_order_comparisons {cuts : Finset ℝ} {x : ℝ}
    (hx : ∀ t ∈ cuts, x ≠ t) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ cuts, (y < t ↔ x < t) ∧ (t < y ↔ t < x) := by
  rw [eventually_all_finset]
  intro t ht
  rcases (hx t ht).lt_or_gt with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    simp [hy, h, hy.not_gt, h.not_gt]
  · filter_upwards [lt_mem_nhds h] with y hy
    simp [hy, h, hy.not_gt, h.not_gt]

private theorem eventually_extendMark_eq {K : PartSize → Circle} {cuts : Finset ℝ}
    (hK : ∀ x y : PartSize,
      (∀ t ∈ cuts, ((x : ℝ) < t ↔ (y : ℝ) < t) ∧ (t < (x : ℝ) ↔ t < (y : ℝ))) →
        K x = K y) {x : ℝ} (hx : ∀ t ∈ insert 0 (insert 1 cuts), x ≠ t) :
    ∀ᶠ y in 𝓝 x, NoiseSpec.extendMark K y = NoiseSpec.extendMark K x := by
  classical
  filter_upwards [eventually_order_comparisons hx] with y hy
  have he : y ∈ Ioc (0 : ℝ) 1 ↔ x ∈ Ioc (0 : ℝ) 1 := by
    simp only [mem_Ioc, ← not_lt (a := (1 : ℝ))]
    rw [(hy 0 (by simp)).2, (hy 1 (by simp)).2]
  by_cases hh : x ∈ Ioc (0 : ℝ) 1
  · rw [NoiseSpec.extendMark, dite_eq_left (he.mpr hh), NoiseSpec.extendMark, dite_eq_left hh]
    exact hK _ _ fun t ht => hy t (by simp [ht])
  · simp only [NoiseSpec.extendMark, dite_eq_right hh, dite_eq_right (he.not.mpr hh)]

/-- Coordinatewise local constancy extends to an entire ℓ¹ list when the
observations below a positive threshold are all the same. -/
private theorem eventually_apply_parts {E : Type*} {g : ℝ → E} {v : E} {d : ℝ}
    (hd : 0 < d) (hsmall : ∀ x ≤ d, g x = v) {a : LengthSequence}
    (ha : ∀ i, ∀ᶠ x in 𝓝 (a i), g x = g (a i)) :
    ∀ᶠ b in 𝓝 a, ∀ i, g (b i) = g (a i) := by
  classical
  let s := (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) (show 0 < d / 2 by positivity)).toFinset
  have hs : ∀ᶠ b in 𝓝 a, ∀ i ∈ s, g (b i) = g (a i) := by
    rw [eventually_all_finset]
    exact fun i _ => ((lp.lipschitzWith_one_eval 1 i).continuous.continuousAt).eventually (ha i)
  filter_upwards [hs, Metric.ball_mem_nhds a (show 0 < d / 2 by positivity)] with b hb hb' i
  by_cases hi : i ∈ s
  · exact hb i hi
  have ha' : a i ≤ d / 2 := le_of_not_gt fun h =>
    hi ((Set.Finite.mem_toFinset _).mpr h)
  have hdist : |b i - a i| < d / 2 := by
    rw [← Real.dist_eq]
    exact ((lp.lipschitzWith_one_eval 1 i).dist_le_mul b a).trans_lt (by simpa using hb')
  rw [hsmall _ (show b i ≤ d by linarith [(abs_lt.mp hdist).2]),
    hsmall _ (show a i ≤ d by linarith)]

private theorem pd_avoids_finset (cuts : Finset ℝ) :
    ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence),
      ∀ t ∈ cuts, ∀ i, a i ≠ t :=
  (ae_ball_iff cuts.countable_toSet).mpr
    fun t _ => ComplexShiftLimits.poissonDirichletOneAvoidsEndpoint t

private theorem stepProduct_locally_constant {K : PartSize → Circle}
    (hK : IsIntervalStepMark K) :
    ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence),
      ∀ᶠ b in 𝓝 a, NoiseSpec.stepProduct K b = NoiseSpec.stepProduct K a := by
  classical
  obtain ⟨⟨cuts, hcuts⟩, d, hd, hsmall⟩ := hK
  filter_upwards [pd_avoids_finset (insert 0 (insert 1 cuts))] with a ha
  exact (eventually_apply_parts hd (fun _ hx => extendMark_eq_one hsmall hx)
    (fun i => eventually_extendMark_eq hcuts fun t ht => ha t ht i)).mono
    fun _ h => congrArg finprod (funext h)

private theorem frontier_preimage_null {E : Type*} {f : LengthSequence → E}
    (hf : ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence),
      ∀ᶠ b in 𝓝 a, f b = f a) (C : Set E) :
    (NoiseSpec.poissonDirichletOne : Measure LengthSequence) (frontier (f ⁻¹' C)) = 0 := by
  have ha' : ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence),
      a ∉ frontier (f ⁻¹' C) := by
    filter_upwards [hf] with a ha hfront
    have hh : a ∈ interior (f ⁻¹' C) ∪ interior ((f ⁻¹' C)ᶜ) := by
      rcases em (f a ∈ C) with h | h
      · exact Or.inl (mem_interior_iff_mem_nhds.mpr (ha.mono fun b hb => hb ▸ h))
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr (ha.mono fun b hb => by
          change f b ∉ C
          rwa [hb]))
    rw [← compl_frontier_eq_union_interior] at hh
    exact hh hfront
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp ha'

private theorem stepProduct_limit {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Tendsto (fun N => (baseLaw true N).map (NoiseSpec.stepProduct K)) atTop (𝓝 (NoiseSpec.stepNoiseLaw K)) := by
  have hm := ComplexShiftLimits.measurableStepProduct hK
  refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le' (μs := fun N =>
    (baseLaw true N).map (NoiseSpec.stepProduct K)) (μ := NoiseSpec.stepNoiseLaw K) ?_
  intro C hC
  have hz := frontier_preimage_null (stepProduct_locally_constant hK) C
  have he (μ : ProbabilityMeasure LengthSequence) :
      (μ.map (NoiseSpec.stepProduct K) : Measure Circle) C =
        (μ : Measure LengthSequence) (NoiseSpec.stepProduct K ⁻¹' C) :=
    ProbabilityMeasure.map_apply' _ hm.aemeasurable hC.measurableSet
  change limsup (fun N => ((baseLaw true N).map (NoiseSpec.stepProduct K) :
    Measure Circle) C) atTop ≤ (NoiseSpec.poissonDirichletOne.map (NoiseSpec.stepProduct K) :
    Measure Circle) C
  simp only [he]
  exact (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (baseLaw_tendsto true) hz).limsup_eq.le

private theorem finprod_positive {a : ℕ → ℝ} {K : PartSize → Circle} :
    (∏ᶠ i : {i : ℕ // 0 < a i}, NoiseSpec.extendMark K (a i)) =
      ∏ᶠ i : ℕ, NoiseSpec.extendMark K (a i) := by
  change (∏ᶠ i : ↥{i | 0 < a i}, NoiseSpec.extendMark K (a i)) = _
  rw [finprod_set_coe_eq_finprod_mem (f := fun i => NoiseSpec.extendMark K (a i))
    {i | 0 < a i}, finprod_mem_def]
  congr 1
  funext i
  by_cases hi : 0 < a i
  · exact Set.mulIndicator_of_mem hi _
  · have hnot : i ∉ {j | 0 < a j} := hi
    rw [Set.mulIndicator_of_notMem hnot, NoiseSpec.extendMark, dite_eq_right (fun h => hi h.1)]

private theorem ranked_stepProduct (K : PartSize → Circle) {a : ℕ → ℝ}
    (ha : Memℓp a 1) (hpos : ∀ i, 0 ≤ a i) :
    NoiseSpec.stepProduct K (rankedLengths a) = ∏ᶠ i, NoiseSpec.extendMark K (a i) := by
  obtain ⟨e, he⟩ := ShiftLimits.rankedLengths_positive_equiv ha hpos
  change (∏ᶠ i, NoiseSpec.extendMark K (rankedLengths a i)) = _
  rw [← finprod_positive (a := fun i => rankedLengths a i), ← finprod_positive (a := a),
    ← finprod_comp_equiv e]
  exact congrArg finprod (funext fun i => congrArg (NoiseSpec.extendMark K) (he i))

private theorem phase_eq_stepProduct (K : PartSize → Circle) (N : ℕ+) {n : ℕ} (hnN : n ≤ N) :
    stepPhase K N n = NoiseSpec.stepProduct K (primeFactorLengthsAt N n) := by
  classical
  let g : ℕ → Circle := fun p => NoiseSpec.extendMark K (piece N p)
  change _ = NoiseSpec.stepProduct K (rankedLengths (factorPiece N n))
  rw [ranked_stepProduct K (factorPiece_memℓp N n) (factorPiece_nonneg N n),
    finprod_eq_prod_of_mulSupport_subset _ (s := Finset.range n.primeFactorsList.length)]
  · rw [← Fin.prod_univ_eq_prod_range]
    simp only [factorPiece_of_lt (Fin.isLt _)]
    change _ = ∏ i : Fin n.primeFactorsList.length, g n.primeFactorsList[i]
    rw [← List.prod_ofFn]
    have he : (List.ofFn fun i : Fin n.primeFactorsList.length => g n.primeFactorsList[i]) =
        n.primeFactorsList.map g := by apply List.ext_getElem <;> simp
    have hs : n.primeFactorsList.toFinset = n.primeFactors := by
      ext p
      exact List.mem_toFinset.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm
    rw [he, Finset.prod_list_map_count, hs]
    change (∏ p ∈ n.primeFactors,
      (if p ≤ (N : ℕ) then g p else 1) ^ n.factorization p) = _
    apply Finset.prod_congr rfl
    intro p hp
    have hpN := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.mem_primeFactors.mp hp).2.1).trans hnN
    simp only [hpN, ite_true, Nat.primeFactorsList_count_eq]
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hn
    exact hi (by simp [factorPiece_of_ge hn, NoiseSpec.extendMark])

theorem stepPhaseLimit : stepPhaseLimitStatement := by
  intro K hK h
  apply tendsto_siteLaw_shift _ h
  refine (stepProduct_limit hK).congr fun N => ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [baseLaw, siteLaw, LargeFactorsSpec.siteLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (ComplexShiftLimits.measurableStepProduct hK) Measurable.of_discrete]
  apply Measure.map_congr
  filter_upwards [prefix_ae N] with n hn
  simpa only [Function.comp_apply, add_zero, Int.toNat_natCast, factorLengths,
    LargeFactorsSpec.factorLengths, ite_true, Phase.circleExtend] using
    (phase_eq_stepProduct K N hn.2).symm

theorem stepEndpointInvariant : stepEndpointInvariantStatement := by
  intro K L hK hL cuts hKL
  apply ProbabilityMeasure.toMeasure_injective
  rw [NoiseSpec.stepNoiseLaw, NoiseSpec.stepNoiseLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  filter_upwards [pd_avoids_finset cuts] with a ha
  apply congrArg finprod
  funext i
  by_cases hi : a i ∈ Ioc (0 : ℝ) 1
  · simp only [NoiseSpec.extendMark, dite_eq_left hi]
    exact hKL _ (fun ht => ha (a i) ht i rfl)
  · simp only [NoiseSpec.extendMark, dite_eq_right hi]

private theorem interval_membership_locally_constant {u v x : ℝ} {I : Set ℝ}
    (hI : I = Icc u v ∨ I = Ico u v ∨ I = Ioc u v ∨ I = Ioo u v)
    (hu : x ≠ u) (hv : x ≠ v) :
    ∀ᶠ y in 𝓝 x, (y ∈ I) = (x ∈ I) := by
  classical
  have h := eventually_order_comparisons (cuts := {u, v}) (x := x) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hu
    · obtain rfl := Finset.mem_singleton.mp ht
      exact hv)
  filter_upwards [h] with y hy
  obtain ⟨h₁, h₂⟩ := hy u (by simp)
  obtain ⟨h₃, h₄⟩ := hy v (by simp)
  rcases hI with rfl | rfl | rfl | rfl <;>
    simp only [mem_Icc, mem_Ico, mem_Ioc, mem_Ioo, ← not_lt, h₁, h₂, h₃, h₄]

private theorem intervalCounts_locally_constant {r : ℕ} {B : Fin r → Set ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hB : ∀ j, B j ⊆ Ioc δ 1 ∧ ∃ u v : ℝ,
      B j = Icc u v ∨ B j = Ico u v ∨ B j = Ioc u v ∨ B j = Ioo u v) :
    ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence),
      ∀ᶠ b in 𝓝 a, stickBinCounts B b = stickBinCounts B a := by
  have h (j : Fin r) : ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence),
      ∀ᶠ b in 𝓝 a, stickBinCounts B b j = stickBinCounts B a j := by
    obtain ⟨hsub, u, v, hI⟩ := hB j
    filter_upwards [ComplexShiftLimits.poissonDirichletOneAvoidsEndpoint u,
      ComplexShiftLimits.poissonDirichletOneAvoidsEndpoint v] with a hu hv
    have hc : ∀ x ≤ δ, (x ∈ B j) = False :=
      fun x hx => eq_false fun h => (hsub h).1.not_ge hx
    filter_upwards [eventually_apply_parts hδ hc
      (fun i => interval_membership_locally_constant hI (hu i) (hv i))] with b hb
    unfold stickBinCounts
    congr 1
    exact Set.ext (fun i => Iff.of_eq (hb i))
  filter_upwards [ae_all_iff.mpr h] with a ha
  exact (eventually_all.mpr ha).mono fun _ hb => funext hb

theorem intervalFactorCounts : intervalFactorCountsStatement := by
  intro b h δ r B hδ _ hB x
  have hm (j : Fin r) : MeasurableSet (B j) := by
    obtain ⟨_, u, v, h | h | h | h⟩ := hB j <;> rw [h]
    · exact measurableSet_Icc
    · exact measurableSet_Ico
    · exact measurableSet_Ioc
    · exact measurableSet_Ioo
  have hmeas : Measurable (stickBinCounts B) := by
    apply Measurable.of_eval
    intro j
    apply measurable_ncard.comp
    refine measurable_pi_iff.mpr fun i => ?_
    apply measurableSet_setOfPred.mp
    exact (hm j).preimage (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hnull := frontier_preimage_null (intervalCounts_locally_constant hδ hB) {x}
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (baseLaw_tendsto b) hnull)
  have he (N : ℕ+) :
      (baseLaw b N : Measure LengthSequence) (stickBinCounts B ⁻¹' {x}) =
        (uniformPrefix N : Measure ℕ) {n | stickBinCounts B (factorLengths b N n) = x} := by
    rw [baseLaw, siteLaw, LargeFactorsSpec.siteLaw,
      ProbabilityMeasure.map_apply' _ Measurable.of_discrete.aemeasurable
        (hmeas (measurableSet_singleton x))]
    simp [preimage, mem_singleton_iff]
  simp only [site_pointMass]
  have ht₀ : Tendsto (fun N : ℕ+ => (uniformPrefix N : Measure ℕ).real
      {n | stickBinCounts B (factorLengths b N n) = x}) atTop (𝓝 (stickPointMass B x)) := by
    exact ht.congr (fun N => congrArg ENNReal.toReal (he N))
  have hd := squeeze_zero (fun N : ℕ+ => abs_nonneg _) (fun N =>
    event_translate_bound N (fun m => stickBinCounts B (factorLengths b N m.toNat) = x) h)
    (cutoff_error (2 * (h.natAbs : ℝ)))
  rw [← show norm = abs from funext Real.norm_eq_abs, ← tendsto_zero_iff_norm_tendsto_zero] at hd
  simpa only [Int.toNat_natCast, sub_add_cancel, zero_add] using hd.add ht₀

end
end ComplexShiftLimits.LargeFactors
