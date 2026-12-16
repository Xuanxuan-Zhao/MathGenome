import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.BinIntensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction

namespace ShiftLimits.BinIntensity

noncomputable section

abbrev piece := BinIntensitySpec.piece
abbrev largePrimes := BinIntensitySpec.largePrimes
abbrev primePieceMeasure := BinIntensitySpec.primePieceMeasure
abbrev pieceDensity := BinIntensitySpec.pieceDensity
abbrev simplexIntensity := BinIntensitySpec.simplexIntensity
abbrev distinctTupleCount := BinIntensitySpec.distinctTupleCount
abbrev distinctTupleMean := BinIntensitySpec.distinctTupleMean
abbrev divisorTupleWeights := BinIntensitySpec.divisorTupleWeights
abbrev factorTupleCount := BinIntensitySpec.factorTupleCount
abbrev factorTupleMean := BinIntensitySpec.factorTupleMean
abbrev repeatedLargePrimeProbability := BinIntensitySpec.repeatedLargePrimeProbability

private theorem mem_largePrimes {δ : ℝ} {N p : ℕ} :
    p ∈ largePrimes δ N ↔ p ≤ N ∧ p.Prime ∧ δ < piece N p := by
  simp [BinIntensitySpec.largePrimes]

private theorem largePrime_prime {δ : ℝ} {N : ℕ} (p : ↥(largePrimes δ N)) :
    (p : ℕ).Prime := (mem_largePrimes.mp p.property).2.1

private theorem tuple_prod_dvd_iff {δ : ℝ} {N s n : ℕ} (q : Fin s → ↥(largePrimes δ N))
    (hq : Function.Injective q) :
    (∏ i, (q i : ℕ)) ∣ n ↔ ∀ i, (q i : ℕ) ∣ n := by
  refine ⟨fun h i => (Finset.dvd_prod_of_mem (fun i => (q i : ℕ)) (Finset.mem_univ i)).trans h,
    fun h => ?_⟩
  have hcop : Pairwise (fun i j => IsCoprime ((q i : ℕ) : ℤ) ((q j : ℕ) : ℤ)) := by
    intro i j hij
    apply Nat.Coprime.isCoprime
    exact (largePrime_prime (q i)).coprime_iff_not_dvd.mpr fun hd =>
      hij (hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (largePrime_prime (q i))
        (largePrime_prime (q j))).mp hd)))
  have h' := Fintype.prod_dvd_of_coprime hcop (fun i => Int.natCast_dvd_natCast.mpr (h i))
  exact_mod_cast h'

private theorem prefix_multiples (N d : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  convert Nat.Ioc_filter_dvd_card_eq_div N d using 2
  ext n
  simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem distinctTupleMean_eq_divisorTupleWeights :
    BinIntensitySpec.distinctTupleMean_eq_divisorTupleWeightsStatement := by
  classical
  intro δ N s hN
  unfold BinIntensitySpec.distinctTupleMean BinIntensitySpec.distinctTupleCount
    BinIntensitySpec.divisorTupleWeights
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : Function.Injective q
  · simp only [hq, true_and, ite_true, ← tuple_prod_dvd_iff q hq]
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
      prefix_multiples, smul_smul, div_eq_mul_inv, mul_comm]
  · simp [hq]

private theorem rpow_lt_largePrime {δ : ℝ} {N p : ℕ} (hN : 1 < N)
    (hp : p ∈ largePrimes δ N) : (N : ℝ) ^ δ < p := by
  obtain ⟨_, hprime, hpiece⟩ := mem_largePrimes.mp hp
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  have hlog : δ * Real.log (N : ℝ) < Real.log (p : ℝ) :=
    (lt_div_iff₀ (Real.log_pos hn)).mp hpiece
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hn)]
  rw [mul_comm]
  exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log hp')

private theorem repetition_bound (δ : ℝ) {N : ℕ} (hN : 0 < N) :
    repeatedLargePrimeProbability δ N ≤
      ∑ p ∈ largePrimes δ N, ((p : ℝ) ^ 2)⁻¹ := by
  classical
  let S := Finset.Icc 1 N
  let D (p : ℕ) := S.filter (fun n => p ^ 2 ∣ n)
  have heq : S.filter (fun n => ∃ p ∈ largePrimes δ N, p ^ 2 ∣ n) =
      (largePrimes δ N).biUnion D := by
    ext n
    simp [D, and_left_comm]
  have hc := Finset.card_biUnion_le (s := largePrimes δ N) (t := D)
  change (↑((S.filter _).card) : ℝ) / N ≤ _
  rw [heq]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ (↑(∑ p ∈ largePrimes δ N, (D p).card) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) hNr.le
    _ = (∑ p ∈ largePrimes δ N, ((N / p ^ 2 : ℕ) : ℝ)) / N := by
      push_cast
      simp [D, S, prefix_multiples]
    _ ≤ _ := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro p hp
      have hpr : 0 < (p : ℝ) := by
        exact_mod_cast (mem_largePrimes.mp hp).2.1.pos
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hNr (sq_pos_of_pos hpr)).2
      norm_cast
      simpa using Nat.div_mul_le_self N (p ^ 2)

theorem repeatedLargePrimeProbabilityLimit :
    BinIntensitySpec.repeatedLargePrimeProbabilityLimitStatement := by
  intro δ hδ _
  have hsum : Summable (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_two] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
  have htail := hsum.tendsto_sum_tsum_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail ε hε
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hbound := (tendsto_atTop.mp hpow (K : ℝ)).and (eventually_ge_atTop (2 : ℕ))
  apply eventually_atTop.mp
  filter_upwards [hbound] with N hN
  have hN' : 1 < N := hN.2
  have hdisj : Disjoint (Finset.range K) (largePrimes δ N) := by
    apply Finset.disjoint_left.mpr
    intro p hp hlarge
    have hlt : p < K := Finset.mem_range.mp hp
    exact (not_lt_of_ge hN.1) ((rpow_lt_largePrime hN' hlarge).trans
      (by exact_mod_cast hlt))
  have hsum_le : ∑ p ∈ largePrimes δ N, ((p : ℝ) ^ 2)⁻¹ ≤
      (∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹) - ∑ p ∈ Finset.range K, ((p : ℝ) ^ 2)⁻¹ := by
    apply le_sub_iff_add_le.mpr
    rw [add_comm, ← Finset.sum_union hdisj]
    exact hsum.sum_le_tsum _ (fun p _ => by positivity)
  have he := hK K le_rfl
  rw [Real.dist_eq] at he ⊢
  rw [sub_zero, abs_of_nonneg (by unfold BinIntensitySpec.repeatedLargePrimeProbability; positivity)]
  have hlt : (∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹) -
      ∑ p ∈ Finset.range K, ((p : ℝ) ^ 2)⁻¹ < ε := by
    linarith [neg_abs_le (∑ p ∈ Finset.range K, ((p : ℝ) ^ 2)⁻¹ -
      ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹)]
  exact ((repetition_bound δ (by omega)).trans hsum_le).trans_lt hlt

private theorem piece_le_of_le {N p : ℕ} (hN : 1 < N) (hp : 0 < p) (hpN : p ≤ N) :
    piece N p ≤ 1 := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  apply (div_le_iff₀ (Real.log_pos hNr)).2
  simpa using Real.log_le_log (by exact_mod_cast hp : 0 < (p : ℝ))
    (by exact_mod_cast hpN : (p : ℝ) ≤ N)

private theorem piece_le_iff_le_rpow {N p : ℕ} (hN : 1 < N) (hp : 0 < p) (t : ℝ) :
    piece N p ≤ t ↔ (p : ℝ) ≤ (N : ℝ) ^ t := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  change Real.log (p : ℝ) / Real.log (N : ℝ) ≤ t ↔ _
  rw [div_le_iff₀ (Real.log_pos hNr),
    Real.rpow_def_of_pos (zero_lt_one.trans hNr), mul_comm t,
    ← Real.exp_le_exp, Real.exp_log hpr]

private theorem density_univ (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    pieceDensity δ univ = ENNReal.ofReal (Real.log (1 / δ)) := by
  change (volume.restrict (Ioc δ 1)).withDensity (fun x => ENNReal.ofReal x⁻¹) univ = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hci : ContinuousOn (fun x : ℝ => x⁻¹) (Icc δ 1) :=
    continuousOn_id.inv₀ (fun x hx => (hδ.trans_le hx.1).ne')
  have hi := (hci.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi,
    ← intervalIntegral.integral_of_le hδ₁, integral_inv_of_pos hδ zero_lt_one]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact inv_nonneg.mpr (hδ.trans hx.1).le

private theorem density_Ioc {δ a b : ℝ} (hδ : 0 < δ) (hda : δ ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    pieceDensity δ (Ioc a b) = ENNReal.ofReal (Real.log (b / a)) := by
  change (volume.restrict (Ioc δ 1)).withDensity (fun x => ENNReal.ofReal x⁻¹) (Ioc a b) = _
  rw [withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hda hb)]
  have ha := hδ.trans_le hda
  have hci : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
  have hi := (hci.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact inv_nonneg.mpr (ha.trans hx.1).le

private theorem primeMeasure_Ioc {δ a b : ℝ} (hda : δ ≤ a) (hb : b ≤ 1)
    {N : ℕ} (hN : 1 < N) :
    (primePieceMeasure δ N).real (Ioc a b) =
      ∑ p ∈ LocalUniformity.primesUpTo ((N : ℝ) ^ b) \
        LocalUniformity.primesUpTo ((N : ℝ) ^ a), (p : ℝ)⁻¹ := by
  classical
  have hmem (x : ℝ) (p : ℕ) : p ∈ LocalUniformity.primesUpTo x ↔
      p.Prime ∧ (p : ℝ) ≤ x := LocalUniformity.mem_primesUpTo x p
  have hf : (largePrimes δ N).filter (fun p => piece N p ∈ Ioc a b) =
      LocalUniformity.primesUpTo ((N : ℝ) ^ b) \
        LocalUniformity.primesUpTo ((N : ℝ) ^ a) := by
    ext p
    simp only [Finset.mem_filter, mem_largePrimes, mem_Ioc, Finset.mem_sdiff,
      hmem]
    by_cases hp : p.Prime
    · simp only [hp, true_and, piece_le_iff_le_rpow hN hp.pos, not_le]
      rw [show a < piece N p ↔ (N : ℝ) ^ a < (p : ℝ) by
        simpa only [not_le] using not_congr (piece_le_iff_le_rpow hN hp.pos a)]
      constructor
      · tauto
      · rintro ⟨hpb, hpa⟩
        have hlt : a < piece N p := (not_le.mp
          (fun h => (not_le_of_gt hpa) ((piece_le_iff_le_rpow hN hp.pos a).mp h)))
        have hn : 1 ≤ (N : ℝ) := by norm_cast; omega
        have hr : (N : ℝ) ^ b ≤ (N : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn hb
        exact ⟨⟨by exact_mod_cast hpb.trans hr, hda.trans_lt hlt⟩, hpa, hpb⟩
    · simp [hp]
  change ((∑ p ∈ largePrimes δ N, ENNReal.ofReal (p : ℝ)⁻¹ •
      Measure.dirac (piece N p)) (Ioc a b)).toReal = _
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply, Pi.one_apply,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hf, ENNReal.toReal_sum]
  · simp [ENNReal.toReal_ofReal, inv_nonneg]
  · simp

private theorem primeMeasure_tendsto_interval {δ a b : ℝ} (hδ : 0 < δ)
    (hda : δ ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N => (primePieceMeasure δ N).real (Ioc a b)) atTop
      (𝓝 ((pieceDensity δ).real (Ioc a b))) := by
  obtain ⟨C, hC, hM⟩ := OrdinaryV89.PrimeCounts.reciprocalPrimeInterval
  have ha := hδ.trans_le hda
  have hab' : 1 ≤ b / a := (le_div_iff₀ ha).mpr (by simpa using hab)
  rw [Measure.real, density_Ioc hδ hda hab hb, ENNReal.toReal_ofReal (Real.log_nonneg hab')]
  have hlarge : ∀ᶠ N : ℕ in atTop, 3 ≤ (N : ℝ) ^ a :=
    (tendsto_atTop.mp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)) 3
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) ^ a)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have herr : Tendsto (fun N : ℕ => C / Real.log ((N : ℝ) ^ a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ herr
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with N hL hN
  have hN' : 1 < N := hN
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN'
  have hpow := Real.rpow_le_rpow_of_exponent_le hNr.le hab
  have hratio : Real.log ((N : ℝ) ^ b) / Real.log ((N : ℝ) ^ a) = b / a := by
    rw [Real.log_rpow (zero_lt_one.trans hNr), Real.log_rpow (zero_lt_one.trans hNr)]
    exact mul_div_mul_right _ _ (Real.log_pos hNr).ne'
  rw [Real.dist_eq, primeMeasure_Ioc hda hb hN']
  simpa only [hratio] using hM _ _ hL hpow

private instance primeMeasure_finite (δ : ℝ) (N : ℕ) :
    IsFiniteMeasure (primePieceMeasure δ N) := by
  change IsFiniteMeasure (∑ p ∈ largePrimes δ N, ENNReal.ofReal (p : ℝ)⁻¹ •
    Measure.dirac (piece N p))
  refine ⟨?_⟩
  simp [Measure.finsetSum_apply, ENNReal.sum_lt_top]

private instance density_finite (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)] :
    IsFiniteMeasure (pieceDensity δ) :=
  ⟨by rw [density_univ δ (Fact.out : 0 < δ) (Fact.out : δ < 1).le]; exact ENNReal.ofReal_lt_top⟩

private theorem primeMeasure_supported {δ : ℝ} {N : ℕ} (hN : 1 < N)
    (S : Set ℝ) (hS : MeasurableSet S) :
    primePieceMeasure δ N S = primePieceMeasure δ N (S ∩ Ioc δ 1) := by
  classical
  change (∑ p ∈ largePrimes δ N, ENNReal.ofReal (p : ℝ)⁻¹ • Measure.dirac (piece N p)) S =
    (∑ p ∈ largePrimes δ N, ENNReal.ofReal (p : ℝ)⁻¹ • Measure.dirac (piece N p))
      (S ∩ Ioc δ 1)
  simp only [Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (hS.inter measurableSet_Ioc)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨hpN, hprime, hpδ⟩ := mem_largePrimes.mp hp
  have hmem : piece N p ∈ Ioc δ 1 := ⟨hpδ, piece_le_of_le hN hprime.pos hpN⟩
  simp [Set.indicator_apply, hmem]

private theorem density_supported (δ : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    pieceDensity δ S = pieceDensity δ (S ∩ Ioc δ 1) := by
  change (volume.restrict (Ioc δ 1)).withDensity _ S =
    (volume.restrict (Ioc δ 1)).withDensity _ (S ∩ Ioc δ 1)
  rw [withDensity_apply _ hS, withDensity_apply _ (hS.inter measurableSet_Ioc),
    Measure.restrict_restrict hS, Measure.restrict_restrict (hS.inter measurableSet_Ioc)]
  simp [inter_assoc]

private def primeFinite (δ : ℝ) (N : ℕ) : FiniteMeasure ℝ :=
  ⟨primePieceMeasure δ N, inferInstance⟩

private def densityFinite (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)] : FiniteMeasure ℝ :=
  ⟨pieceDensity δ, inferInstance⟩

private theorem primeFinite_limit (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)] :
    Tendsto (primeFinite δ) atTop (𝓝 (densityFinite δ)) := by
  have hδ : 0 < δ := Fact.out
  have hδ₁ : δ < 1 := Fact.out
  have hmassReal : Tendsto (fun N => (primePieceMeasure δ N).real univ) atTop
      (𝓝 ((pieceDensity δ).real univ)) := by
    have h := primeMeasure_tendsto_interval hδ le_rfl hδ₁.le le_rfl
    rw [Measure.real, density_supported δ univ MeasurableSet.univ, univ_inter]
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    change (primePieceMeasure δ N (Ioc δ 1)).toReal = (primePieceMeasure δ N univ).toReal
    rw [primeMeasure_supported hN univ MeasurableSet.univ, univ_inter]
  have hmass : Tendsto (fun N => (primeFinite δ N).mass) atTop (𝓝 (densityFinite δ).mass) :=
    NNReal.tendsto_coe.mp hmassReal
  have hmassPos : 0 < (densityFinite δ).mass := by
    change 0 < (pieceDensity δ univ).toNNReal
    rw [density_univ δ hδ hδ₁.le]
    change 0 < (Real.log (1 / δ)).toNNReal
    exact Real.toNNReal_pos.mpr (Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ₁)))
  apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass _ hmass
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
  · rintro _ ⟨a, b, _, rfl⟩
    have hE : Tendsto (fun N => primeFinite δ N (Ioc a b)) atTop
        (𝓝 (densityFinite δ (Ioc a b))) := by
      apply NNReal.tendsto_coe.mp
      change Tendsto (fun N => (primePieceMeasure δ N).real (Ioc a b)) atTop
        (𝓝 ((pieceDensity δ).real (Ioc a b)))
      rw [Measure.real, density_supported δ _ measurableSet_Ioc, Ioc_inter_Ioc]
      suffices h : Tendsto (fun N => (primePieceMeasure δ N).real
          (Ioc (max a δ) (min b 1))) atTop (𝓝 ((pieceDensity δ).real
          (Ioc (max a δ) (min b 1)))) by
        exact h.congr' (by
          filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
          change (primePieceMeasure δ N (Ioc (max a δ) (min b 1))).toReal = _
          rw [Measure.real, primeMeasure_supported hN (Ioc a b) measurableSet_Ioc, Ioc_inter_Ioc])
      by_cases hab : max a δ ≤ min b 1
      · exact primeMeasure_tendsto_interval hδ (le_max_right _ _) hab (min_le_right _ _)
      · simp [Ioc_eq_empty (fun h => hab h.le), Measure.real]
    have hmass_ne : (densityFinite δ).mass ≠ 0 := hmassPos.ne'
    have hNnonzero := (tendsto_order.mp hmass).1 0 hmassPos
    have hinv := (hmass.inv₀ hmass_ne).mul hE
    rw [← (densityFinite δ).normalize_eq_of_nonzero
      ((FiniteMeasure.mass_nonzero_iff _).mp hmass_ne)] at hinv
    exact hinv.congr' (by
      filter_upwards [hNnonzero] with N hN
      exact ((primeFinite δ N).normalize_eq_of_nonzero
        ((FiniteMeasure.mass_nonzero_iff _).mp hN.ne') _).symm)

theorem primePieceMeasureLimit : BinIntensitySpec.primePieceMeasureLimitStatement := by
  intro δ hδ hδ₁
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (primeFinite_limit δ)

private def productFinite (s : ℕ) (μ : FiniteMeasure ℝ) : FiniteMeasure (Fin s → ℝ) :=
  FiniteMeasure.pi (fun _ : Fin s => μ)

private theorem productFinite_normalized (s : ℕ) (μ : FiniteMeasure ℝ) :
    productFinite s μ = μ.mass ^ s •
      (ProbabilityMeasure.pi (fun _ : Fin s => μ.normalize)).toFiniteMeasure := by
  apply Subtype.ext
  change Measure.pi (fun _ : Fin s => (μ : Measure ℝ)) = _
  apply Measure.pi_eq
  intro E hE
  change ((μ.mass ^ s : ℝ≥0) • Measure.pi (fun _ : Fin s => (μ.normalize : Measure ℝ)))
    (univ.pi E) = _
  rw [Measure.smul_apply, Measure.pi_pi]
  change ((μ.mass ^ s : ℝ≥0) : ℝ≥0∞) * (∏ i, (μ.normalize : Measure ℝ) (E i)) = _
  have h (i : Fin s) : (μ : Measure ℝ) (E i) =
      (μ.mass : ℝ≥0∞) * (μ.normalize : Measure ℝ) (E i) := by
    nth_rw 1 [μ.self_eq_mass_smul_normalize]
    rfl
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.coe_pow]

private theorem productFinite_limit (δ : ℝ) (s : ℕ) [Fact (0 < δ)] [Fact (δ < 1)] :
    Tendsto (fun N => productFinite s (primeFinite δ N)) atTop
      (𝓝 (productFinite s (densityFinite δ))) := by
  have hm := primeFinite_limit δ
  have hpos : (densityFinite δ).mass ≠ 0 := by
    change (pieceDensity δ univ).toNNReal ≠ 0
    have hδ : 0 < δ := Fact.out
    have hδ₁ : δ < 1 := Fact.out
    rw [density_univ δ hδ hδ₁.le]
    exact (Real.toNNReal_pos.mpr (Real.log_pos ((lt_div_iff₀ hδ).mpr
      (by simpa using hδ₁)))).ne'
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto hm
    ((FiniteMeasure.mass_nonzero_iff _).mp hpos)
  have hp : Tendsto (fun N => ProbabilityMeasure.pi
      (fun _ : Fin s => (primeFinite δ N).normalize)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin s => (densityFinite δ).normalize))) :=
    (ProbabilityMeasure.continuous_pi.continuousAt.tendsto).comp
      (tendsto_pi_nhds.mpr fun _ => hn)
  have hpf : Tendsto (fun N => (ProbabilityMeasure.pi
      (fun _ : Fin s => (primeFinite δ N).normalize)).toFiniteMeasure) atTop
      (𝓝 (ProbabilityMeasure.pi
        (fun _ : Fin s => (densityFinite δ).normalize)).toFiniteMeasure) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp
  simpa only [productFinite_normalized] using (hm.mass.pow s).smul hpf

private theorem primeProduct_atomic (δ : ℝ) (N s : ℕ) :
    Measure.pi (fun _ : Fin s => primePieceMeasure δ N) =
      ∑ q : Fin s → ↥(largePrimes δ N),
        (∏ i, ENNReal.ofReal ((q i : ℕ) : ℝ)⁻¹) •
          Measure.dirac (fun i => piece N (q i)) := by
  classical
  apply Measure.pi_eq
  intro E hE
  have hpi := MeasurableSet.univ_pi hE
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hpi, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have h (i : Fin s) : primePieceMeasure δ N (E i) =
      ∑ p : ↥(largePrimes δ N), if piece N p ∈ E i then ENNReal.ofReal ((p : ℕ) : ℝ)⁻¹ else 0 := by
    change ((∑ p ∈ largePrimes δ N, ENNReal.ofReal (p : ℝ)⁻¹ • Measure.dirac (piece N p))
      (E i)) = _
    simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hE i), Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    exact (Finset.sum_attach _ _).symm
  rw [show (∏ i, primePieceMeasure δ N (E i)) = _ from Finset.prod_congr rfl (fun i _ => h i),
    Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : ∀ i, piece N (q i) ∈ E i
  · simp [hq]
  · obtain ⟨i, hi⟩ := not_forall.mp hq
    rw [ite_eq_right (by simpa using hq), Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

private instance density_nullSingleton (δ : ℝ) : NullSingletonClass (pieceDensity δ) where
  measure_singleton x := by
    change (volume.restrict (Ioc δ 1)).withDensity _ {x} = 0
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_restrict
      (measurableSet_singleton x)]
    have h : volume ({x} ∩ Ioc δ 1) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton x)
    simp [Measure.restrict_eq_zero.mpr h]

private theorem density_pi_null_sections {δ : ℝ} [Fact (0 < δ)] [Fact (δ < 1)]
    {s : ℕ} (i : Fin (s + 1)) {T : Set (Fin (s + 1) → ℝ)} (hT : MeasurableSet T)
    (hsec : ∀ y : Fin s → ℝ, ∃ c : ℝ,
      {x | (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (x, y) ∈ T} ⊆ {c}) :
    Measure.pi (fun _ : Fin (s + 1) => pieceDensity δ) T = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) i
  have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (s + 1) => pieceDensity δ) i
  have hpre : MeasurableSet (e.symm ⁻¹' T) := e.symm.measurable hT
  have hcomp : (e.symm : _ → _) ∘ e = id := funext e.symm_apply_apply
  have hpres := hm.measure_preimage hpre.nullMeasurableSet
  change Measure.pi (fun _ : Fin (s + 1) => pieceDensity δ)
    (e ⁻¹' (e.symm ⁻¹' T)) = _ at hpres
  rw [← preimage_comp, hcomp, preimage_id] at hpres
  rw [hpres]
  rw [Measure.prod_apply_symm hpre]
  have hf : (fun y : Fin s → ℝ => pieceDensity δ {x | (x, y) ∈ e.symm ⁻¹' T}) = 0 := by
    funext y
    obtain ⟨c, hc⟩ := hsec y
    exact measure_mono_null hc (measure_singleton c)
  change (∫⁻ y : Fin s → ℝ, pieceDensity δ {x | (x, y) ∈ e.symm ⁻¹' T}
    ∂Measure.pi (fun _ : Fin s => pieceDensity δ)) = 0
  rw [hf]
  exact lintegral_zero

private theorem density_pi_sum_null (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)]
    (s : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Measure.pi (fun _ : Fin s => pieceDensity δ) {x | ∑ i, x i = c} = 0 := by
  cases s with
  | zero => simp [hc.symm]
  | succ s =>
    apply density_pi_null_sections (i := (0 : Fin (s + 1)))
    · exact measurableSet_eq_fun (by fun_prop) measurable_const
    · intro y
      refine ⟨c - ∑ j, y j, ?_⟩
      rintro x hx
      change (∑ i, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ)
        (0 : Fin (s + 1))).symm (x, y) i) = c at hx
      rw [Fin.sum_univ_succAbove _ (0 : Fin (s + 1))] at hx
      simp [MeasurableEquiv.piFinSuccAbove] at hx
      rw [mem_singleton_iff]
      linarith

private theorem density_pi_diagonal_null (δ : ℝ) [Fact (0 < δ)] [Fact (δ < 1)]
    (s : ℕ) :
    Measure.pi (fun _ : Fin s => pieceDensity δ) {x | ¬Function.Injective x} = 0 := by
  classical
  cases s with
  | zero => simp [Function.Injective]
  | succ s =>
    have hsub : {x : Fin (s + 1) → ℝ | ¬Function.Injective x} ⊆
        ⋃ i : Fin (s + 1), ⋃ j : {j : Fin (s + 1) // j ≠ i}, {x | x i = x j} := by
      intro x hx
      have hex : ∃ i j : Fin (s + 1), x i = x j ∧ i ≠ j := by
        change ¬Function.Injective x at hx
        simp only [Function.Injective, not_forall] at hx
        obtain ⟨i, j, he, hn⟩ := hx
        exact ⟨i, j, he, hn⟩
      obtain ⟨i, j, he, hn⟩ := hex
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨j, hn.symm⟩, he⟩⟩
    apply measure_mono_null hsub
    apply measure_iUnion_null
    intro i
    apply measure_iUnion_null
    intro j
    apply density_pi_null_sections (i := i)
    · exact measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j.val)
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq j.property
      refine fun y => ⟨y k, ?_⟩
      intro x hx
      change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) i).symm (x, y) i =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) i).symm (x, y) j at hx
      rw [← hk] at hx
      change Fin.insertNth (α := fun _ => ℝ) i x y i =
        Fin.insertNth (α := fun _ => ℝ) i x y (i.succAbove k) at hx
      simpa using hx

private theorem tuple_piece_sum {δ : ℝ} {N s : ℕ}
    (q : Fin s → ↥(largePrimes δ N)) :
    (∑ i, piece N (q i)) = piece N (∏ i, (q i : ℕ)) := by
  have hp (i : Fin s) : ((q i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (largePrime_prime (q i)).ne_zero
  change (∑ i, Real.log ((q i : ℕ) : ℝ) / Real.log (N : ℝ)) =
    Real.log ((∏ i, (q i : ℕ) : ℕ) : ℝ) / Real.log (N : ℝ)
  rw [← Finset.sum_div, Nat.cast_prod, Real.log_prod (fun i _ => hp i)]

private theorem tuple_prod_pos {δ : ℝ} {N s : ℕ} (q : Fin s → ↥(largePrimes δ N)) :
    0 < ∏ i, (q i : ℕ) :=
  Finset.prod_pos (fun i _ => (largePrime_prime (q i)).pos)

private theorem floorWeight_bounds {N P : ℕ} (hN : 0 < N) (hP : 0 < P) :
    (P : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ (↑(N / P : ℕ) : ℝ) / N ∧
      (↑(N / P : ℕ) : ℝ) / N ≤ (P : ℝ)⁻¹ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hdiv : ((N / P : ℕ) : ℝ) * P ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N P
  have hdiv' : (N : ℝ) < ((N / P : ℕ) : ℝ) * P + P := by
    have hm := Nat.mod_add_div N P
    rw [Nat.mul_comm P] at hm
    have hlt := Nat.mod_lt N hP
    have h : N < (N / P) * P + P := by omega
    exact_mod_cast h
  rw [inv_eq_one_div (P : ℝ), inv_eq_one_div (N : ℝ)]
  constructor
  · apply (le_div_iff₀ hNr).mpr
    field_simp
    nlinarith
  · exact (div_le_div_iff₀ hNr hPr).mpr (by simpa using hdiv)

private def sumClosed (s : ℕ) (t : ℝ) : Set (Fin s → ℝ) :=
  {x | ∑ i, x i ≤ t}

private def sumOpen (s : ℕ) (t : ℝ) : Set (Fin s → ℝ) :=
  {x | ∑ i, x i < t}

private def injectiveTuples (s : ℕ) : Set (Fin s → ℝ) :=
  {x | Function.Injective x}

private theorem sumClosed_isClosed (s : ℕ) (t : ℝ) : IsClosed (sumClosed s t) :=
  isClosed_le (by fun_prop) continuous_const

private theorem sumOpen_isOpen (s : ℕ) (t : ℝ) : IsOpen (sumOpen s t) :=
  isOpen_lt (by fun_prop) continuous_const

private theorem injectiveTuples_isOpen (s : ℕ) : IsOpen (injectiveTuples s) := by
  have h : injectiveTuples s =
      ⋂ i : Fin s, ⋂ j : Fin s, if i = j then univ else {x | x i ≠ x j} := by
    ext x
    simp only [injectiveTuples, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i j
      by_cases hij : i = j
      · simp [hij]
      · exact (by simpa [hij] using fun he => hij (h he))
    · intro h i j he
      by_contra hij
      simpa [hij, he] using h i j
  rw [h]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  split_ifs
  · exact isOpen_univ
  · exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

private theorem productWeight_eq {δ : ℝ} {N s : ℕ} (q : Fin s → ↥(largePrimes δ N)) :
    (∏ i, ENNReal.ofReal ((q i : ℕ) : ℝ)⁻¹) =
      ENNReal.ofReal (((∏ i, (q i : ℕ) : ℕ) : ℝ)⁻¹) := by
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => inv_nonneg.mpr (Nat.cast_nonneg _)

private theorem ennreal_floorWeight {N P : ℕ} (hN : 0 < N) :
    ((N / P : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) =
      ENNReal.ofReal ((↑(N / P : ℕ) : ℝ) / N) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN)]
  simp

private theorem restrict_finset_sum {X I : Type*} [MeasurableSpace X]
    (S : Finset I) (μ : I → Measure X) (E : Set X) :
    (∑ i ∈ S, μ i).restrict E = ∑ i ∈ S, (μ i).restrict E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Measure.restrict_add, ih, Finset.sum_insert hi]

private theorem divisorWeights_le {δ : ℝ} {N : ℕ} (hN : 1 < N) (s : ℕ) :
    divisorTupleWeights δ N s ≤
      (Measure.pi (fun _ : Fin s => primePieceMeasure δ N)).restrict (sumClosed s 1) := by
  classical
  rw [primeProduct_atomic, restrict_finset_sum]
  unfold divisorTupleWeights BinIntensitySpec.divisorTupleWeights
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hq : Function.Injective q
  · rw [ite_eq_left hq, Measure.restrict_smul, productWeight_eq, restrict_dirac]
    by_cases hP : (∏ i, (q i : ℕ)) ≤ N
    · have hmem : (fun i => piece N (q i)) ∈ sumClosed s 1 := by
        change (∑ i, piece N (q i)) ≤ 1
        rw [tuple_piece_sum]
        exact piece_le_of_le hN (tuple_prod_pos q) hP
      rw [ite_eq_left hmem, ennreal_floorWeight (by omega)]
      exact Measure.le_iff'.mpr (fun E => by
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact (floorWeight_bounds (by omega) (tuple_prod_pos q)).2)
    · rw [Nat.div_eq_of_lt (not_le.mp hP)]
      simp only [Nat.cast_zero, ENNReal.zero_div, zero_smul]
      exact bot_le
  · rw [ite_eq_right hq]
    exact bot_le

private theorem restrictedProduct_le_divisorWeights {δ t : ℝ} {N : ℕ}
    (hN : 1 < N) (s : ℕ) :
    ENNReal.ofReal (1 - (N : ℝ) ^ (t - 1)) •
      (Measure.pi (fun _ : Fin s => primePieceMeasure δ N)).restrict
        (sumOpen s t ∩ injectiveTuples s) ≤ divisorTupleWeights δ N s := by
  classical
  rw [primeProduct_atomic, restrict_finset_sum, Finset.smul_sum]
  unfold divisorTupleWeights BinIntensitySpec.divisorTupleWeights
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Measure.restrict_smul, restrict_dirac]
  by_cases hq : (fun i => piece N (q i)) ∈ sumOpen s t ∩ injectiveTuples s
  · rw [ite_eq_left hq]
    have hinj : Function.Injective q := fun i j hij => hq.2 (congrArg (piece N ∘ Subtype.val) hij)
    rw [ite_eq_left hinj, smul_smul, productWeight_eq, ennreal_floorWeight (by omega)]
    let P : ℕ := ∏ i, (q i : ℕ)
    have hP : 0 < P := tuple_prod_pos q
    have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
    have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
    have ht' : (∑ i, piece N (q i)) < t := hq.1
    rw [tuple_piece_sum] at ht'
    have hbound : (P : ℝ) ≤ (N : ℝ) ^ t :=
      (piece_le_iff_le_rpow hN hP t).mp ht'.le
    have hr : (N : ℝ) ^ (t - 1) = (N : ℝ) ^ t / (N : ℝ) := by
      rw [Real.rpow_sub (zero_lt_one.trans hNr), Real.rpow_one]
    have hcoef : (1 - (N : ℝ) ^ (t - 1)) * (P : ℝ)⁻¹ ≤
        (↑(N / P : ℕ) : ℝ) / N := by
      apply le_trans _ (floorWeight_bounds (by omega) hP).1
      rw [sub_mul, one_mul, sub_le_sub_iff_left, hr]
      rw [inv_eq_one_div (P : ℝ), inv_eq_one_div (N : ℝ)]
      field_simp
      exact hbound
    apply Measure.le_iff'.mpr
    intro E
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    rw [← ENNReal.ofReal_mul' (inv_nonneg.mpr hPr.le)]
    exact ENNReal.ofReal_le_ofReal hcoef
  · rw [ite_eq_right hq, smul_zero, smul_zero]
    exact bot_le

private theorem finite_self_eq_normalized {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : FiniteMeasure X) (E : Set X) :
    (μ : Measure X) E = (μ.mass : ℝ≥0∞) * (μ.normalize : Measure X) E := by
  nth_rw 1 [μ.self_eq_mass_smul_normalize]
  rfl

private theorem finiteMeasure_open_lower {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [Nonempty X] [HasOuterApproxClosed X]
    {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X} (h : Tendsto μ atTop (𝓝 ν))
    {U : Set X} (hU : IsOpen U) :
    (ν : Measure X) U ≤ atTop.liminf (fun N => (μ N : Measure X) U) := by
  by_cases hν : ν = 0
  · simp [hν]
  have hmass := ENNReal.tendsto_coe.mpr h.mass
  have hopens := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto h hν) hU
  rw [finite_self_eq_normalized]
  have hlim := ENNReal.le_liminf_mul (f := atTop)
    (u := fun N => ((μ N).mass : ℝ≥0∞))
    (v := fun N => ((μ N).normalize : Measure X) U)
  rw [hmass.liminf_eq] at hlim
  exact (mul_le_mul_right hopens _).trans (by
    change _ ≤ atTop.liminf (fun N => (μ N : Measure X) U)
    simp_rw [finite_self_eq_normalized (μ _) U]
    exact hlim)

private theorem finiteMeasure_of_closed_upper {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [Nonempty X] [HasOuterApproxClosed X]
    {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}
    (hm : Tendsto (fun N => (μ N).mass) atTop (𝓝 ν.mass))
    (hf : ∀ F : Set X, IsClosed F →
      atTop.limsup (fun N => (μ N : Measure X) F) ≤ (ν : Measure X) F) :
    Tendsto μ atTop (𝓝 ν) := by
  by_cases hν : ν = 0
  · subst ν
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass _ hm
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hmne : ν.mass ≠ 0 := (FiniteMeasure.mass_nonzero_iff _).mpr hν
  have hmass := ENNReal.tendsto_coe.mpr (hm.inv₀ hmne)
  have hconst : ((ν.mass⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp [hmne]
  have hg : ∀ᶠ N in atTop, 0 < (μ N).mass :=
    (tendsto_order.mp hm).1 0 (pos_iff_ne_zero.mpr hmne)
  have hnorm (m : FiniteMeasure X) (hn : m ≠ 0) :
      (m.normalize : Measure X) F =
        ((m.mass⁻¹ : ℝ≥0) : ℝ≥0∞) * (m : Measure X) F := by
    rw [m.toMeasure_normalize_eq_of_nonzero hn, Measure.coe_nnreal_smul_apply]
  rw [hnorm ν hν]
  calc
    _ = atTop.limsup (fun N => (((μ N).mass⁻¹ : ℝ≥0) : ℝ≥0∞) *
        ((μ N : Measure X) F)) := by
      apply limsup_congr
      filter_upwards [hg] with N hN
      exact hnorm _ ((FiniteMeasure.mass_nonzero_iff _).mp hN.ne')
    _ ≤ ((ν.mass⁻¹ : ℝ≥0) : ℝ≥0∞) * atTop.limsup (fun N => (μ N : Measure X) F) := by
      have h := ENNReal.limsup_mul_le' (f := atTop)
        (u := fun N => (((μ N).mass⁻¹ : ℝ≥0) : ℝ≥0∞))
        (v := fun N => (μ N : Measure X) F)
        (Or.inl (hmass.limsup_eq ▸ hconst))
        (Or.inl (hmass.limsup_eq ▸ ENNReal.coe_ne_top))
      rw [hmass.limsup_eq] at h
      exact h
    _ ≤ _ := mul_le_mul_right (hf F hF) _

private theorem sumOpen_inter_eq_mass_closed {δ : ℝ} [Fact (0 < δ)] [Fact (δ < 1)]
    (s : ℕ) (E : Set (Fin s → ℝ)) :
    Measure.pi (fun _ : Fin s => pieceDensity δ) (E ∩ sumClosed s 1) =
      Measure.pi (fun _ : Fin s => pieceDensity δ) (E ∩ sumOpen s 1) := by
  have hnull := density_pi_sum_null δ s (one_ne_zero : (1 : ℝ) ≠ 0)
  apply measure_congr
  have hAE : ∀ᵐ x ∂Measure.pi (fun _ : Fin s => pieceDensity δ),
      (∑ i, x i) ≠ (1 : ℝ) := compl_mem_ae_iff.mpr hnull
  filter_upwards [hAE] with x hx
  exact propext (and_congr_right (fun _ => ⟨fun h => lt_of_le_of_ne h hx, fun h => (show (∑ i, x i) < 1 from h).le⟩))

private theorem sumOpen_iUnion (s : ℕ) :
    (⋃ t : Iio (1 : ℝ), sumOpen s t) = sumOpen s 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
    exact (show ∑ i, x i < t from ht).trans t.property
  · intro hx
    obtain ⟨t, ht, ht'⟩ := exists_between (show ∑ i, x i < 1 from hx)
    exact Set.mem_iUnion.mpr ⟨⟨t, ht'⟩, ht⟩

private theorem divisorWeights_limit (δ : ℝ) (s : ℕ) [Fact (0 < δ)] [Fact (δ < 1)] :
    BinIntensitySpec.WeakLimit (fun N => divisorTupleWeights δ N s)
      (simplexIntensity δ s) := by
  classical
  let μ (N : ℕ) := productFinite s (primeFinite δ N)
  let ν := productFinite s (densityFinite δ)
  let limiting := ν.restrict (sumOpen s 1)
  have hprod : Tendsto μ atTop (𝓝 ν) := productFinite_limit δ s
  let κ (N : ℕ) : FiniteMeasure (Fin s → ℝ) :=
    ⟨divisorTupleWeights δ N s, ⟨by
      unfold divisorTupleWeights BinIntensitySpec.divisorTupleWeights
      simp only [Measure.finsetSum_apply, ENNReal.sum_lt_top]
      intros q _
      split_ifs
      · simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        by_cases hN : N = 0
        · subst N; simp
        · exact ENNReal.div_lt_top (by simp) (by exact_mod_cast hN)
      · simp⟩⟩
  have hupper (F : Set (Fin s → ℝ)) (hF : IsClosed F) :
      atTop.limsup (fun N => (κ N : Measure (Fin s → ℝ)) F) ≤ (limiting : Measure (Fin s → ℝ)) F := by
    calc
      _ ≤ atTop.limsup (fun N => (μ N : Measure (Fin s → ℝ)) (F ∩ sumClosed s 1)) := by
        refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
        have h := (Measure.le_iff'.mp (divisorWeights_le (δ := δ) hN s)) F
        rw [Measure.restrict_apply hF.measurableSet] at h
        exact h
      _ ≤ (ν : Measure (Fin s → ℝ)) (F ∩ sumClosed s 1) :=
        FiniteMeasure.limsup_measure_closed_le_of_tendsto hprod (hF.inter (sumClosed_isClosed _ _))
      _ = _ := by
        change _ = ((ν : Measure (Fin s → ℝ)).restrict (sumOpen s 1)) F
        rw [Measure.restrict_apply hF.measurableSet]
        exact sumOpen_inter_eq_mass_closed s F
  have hlower (t : Iio (1 : ℝ)) :
      (ν : Measure (Fin s → ℝ)) (sumOpen s t ∩ injectiveTuples s) ≤
        atTop.liminf (fun N => (κ N : Measure (Fin s → ℝ)) univ) := by
    let E := sumOpen s (t : ℝ) ∩ injectiveTuples s
    let c (N : ℕ) := ENNReal.ofReal (1 - (N : ℝ) ^ ((t : ℝ) - 1))
    have hcReal : Tendsto (fun N : ℕ => (N : ℝ) ^ ((t : ℝ) - 1)) atTop (𝓝 0) := by
      simpa only [neg_sub, Function.comp_def] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr t.property)).comp tendsto_natCast_atTop_atTop
    have hc : Tendsto c atTop (𝓝 1) := by
      simpa [c, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (1 - (0 : ℝ))).comp
        (tendsto_const_nhds.sub hcReal)
    have he := finiteMeasure_open_lower hprod ((sumOpen_isOpen s t).inter (injectiveTuples_isOpen s))
    calc
      _ ≤ atTop.liminf (fun N => (μ N : Measure (Fin s → ℝ)) E) := he
      _ ≤ atTop.liminf (fun N => c N * (μ N : Measure (Fin s → ℝ)) E) := by
        have hh := ENNReal.le_liminf_mul (f := atTop) (u := c)
          (v := fun N => (μ N : Measure (Fin s → ℝ)) E)
        rw [hc.liminf_eq, one_mul] at hh
        exact hh
      _ ≤ _ := by
        refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
        have h := (Measure.le_iff'.mp (restrictedProduct_le_divisorWeights (δ := δ) (t := t) hN s))
          univ
        rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
          univ_inter] at h
        exact h
  have hlower' : (limiting : Measure (Fin s → ℝ)) univ ≤ atTop.liminf (fun N => (κ N : Measure (Fin s → ℝ)) univ) := by
    change ((ν : Measure (Fin s → ℝ)).restrict (sumOpen s 1)) univ ≤ _
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hd : ∀ᵐ x ∂(ν : Measure (Fin s → ℝ)), x ∈ injectiveTuples s :=
      by
        have he : injectiveTuples s = {x : Fin s → ℝ | ¬Function.Injective x}ᶜ := by
          ext x; simp [injectiveTuples]
        rw [he]
        exact compl_mem_ae_iff.mpr (density_pi_diagonal_null δ s)
    rw [show (ν : Measure (Fin s → ℝ)) (sumOpen s 1) =
        (ν : Measure (Fin s → ℝ)) (sumOpen s 1 ∩ injectiveTuples s) from
      measure_congr (by filter_upwards [hd] with x hx; simp [hx])]
    rw [← sumOpen_iUnion s, Set.iUnion_inter]
    have hmono : Monotone (fun t : Iio (1 : ℝ) => sumOpen s (t : ℝ) ∩ injectiveTuples s) :=
      fun a b h x hx => ⟨(show ∑ i, x i < (a : ℝ) from hx.1).trans_le
        (show (a : ℝ) ≤ (b : ℝ) from h), hx.2⟩
    rw [hmono.measure_iUnion]
    exact iSup_le hlower
  have hm := tendsto_of_le_liminf_of_limsup_le hlower' (hupper univ isClosed_univ)
  have hm' : Tendsto (fun N => (κ N).mass) atTop (𝓝 limiting.mass) := by
    apply ENNReal.tendsto_coe.mp
    simpa only [FiniteMeasure.ennreal_mass] using hm
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (finiteMeasure_of_closed_upper hm' hupper)

theorem distinctTupleMeanLimit : BinIntensitySpec.distinctTupleMeanLimitStatement := by
  intro δ hδ hδ₁ s f
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  apply (divisorWeights_limit δ s f).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [distinctTupleMean_eq_divisorTupleWeights δ N s hN]

private def factorAt (n : ℕ) (i : Fin n.primeFactorsList.length) : ℕ :=
  n.primeFactorsList.get i

private theorem factorAt_mem (n : ℕ) (i : Fin n.primeFactorsList.length) :
    factorAt n i ∈ n.primeFactorsList := List.get_mem _ _

private theorem factorAt_prime (n : ℕ) (i : Fin n.primeFactorsList.length) :
    (factorAt n i).Prime :=
  Nat.prime_of_mem_primeFactorsList (factorAt_mem n i)

private theorem factorAt_prod (n : ℕ) (hn : n ≠ 0) :
    (∏ i, factorAt n i) = n := by
  rw [← List.prod_ofFn]
  change (List.ofFn n.primeFactorsList.get).prod = n
  rw [List.ofFn_get, Nat.prod_primeFactorsList hn]

private theorem factorAt_large {δ : ℝ} {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (i : Fin n.primeFactorsList.length) (hi : δ < piece N (factorAt n i)) :
    factorAt n i ∈ largePrimes δ N :=
  mem_largePrimes.mpr ⟨(Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList
    (factorAt_mem n i))).trans hnN, factorAt_prime n i, hi⟩

private theorem factorAt_injOn {δ : ℝ} {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hgood : ¬ ∃ p ∈ largePrimes δ N, p ^ 2 ∣ n) :
    Set.InjOn (factorAt n) {i | δ < piece N (factorAt n i)} := by
  classical
  intro i hi j _ he
  by_contra hij
  apply hgood
  refine ⟨factorAt n i, factorAt_large hn hnN i hi, ?_⟩
  have hd := Finset.prod_dvd_prod_of_subset {i, j} Finset.univ (factorAt n)
    (Finset.subset_univ _)
  simpa [Finset.prod_insert, hij, ← he, pow_two, factorAt_prod n hn.ne'] using hd

private def retainedPositions (δ : ℝ) (N n : ℕ) : Finset (Fin n.primeFactorsList.length) := by
  classical
  exact Finset.univ.filter (fun i => δ < piece N (factorAt n i))

private theorem retainedPositions_card {δ : ℝ} (hδ : 0 < δ) {N n : ℕ}
    (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N) :
    (retainedPositions δ N n).card ≤ ⌊δ⁻¹⌋₊ := by
  classical
  let S := retainedPositions δ N n
  have hmem (i) : i ∈ S ↔ δ < piece N (factorAt n i) := by
    simp [S, retainedPositions]
  have hnonneg (i) : 0 ≤ piece N (factorAt n i) := by
    have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
    have hp : 1 ≤ (factorAt n i : ℝ) := by exact_mod_cast (factorAt_prime n i).one_lt.le
    exact div_nonneg (Real.log_nonneg hp) (Real.log_pos hNr).le
  have hsum : ∑ i, piece N (factorAt n i) = piece N n := by
    change (∑ i, Real.log (factorAt n i : ℝ) / Real.log (N : ℝ)) =
      Real.log (n : ℝ) / Real.log (N : ℝ)
    rw [← Finset.sum_div, ← Real.log_prod, ← Nat.cast_prod, factorAt_prod n hn.ne']
    exact fun i _ => by exact_mod_cast (factorAt_prime n i).ne_zero
  have hk : (S.card : ℝ) * δ ≤ 1 := calc
    _ = ∑ _i ∈ S, δ := by simp
    _ ≤ ∑ i ∈ S, piece N (factorAt n i) :=
      Finset.sum_le_sum fun i hi => ((hmem i).mp hi).le
    _ ≤ ∑ i, piece N (factorAt n i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnonneg i)
    _ = piece N n := hsum
    _ ≤ 1 := piece_le_of_le hN hn hnN
  exact Nat.le_floor (by rw [inv_eq_one_div]; exact (le_div_iff₀ hδ).mpr hk)

private def retainedFactorTuples (δ : ℝ) (N s n : ℕ) :
    Finset (Fin s → Fin n.primeFactorsList.length) := by
  classical
  exact Finset.univ.filter
    (fun q => Function.Injective q ∧ ∀ i, q i ∈ retainedPositions δ N n)

private def retainedDivisorTuples (δ : ℝ) (N s n : ℕ) :
    Finset (Fin s → ↥(largePrimes δ N)) := by
  classical
  exact Finset.univ.filter
    (fun (q : Fin s → ↥(largePrimes δ N)) => Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n)

private theorem factorCount_sum (δ : ℝ) (N s n : ℕ) :
    factorTupleCount δ N s n =
      ∑ q ∈ retainedFactorTuples δ N s n, Measure.dirac (fun i => piece N (factorAt n (q i))) := by
  classical
  rw [retainedFactorTuples, Finset.sum_filter]
  unfold factorTupleCount BinIntensitySpec.factorTupleCount
  apply Finset.sum_congr rfl
  intro q _
  have h (i) : q i ∈ retainedPositions δ N n ↔ δ < piece N (factorAt n (q i)) := by
    simp [retainedPositions]
  by_cases hq : Function.Injective q ∧ ∀ i, δ < piece N (factorAt n (q i))
  · have hq' : Function.Injective q ∧ ∀ i, q i ∈ retainedPositions δ N n :=
      ⟨hq.1, fun i => (h i).mpr (hq.2 i)⟩
    rw [ite_eq_left (show Function.Injective q ∧
      ∀ i, δ < BinIntensitySpec.piece N (n.primeFactorsList.get (q i)) from hq), ite_eq_left hq']
    rfl
  · have hq' : ¬(Function.Injective q ∧ ∀ i, q i ∈ retainedPositions δ N n) :=
      fun ho => hq ⟨ho.1, fun i => (h i).mp (ho.2 i)⟩
    rw [ite_eq_right (show ¬(Function.Injective q ∧
      ∀ i, δ < BinIntensitySpec.piece N (n.primeFactorsList.get (q i))) from hq), ite_eq_right hq']

private theorem distinctCount_sum (δ : ℝ) (N s n : ℕ) :
    distinctTupleCount δ N s n =
      ∑ q ∈ retainedDivisorTuples δ N s n, Measure.dirac (fun i => piece N (q i)) := by
  classical
  simp only [distinctTupleCount, BinIntensitySpec.distinctTupleCount, retainedDivisorTuples,
    Finset.sum_filter]

private theorem count_eq_on_good {δ : ℝ} {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) (s : ℕ)
    (hgood : ¬ ∃ p ∈ largePrimes δ N, p ^ 2 ∣ n) :
    factorTupleCount δ N s n = distinctTupleCount δ N s n := by
  classical
  let S := retainedFactorTuples δ N s n
  let T := retainedDivisorTuples δ N s n
  have hS (q) : q ∈ S ↔ Function.Injective q ∧ ∀ i, δ < piece N (factorAt n (q i)) := by
    simp [S, retainedFactorTuples, retainedPositions]
  have hT (q) : q ∈ T ↔ Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n := by
    simp [T, retainedDivisorTuples]
  let mapQ (q) (hq : q ∈ S) (i : Fin s) : ↥(largePrimes δ N) :=
    ⟨factorAt n (q i), factorAt_large hn hnN (q i) (((hS q).mp hq).2 i)⟩
  have hval (q) (hq : q ∈ S) (i : Fin s) :
      (mapQ q hq i : ℕ) = factorAt n (q i) := rfl
  have hmap (q) (hq : q ∈ S) : mapQ q hq ∈ T := by
    apply (hT _).mpr
    refine ⟨fun i j he => ((hS q).mp hq).1
      (factorAt_injOn hn hnN hgood (((hS q).mp hq).2 i) (((hS q).mp hq).2 j)
        (congrArg Subtype.val he)), fun i => ?_⟩
    rw [hval q hq i]
    exact Nat.dvd_of_mem_primeFactorsList (factorAt_mem n (q i))
  have heq : (∑ q ∈ S, Measure.dirac (fun i => piece N (factorAt n (q i)))) =
      (∑ q ∈ T, Measure.dirac (fun i => piece N (q i))) := by
    refine Finset.sum_bij mapQ hmap (fun q hq q' hq' h => ?_) (fun q hq => ?_)
      (fun _ _ => rfl)
    · funext i
      exact factorAt_injOn hn hnN hgood (((hS q).mp hq).2 i) (((hS q').mp hq').2 i)
        (congrArg (fun r => (r i : ℕ)) h)
    · have hmem (i : Fin s) : (q i : ℕ) ∈ n.primeFactorsList :=
        (Nat.mem_primeFactorsList_iff_dvd hn.ne' (largePrime_prime (q i))).mpr (((hT q).mp hq).2 i)
      choose ix hix using (fun i => List.mem_iff_get.mp (hmem i))
      have hix' (i) : factorAt n (ix i) = (q i : ℕ) := hix i
      have hS' : ix ∈ S := (hS _).mpr ⟨fun i j he => ((hT q).mp hq).1
        (Subtype.ext ((hix' i).symm.trans ((congrArg (factorAt n) he).trans (hix' j)))),
        fun i => by rw [hix']; exact (mem_largePrimes.mp (q i).property).2.2⟩
      exact ⟨ix, hS', funext fun i => Subtype.ext (hix' i)⟩
  rw [factorCount_sum, distinctCount_sum]
  exact heq

private theorem card_retainedFactorTuples (δ : ℝ) (N s n : ℕ) :
    (retainedFactorTuples δ N s n).card ≤ (retainedPositions δ N n).card ^ s := by
  classical
  let S := retainedFactorTuples δ N s n
  let mapQ (q : ↥S) (i : Fin s) : ↥(retainedPositions δ N n) := by
    refine ⟨q.val i, ?_⟩
    have hq := q.property
    change q.val ∈ retainedFactorTuples δ N s n at hq
    exact (Finset.mem_filter.mp hq).2.2 i
  have hinj : Function.Injective mapQ := fun q r h => Subtype.ext
    (funext fun i => congrArg (fun g => (g i).val) h)
  simpa [Fintype.card_fun, S] using Fintype.card_le_of_injective mapQ hinj

private theorem card_retainedDivisorTuples_le (δ : ℝ) (N s n : ℕ) (hn : 0 < n) :
    (retainedDivisorTuples δ N s n).card ≤ (retainedFactorTuples δ N s n).card := by
  classical
  let D := {p : ↥(largePrimes δ N) // (p : ℕ) ∣ n}
  have hmem (p : D) : (p.val : ℕ) ∈ n.primeFactorsList :=
    (Nat.mem_primeFactorsList_iff_dvd hn.ne' (largePrime_prime p.val)).mpr p.property
  choose ix hix using (fun p => List.mem_iff_get.mp (hmem p))
  have hx (p : D) : factorAt n (ix p) = (p.val : ℕ) := hix p
  have hinj : Function.Injective ix := fun p q h =>
    Subtype.ext (Subtype.ext ((hx p).symm.trans ((congrArg (factorAt n) h).trans (hx q))))
  let S := retainedDivisorTuples δ N s n
  let T := retainedFactorTuples δ N s n
  let lift (q : ↥S) (i : Fin s) : D :=
    ⟨q.val i, (Finset.mem_filter.mp q.property).2.2 i⟩
  let mapQ (q : ↥S) : ↥T := by
    refine ⟨ix ∘ lift q, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i j he
      exact (Finset.mem_filter.mp q.property).2.1 (congrArg Subtype.val (hinj he))
    · intro i
      simp only [Function.comp_apply, retainedPositions, Finset.mem_filter, Finset.mem_univ,
        true_and, hx]
      exact (mem_largePrimes.mp (q.val i).property).2.2
  have hmap : Function.Injective mapQ := fun q r h => Subtype.ext
    (funext fun i => congrArg Subtype.val (hinj (congrArg (fun t : ↥T => t.val i) h)))
  simpa [S, T] using Fintype.card_le_of_injective mapQ hmap

private theorem finite_dirac_sum {X I : Type*} [MeasurableSpace X]
    (S : Finset I) (x : I → X) : IsFiniteMeasure (∑ i ∈ S, Measure.dirac (x i)) := by
  refine ⟨?_⟩
  simp [Measure.finsetSum_apply]

private theorem realMass_dirac_sum {X I : Type*} [MeasurableSpace X]
    (S : Finset I) (x : I → X) :
    (∑ i ∈ S, Measure.dirac (x i)).real univ = (S.card : ℝ) := by
  simp [Measure.real, Measure.finsetSum_apply]

private instance factorCount_finite (δ : ℝ) (N s n : ℕ) :
    IsFiniteMeasure (factorTupleCount δ N s n) := by
  rw [factorCount_sum]
  exact finite_dirac_sum _ _

private instance distinctCount_finite (δ : ℝ) (N s n : ℕ) :
    IsFiniteMeasure (distinctTupleCount δ N s n) := by
  rw [distinctCount_sum]
  exact finite_dirac_sum _ _

private theorem test_bound_on_counts {δ : ℝ} (hδ : 0 < δ) {N n : ℕ}
    (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N) (s : ℕ) (f : (Fin s → ℝ) →ᵇ ℝ) :
    ‖∫ x, f x ∂factorTupleCount δ N s n‖ + ‖∫ x, f x ∂distinctTupleCount δ N s n‖ ≤
      2 * ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s := by
  have hfac : (factorTupleCount δ N s n).real univ ≤ (⌊δ⁻¹⌋₊ : ℝ) ^ s := by
    rw [factorCount_sum, realMass_dirac_sum]
    exact_mod_cast (card_retainedFactorTuples δ N s n).trans
      (Nat.pow_le_pow_left (retainedPositions_card hδ hN hn hnN) _)
  have hdis : (distinctTupleCount δ N s n).real univ ≤ (factorTupleCount δ N s n).real univ := by
    rw [distinctCount_sum, factorCount_sum, realMass_dirac_sum, realMass_dirac_sum]
    exact_mod_cast card_retainedDivisorTuples_le δ N s n hn
  have htest (μ : Measure (Fin s → ℝ)) [IsFiniteMeasure μ] :
      ‖∫ x, f x ∂μ‖ ≤ ‖f‖ * μ.real univ := by
    simpa [mul_comm] using (norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ f.norm_coe_le_norm))
  calc
    _ ≤ ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s + ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s :=
      add_le_add ((htest _).trans (mul_le_mul_of_nonneg_left hfac (norm_nonneg _)))
        ((htest _).trans (mul_le_mul_of_nonneg_left (hdis.trans hfac) (norm_nonneg _)))
    _ = _ := by ring

private theorem test_mean_difference {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 < N)
    (s : ℕ) (f : (Fin s → ℝ) →ᵇ ℝ) :
    ‖(∫ x, f x ∂factorTupleMean δ N s) - (∫ x, f x ∂distinctTupleMean δ N s)‖ ≤
      (2 * ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s) * repeatedLargePrimeProbability δ N := by
  classical
  let S := Finset.Icc 1 N
  let B := S.filter (fun n => ∃ p ∈ largePrimes δ N, p ^ 2 ∣ n)
  let g (n : ℕ) := (∫ x, f x ∂factorTupleCount δ N s n) -
    (∫ x, f x ∂distinctTupleCount δ N s n)
  have hzero (n : ℕ) (hn : n ∈ S) (hnb : n ∉ B) : g n = 0 := by
    have hn' := Finset.mem_Icc.mp hn
    have hgood : ¬ ∃ p ∈ largePrimes δ N, p ^ 2 ∣ n :=
      fun h => hnb (Finset.mem_filter.mpr ⟨hn, h⟩)
    dsimp only [g]
    rw [count_eq_on_good hn'.1 hn'.2 s hgood, sub_self]
  have hsplit : ∑ n ∈ B, g n = ∑ n ∈ S, g n :=
    Finset.sum_subset (Finset.filter_subset _ _) hzero
  unfold factorTupleMean BinIntensitySpec.factorTupleMean distinctTupleMean
    BinIntensitySpec.distinctTupleMean
  rw [integral_smul_measure, integral_smul_measure,
    integral_finsetSum_measure (fun n _ => f.integrable (μ := factorTupleCount δ N s n)),
    integral_finsetSum_measure (fun n _ => f.integrable (μ := distinctTupleCount δ N s n)),
    ← smul_sub, ← Finset.sum_sub_distrib]
  change ‖((N : ℝ≥0∞)⁻¹).toReal • ∑ n ∈ S, g n‖ ≤ _
  rw [← hsplit, norm_smul]
  change ‖((N : ℝ≥0∞)⁻¹).toReal‖ * ‖∑ n ∈ B, g n‖ ≤
    (2 * ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s) * (B.card / (N : ℝ))
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (N : ℝ)⁻¹ * (∑ n ∈ B, ‖g n‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * (∑ _n ∈ B, 2 * ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact (norm_sub_le _ _).trans (test_bound_on_counts hδ hN hn'.1 hn'.2 s f)
    _ = _ := by simp [div_eq_mul_inv]; ring

theorem factorTupleMeanLimit : BinIntensitySpec.factorTupleMeanLimitStatement := by
  intro δ hδ hδ₁ s f
  have hdiff : Tendsto (fun N => (∫ x, f x ∂factorTupleMean δ N s) -
      (∫ x, f x ∂distinctTupleMean δ N s)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (g := fun N => (2 * ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s) *
      repeatedLargePrimeProbability δ N) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      exact test_mean_difference hδ hN s f
    · simpa only [mul_zero] using
        (repeatedLargePrimeProbabilityLimit δ hδ hδ₁).const_mul (2 * ‖f‖ * (⌊δ⁻¹⌋₊ : ℝ) ^ s)
  simpa only [zero_add, sub_add_cancel] using hdiff.add (distinctTupleMeanLimit δ hδ hδ₁ s f)

end

end ShiftLimits.BinIntensity
