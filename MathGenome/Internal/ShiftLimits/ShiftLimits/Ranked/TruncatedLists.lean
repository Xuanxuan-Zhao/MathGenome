import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.TruncatedLists
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.JointCounts
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Order.Interval.Set.Union
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Metric
open scoped BigOperators ENNReal Topology BoundedContinuousFunction

namespace ShiftLimits.Ranked.TruncatedLists

open MarksSpec ListsSpec BinLawsSpec BinIntensitySpec
open CountTightnessSpec (countLaw)

noncomputable section

abbrev finiteLaw := @TruncatedListsSpec.finiteLaw
abbrev limitLaw := @TruncatedListsSpec.limitLaw

open private mem_largePrimes rpow_lt_largePrime primeFinite densityFinite primeFinite_limit
  piece_le_of_le from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity
open private measurable_stickBinCounts from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws
open private countLaw_apply from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.CountTightness

/- Restrict the prime bins to the sampling cutoff. -/
private def primeBins {r : ℕ} (δ : ℝ) (B : Fin r → Set ℝ) (N : ℕ) (i : Fin r) :
    Finset ℕ := by
  classical
  exact (largePrimes δ N).filter (fun p => piece N p ∈ B i)

private theorem mem_primeBins {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) {N : ℕ} {i : Fin r} {p : ℕ} :
    p ∈ primeBins δ B N i ↔ p ≤ N ∧ p.Prime ∧ piece N p ∈ B i := by
  classical
  simp only [primeBins, Finset.mem_filter, mem_largePrimes]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
    fun h => ⟨⟨h.1, h.2.1, (hB.1 i h.2.2).1⟩, h.2.2⟩⟩

private theorem reciprocalMass_largePrimes_bounded {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ C : ℝ, ∀ N : ℕ, reciprocalPrimeMass (largePrimes δ N) ≤ C := by
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  have hmass (N : ℕ) : reciprocalPrimeMass (largePrimes δ N) = (primeFinite δ N).mass := by
    change (∑ p ∈ largePrimes δ N, (1 : ℝ) / (p : ℝ)) =
      (primePieceMeasure δ N univ).toReal
    rw [primePieceMeasure, Measure.finsetSum_apply _ _ _]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp [one_div]
  have ht : Tendsto (fun N => reciprocalPrimeMass (largePrimes δ N)) atTop
      (𝓝 ((densityFinite δ).mass : ℝ)) := by
    simp only [hmass]
    exact NNReal.continuous_coe.continuousAt.tendsto.comp
      ((FiniteMeasure.continuous_mass.tendsto _).comp (primeFinite_limit δ))
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).bddAbove
  exact ⟨C, fun N => hC (mem_range_self N)⟩

private def binCountData {r : ℕ} {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) {B : Fin r → Set ℝ} (hB : IsBinning δ B) :
    CountData N r where
  threshold j := ((N j : ℕ) : ℝ) ^ δ
  bins j := primeBins δ B (N j)
  cutoff_tendsto := hN
  threshold_tendsto :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp hN)
  disjoint_bins j a b hab := by
    refine Finset.disjoint_left.mpr fun p ha hb => ?_
    exact Set.disjoint_left.mp (hB.2.1 hab)
      ((mem_primeBins hB).mp ha).2.2 ((mem_primeBins hB).mp hb).2.2
  prime_mem j a p hp := by
    classical
    obtain ⟨hpN, hpprime, _⟩ := (mem_primeBins hB).mp hp
    exact ⟨hpprime, rpow_lt_largePrime (hpprime.one_lt.trans_le hpN)
      (Finset.mem_filter.mp hp).1, hpN⟩
  mass_bounded := by
    classical
    obtain ⟨C, hC⟩ := reciprocalMass_largePrimes_bounded hδ hδ₁
    refine ⟨C, fun j => le_trans ?_ (hC (N j))⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp ha).1
    · exact fun p _ _ => by positivity

private theorem countVector_primeBins {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    countVector (primeBins δ B N) n = primeBinCounts B N n := by
  classical
  funext i
  change (∑ p ∈ primeBins δ B N i, if p ∣ n then 1 else 0) = _
  rw [← Finset.card_filter]
  unfold BinLawsSpec.primeBinCounts
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_primeBins hB, Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨_, hpp, hpB⟩, hpd⟩ => ⟨⟨hpp, hpd, hn.ne'⟩, hpB⟩,
    fun ⟨⟨hpp, hpd, _⟩, hpB⟩ => ⟨⟨(Nat.le_of_dvd hn hpd).trans hnN, hpp, hpB⟩, hpd⟩⟩

private theorem countLaw_pointMass {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (N : ℕ+) (x : PrimeCountVector r) :
    (countLaw N (primeBins δ B N) : Measure _).real {x} = primePointMass B x N := by
  classical
  rw [measureReal_def, countLaw_apply, ENNReal.toReal_ofReal (by
    unfold CountTightnessSpec.prefixMean
    positivity)]
  unfold CountTightnessSpec.prefixMean primePointMass
  congr 1
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp hn
  dsimp only
  rw [countVector_primeBins hB hn₁ hnN]
  simp

private def binLimit {r : ℕ} (B : Fin r → Set ℝ) :
    ProbabilityMeasure (PrimeCountVector r) :=
  poissonDirichletOne.map (stickBinCounts B)

private theorem integral_countBox {r : ℕ} (K : ℕ)
    (μ : ProbabilityMeasure (PrimeCountVector r)) (f : PrimeCountVector r →ᵇ ℝ)
    (hμ : ∀ᵐ x ∂(μ : Measure (PrimeCountVector r)), ∀ i, x i ≤ K) :
    (∫ x, f x ∂(μ : Measure _)) =
      ∑ x ∈ (Finset.univ : Finset (Fin r → Fin (K + 1))).image
        (fun y i => (y i : ℕ)), (μ : Measure _).real {x} * f x := by
  classical
  let S : Finset (PrimeCountVector r) :=
    (Finset.univ : Finset (Fin r → Fin (K + 1))).image (fun y i => (y i : ℕ))
  have hS : ∀ᵐ x ∂(μ : Measure _), x ∈ (S : Set (PrimeCountVector r)) := by
    filter_upwards [hμ] with x hx
    exact Finset.mem_image.mpr ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hx i)⟩, by simp, rfl⟩
  change _ = ∑ x ∈ S, _
  have hi : Integrable f (μ : Measure (PrimeCountVector r)) :=
    BoundedContinuousFunction.integrable (μ : Measure (PrimeCountVector r)) f
  calc
    _ = ∫ x in S, f x ∂(μ : Measure (PrimeCountVector r)) :=
      congrArg (fun m : Measure (PrimeCountVector r) => ∫ x, f x ∂m)
        (Measure.restrict_eq_self_of_ae_mem hS).symm
    _ = _ := setIntegral_finset S hi.integrableOn

/- Bounded bin counts reduce the weak convergence test to a finite sum. -/
private theorem countLaw_converges {r : ℕ} {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) {B : Fin r → Set ℝ} (hB : IsBinning δ B) :
    ProcessSpec.WeakConverges atTop (fun j => countLaw (N j) (primeBins δ B (N j)))
      (binLimit B) := by
  classical
  obtain ⟨hprime, hstick, hpoint⟩ := BinLaws.binLaws δ r B hδ hδ₁ hB
  let K := ⌊δ⁻¹⌋₊
  have hBinMeas := measurable_stickBinCounts hB
  have hstick' : ∀ᵐ x ∂(binLimit B : Measure (PrimeCountVector r)), ∀ i, x i ≤ K :=
    (ae_map_iff hBinMeas.aemeasurable (MeasurableSet.of_discrete)).mpr hstick
  have hprime' (j : ℕ) (hj : 1 < (N j : ℕ)) :
      ∀ᵐ x ∂(countLaw (N j) (primeBins δ B (N j)) : Measure (PrimeCountVector r)), ∀ i, x i ≤ K := by
    rw [ae_iff, countLaw_apply]
    unfold CountTightnessSpec.prefixMean
    rw [Finset.sum_eq_zero, zero_div, ENNReal.ofReal_zero]
    intro n hn
    obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp hn
    have h := hprime (N j) n hj hn₁ hnN
    rw [countVector_primeBins hB hn₁ hnN]
    simp [h, K]
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [integral_countBox K (binLimit B) f hstick']
  refine Tendsto.congr' (f₁ := fun j => ∑ x ∈ (Finset.univ :
    Finset (Fin r → Fin (K + 1))).image (fun y i => (y i : ℕ)),
    (countLaw (N j) (primeBins δ B (N j)) : Measure _).real {x} * f x) ?_ ?_
  · filter_upwards [hN.eventually (eventually_ge_atTop 2)] with j hj
    exact (integral_countBox K _ f (hprime' j hj)).symm
  · apply tendsto_finsetSum
    intro x _
    simp only [countLaw_pointMass hB]
    have hmap : (binLimit B : Measure _).real {x} = stickPointMass B x := by
      rw [measureReal_def, binLimit, ProbabilityMeasure.map_apply' _ hBinMeas.aemeasurable
        (measurableSet_singleton x)]
      rfl
    rw [hmap]
    exact ((hpoint x).comp hN).mul tendsto_const_nhds

open private finiteMarginal_processLaw finiteMarginal_limitLaw from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.JointCounts

private theorem markedBins_converge {r d : ℕ} {N : ℕ → ℕ+} (M : MarkData N d)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) {B : Fin r → Set ℝ} (hB : IsBinning δ B)
    (H : Finset ℤ) (outside : ℕ → ℤ → PrimeCountVector r × MarkVector d) :
    ProcessSpec.WeakConverges atTop
      (fun j => FiniteCountsSpec.finiteLaw (N j) (primeBins δ B (N j))
        (M.marks j) (outside j) H)
      (FiniteCountsSpec.limitLaw H (binLimit B) M.covariance) := by
  let C := binCountData M.cutoff_tendsto hδ hδ₁ hB
  have hj := Counts.JointCounts.jointCounts_convergence C M outside (binLimit B)
    (countLaw_converges M.cutoff_tendsto hδ hδ₁ hB)
  have hproj := (weakConverges_iff_finiteMarginals _ _).mp hj H
  simpa only [finiteMarginal_processLaw, finiteMarginal_limitLaw, C, binCountData] using hproj

open private lengthSequence_norm_eq_tsum_abs from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.RankMeasurable

private def meshEdge (δ : ℝ) (r k : ℕ) : ℝ :=
  δ + (k : ℝ) * ((1 - δ) / r)

private def meshBins (δ : ℝ) (r : ℕ) (i : Fin r) : Set ℝ :=
  Ioc (meshEdge δ r i) (meshEdge δ r (i + 1 : ℕ))

private theorem meshEdge_mono {δ : ℝ} (hδ₁ : δ ≤ 1) (r : ℕ) :
    Monotone (meshEdge δ r) := by
  intro i j hij
  unfold meshEdge
  gcongr

private theorem meshEdge_last (δ : ℝ) {r : ℕ} (hr : 0 < r) : meshEdge δ r r = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  unfold meshEdge
  field_simp
  ring

private theorem meshBins_isBinning {δ : ℝ} (hδ₁ : δ < 1) {r : ℕ} (hr : 0 < r) :
    IsBinning δ (meshBins δ r) := by
  have hm := meshEdge_mono hδ₁.le r
  have hzero : meshEdge δ r 0 = δ := by simp [meshEdge]
  refine ⟨fun j _ hx => ⟨?_, ?_⟩, ?_, fun j => ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · exact (hzero ▸ hm (Nat.zero_le j.val)).trans_lt hx.1
  · exact hx.2.trans ((hm j.isLt).trans_eq (meshEdge_last δ hr))
  · apply Pairwise.of_lt
    intro a b hab
    apply Set.disjoint_left.mpr
    intro t ha hb
    exact hb.1.not_ge (ha.2.trans (hm (Nat.succ_le_of_lt hab)))

/-- The bins at and to the right of an edge cover the tail of the retained interval. -/
private theorem meshBins_tail {δ : ℝ} (hδ₁ : δ < 1) {r k : ℕ} (hr : 0 < r)
    (hk : k ≤ r) :
    Ioc (meshEdge δ r k) 1 =
      ⋃ i : {i : Fin r // k ≤ i.val}, meshBins δ r i.val := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hlast : meshEdge δ r (k + (r - k)) = 1 := by
      rw [Nat.add_sub_of_le hk, meshEdge_last δ hr]
    rw [← hlast] at hx
    have hh := Ioc_subset_biUnion_Ioc (r - k) (fun m => meshEdge δ r (k + m))
    have hhx := hh (by simpa only [Nat.add_zero] using hx)
    simp only [mem_iUnion, Finset.mem_range] at hhx ⊢
    obtain ⟨m, hm, hx'⟩ := hhx
    refine ⟨⟨⟨k + m, by omega⟩, Nat.le_add_right k m⟩, ?_⟩
    simpa only [meshBins, Nat.add_assoc] using hx'
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hm := meshEdge_mono hδ₁.le r
    exact ⟨(hm i.property).trans_lt hi.1,
      hi.2.trans ((hm i.val.isLt).trans_eq (meshEdge_last δ hr))⟩

private theorem above_of_antitone {a : LengthSequence} (ha : Antitone a)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t < a k ↔ k < {i | t < a i}.ncard := by
  have hf := finite_lengthIndices_above (lp.memℓp a) ht
  constructor
  · intro h
    have hsub : (↑(Finset.range (k + 1)) : Set ℕ) ⊆ {i | t < a i} := by
      intro i hi
      exact h.trans_le (ha (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    have hh := Set.ncard_le_ncard hsub hf
    simpa only [Set.ncard_coe_finset, Finset.card_range, Nat.succ_le_iff] using hh
  · contrapose!
    intro h
    have hsub : {i | t < a i} ⊆ (↑(Finset.range k) : Set ℕ) := by
      intro i hi
      exact Finset.mem_range.mpr (lt_of_not_ge fun hki => hi.not_ge ((ha hki).trans h))
    simpa only [Set.ncard_coe_finset, Finset.card_range] using
      Set.ncard_le_ncard hsub (Finset.range k).finite_toSet

private theorem meshTail_count {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) {r k : ℕ}
    (hr : 0 < r) (hk : k ≤ r) (a : LengthSequence) (ha : ∀ i, a i ≤ 1) :
    {i | meshEdge δ r k < a i}.ncard =
      ∑ j : {j : Fin r // k ≤ j.val}, stickBinCounts (meshBins δ r) a j.val := by
  classical
  have hB := meshBins_isBinning hδ₁ hr
  have hset : {i | meshEdge δ r k < a i} =
      ⋃ j : {j : Fin r // k ≤ j.val}, {i | a i ∈ meshBins δ r j.val} := by
    ext i
    rw [mem_iUnion]
    have he : (∃ j : {j : Fin r // k ≤ j.val}, a i ∈ meshBins δ r j.val) ↔
        a i ∈ ⋃ j : {j : Fin r // k ≤ j.val}, meshBins δ r j.val := mem_iUnion.symm
    change (meshEdge δ r k < a i ↔ ∃ j : {j : Fin r // k ≤ j.val},
      a i ∈ meshBins δ r j.val)
    rw [he]
    rw [← meshBins_tail hδ₁ hr hk]
    exact ⟨fun h => ⟨h, ha i⟩, fun h => h.1⟩
  rw [hset, Set.ncard_iUnion_of_finite]
  · simp [stickBinCounts, finsum_eq_sum_of_fintype]
  · exact fun j => (finite_lengthIndices_above (lp.memℓp a) hδ).subset
      (fun i hi => (hB.1 j.val hi).1)
  · intro i j hij
    exact Set.disjoint_left.mpr fun n hi hj =>
      Set.disjoint_left.mp (hB.2.1 (Subtype.val_injective.ne hij)) hi hj

private def GoodList (a : LengthSequence) : Prop :=
  (∀ i, 0 ≤ a i) ∧ Antitone a ∧ (∑' i, a i) ≤ 1

private theorem GoodList.entry_le_one {a : LengthSequence} (ha : GoodList a) (i : ℕ) :
    a i ≤ 1 :=
  ((lp.memℓp a).summable_of_one.le_tsum i (fun j _ => ha.1 j)).trans ha.2.2

private theorem GoodList.retained_count {a : LengthSequence}
    (ha : GoodList a) {δ : ℝ} (hδ : 0 < δ) : ({i | δ < a i}.ncard : ℝ) ≤ 1 / δ :=
  (retainedLengths_card_le (fun i => a i) δ (lp.memℓp a) ha.1 ha.2.2 hδ).2

/- A bin count vector determines the bin of each retained rank. The cumulative
counts at the two edges identify that rank even when entries are tied. -/
private theorem trunc_dist_of_same_bins {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {r : ℕ} (hr : 0 < r) {a b : LengthSequence} (ha : GoodList a) (hb : GoodList b)
    (heq : stickBinCounts (meshBins δ r) a = stickBinCounts (meshBins δ r) b) :
    ‖truncateLengths δ a - truncateLengths δ b‖ ≤ ((1 - δ) / r) / δ := by
  let w := (1 - δ) / (r : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hm := meshEdge_mono hδ₁.le r
  have hzero : meshEdge δ r 0 = δ := by simp [meshEdge]
  have ht (k : ℕ) : 0 < meshEdge δ r k := hδ.trans_le (hzero.symm.trans_le (hm (Nat.zero_le k)))
  have he (k : ℕ) (hk : k ≤ r) (i : ℕ) :
      meshEdge δ r k < a i ↔ meshEdge δ r k < b i := by
    rw [above_of_antitone ha.2.1 (ht k), above_of_antitone hb.2.1 (ht k),
      meshTail_count hδ hδ₁ hr hk a ha.entry_le_one,
      meshTail_count hδ hδ₁ hr hk b hb.entry_le_one, heq]
  have hcut (i : ℕ) : δ < a i ↔ δ < b i := hzero ▸ he 0 (Nat.zero_le r) i
  let n := {i | δ < a i}.ncard
  rw [lengthSequence_norm_eq_tsum_abs]
  simp only [lp.coeFn_sub, Pi.sub_apply]
  rw [tsum_eq_sum (s := Finset.range n) (by
    intro i hi
    have h : ¬ δ < a i := mt (above_of_antitone ha.2.1 hδ i).mp (by simpa [n] using hi)
    rw [truncateLengths_apply, truncateLengths_apply, ite_eq_right h, ite_eq_right (mt (hcut i).mpr h)]
    simp)]
  calc
    _ ≤ ∑ i ∈ Finset.range n, w := by
      apply Finset.sum_le_sum
      intro i hi
      have hia : δ < a i := (above_of_antitone ha.2.1 hδ i).mpr (Finset.mem_range.mp hi)
      have hib := (hcut i).mp hia
      rw [truncateLengths_apply, truncateLengths_apply, ite_eq_left hia, ite_eq_left hib]
      have hmem : a i ∈ Ioc (meshEdge δ r 0) 1 := ⟨hzero.trans_lt hia, ha.entry_le_one i⟩
      rw [meshBins_tail hδ₁ hr (Nat.zero_le r)] at hmem
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      have hb₁ := (he j.val j.val.isLt.le i).mp hj.1
      have hb₂ := le_of_not_gt (mt (he (j.val + 1 : ℕ) j.val.isLt i).mpr hj.2.not_gt)
      have hwidth : meshEdge δ r (j.val + 1 : ℕ) - meshEdge δ r j.val = w := by
        simp [meshEdge, w, Nat.cast_add]
        ring
      exact abs_le.mpr ⟨by linarith [hj.1, hj.2], by linarith [hj.1, hj.2]⟩
    _ = (n : ℝ) * w := by simp
    _ ≤ 1 / δ * w := mul_le_mul_of_nonneg_right (ha.retained_count hδ) hw
    _ = w / δ := by ring

/- Every realizable count vector has a common representative for both laws. -/
private def decode (δ : ℝ) (r : ℕ) (c : PrimeCountVector r) : LengthSequence := by
  classical
  exact if h : ∃ a : LengthSequence, GoodList a ∧ stickBinCounts (meshBins δ r) a = c then
    truncateLengths δ h.choose else 0

private theorem decode_dist {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {r : ℕ} (hr : 0 < r) {a : LengthSequence} (ha : GoodList a) :
    ‖truncateLengths δ a - decode δ r (stickBinCounts (meshBins δ r) a)‖ ≤
      ((1 - δ) / r) / δ := by
  have hex : ∃ b : LengthSequence,
      GoodList b ∧ stickBinCounts (meshBins δ r) b = stickBinCounts (meshBins δ r) a :=
    ⟨a, ha, rfl⟩
  rw [decode, dite_eq_left hex]
  exact trunc_dist_of_same_bins hδ hδ₁ hr ha hex.choose_spec.1 hex.choose_spec.2.symm

private instance lengthSequenceSeparable : SeparableSpace LengthSequence := by
  classical
  let approx (s : Finset ℕ) (x : s → ℝ) : LengthSequence :=
    ∑ i : s, lp.single 1 i.val (x i)
  let S : Set LengthSequence := ⋃ s : Finset ℕ, Set.range (approx s)
  have hS : IsSeparable S := by
    apply isSeparable_iUnion.mpr
    intro s
    exact isSeparable_range
      (by
        unfold approx
        exact continuous_finsetSum _ fun i _ =>
          (lp.singleContinuousAddMonoidHom (fun _ : ℕ => ℝ) 1 i.val).continuous.comp
            (continuous_apply i))
  rw [← isSeparable_univ_iff]
  have hDense : Dense S := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (by simp : (1 : ℝ≥0∞) ≠ ⊤) x)
    apply Eventually.of_forall
    intro s
    exact mem_iUnion.mpr ⟨s, ⟨fun i => x i, by
      exact Finset.sum_attach s (fun i => lp.single 1 i (x i))⟩⟩
  rw [← hDense.closure_eq]
  exact hS.closure

private def factorPiece (N n i : ℕ) : ℝ :=
  (n.primeFactorsList[i]?.map (fun p => Real.log (p : ℝ) / Real.log (N : ℝ))).getD 0

private theorem factorPiece_of_lt {N n i : ℕ} (hi : i < n.primeFactorsList.length) :
    factorPiece N n i = piece N n.primeFactorsList[i] := by
  simp [factorPiece, piece, List.getElem?_eq_getElem hi]

private theorem factorPiece_of_ge {N n i : ℕ} (hi : n.primeFactorsList.length ≤ i) :
    factorPiece N n i = 0 := by
  simp [factorPiece, List.getElem?_eq_none_iff.mpr hi]

private theorem factorPiece_nonneg (N n i : ℕ) : 0 ≤ factorPiece N n i := by
  by_cases hi : i < n.primeFactorsList.length
  · rw [factorPiece_of_lt hi, piece]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast
      (Nat.prime_of_mem_primeFactorsList (List.getElem_mem hi)).one_lt.le))
      (Real.log_natCast_nonneg N)
  · simp [factorPiece_of_ge (Nat.le_of_not_gt hi)]

private theorem factorPiece_memℓp (N n : ℕ) : Memℓp (factorPiece N n) 1 := by
  apply memℓp_gen
  exact summable_of_ne_finset_zero (s := Finset.range n.primeFactorsList.length) fun i hi => by
    rw [factorPiece_of_ge (Nat.le_of_not_gt (Finset.mem_range.not.mp hi))]
    simp

private theorem sum_factorPiece {N n : ℕ} (hn : 0 < n) :
    (∑' i, factorPiece N n i) = piece N n := by
  rw [tsum_eq_sum (s := Finset.range n.primeFactorsList.length)
    (fun i hi => factorPiece_of_ge (Nat.le_of_not_gt (Finset.mem_range.not.mp hi)))]
  rw [← Fin.sum_univ_eq_sum_range (n := n.primeFactorsList.length) (factorPiece N n)]
  simp only [factorPiece_of_lt (Fin.isLt _), piece, ← Finset.sum_div]
  congr 1
  rw [← List.sum_ofFn]
  have hl : (List.ofFn fun i : Fin n.primeFactorsList.length =>
    Real.log (n.primeFactorsList[i.val] : ℝ)) =
      (n.primeFactorsList.map Nat.cast).map Real.log := by
    apply List.ext_getElem <;> simp
  rw [hl, ← Real.log_list_prod]
  · congr 1
    simpa using congrArg (fun k : ℕ => (k : ℝ)) (Nat.prod_primeFactorsList hn.ne')
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).ne_zero

private theorem goodList_primeFactorLengthsAt {N n : ℕ} (hN : 1 < N) (hn : 0 < n)
    (hnN : n ≤ N) : GoodList (primeFactorLengthsAt N n) := by
  change GoodList (rankedLengths (factorPiece N n))
  refine ⟨rankedLengths_nonneg (factorPiece_memℓp N n) (factorPiece_nonneg N n),
    rankedLengths_antitone (factorPiece_memℓp N n) (factorPiece_nonneg N n), ?_⟩
  rw [tsum_rankedLengths (factorPiece_memℓp N n) (factorPiece_nonneg N n), sum_factorPiece hn]
  exact piece_le_of_le hN hn hnN

private def Repeated (δ : ℝ) (N n : ℕ) : Prop :=
  ∃ p ∈ largePrimes δ N, p ^ 2 ∣ n

private theorem two_le_count_of_getElem {l : List ℕ} {p : ℕ}
    {i j : Fin l.length} (hij : i < j) (hi : l.get i = p) (hj : l.get j = p) :
    2 ≤ l.count p := by
  have hmono : StrictMono (fun k : Fin 2 => if k = 0 then i else j) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  let e : Fin ([p, p] : List ℕ).length ↪o Fin l.length :=
    OrderEmbedding.ofStrictMono _ hmono
  have hsub : List.Sublist [p, p] l := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    ⟨e, fun k => by
      fin_cases k
      · exact hi.symm
      · exact hj.symm⟩
  simpa using hsub.count_le p

/- Sorting preserves the retained indices. When no retained prime repeats,
these indices are in bijection with distinct prime divisors in the bin. -/
private theorem stickBinCounts_prime {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hδ : 0 < δ) (hB : IsBinning δ B) {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hrep : ¬ Repeated δ N n) :
    stickBinCounts B (primeFactorLengthsAt N n) = primeBinCounts B N n := by
  classical
  funext j
  let a := factorPiece N n
  let R := rankedLengths a
  let T := n.primeFactors.filter (fun p => piece N p ∈ B j)
  change {i | R i ∈ B j}.ncard = T.card
  obtain ⟨e, he⟩ := rankedLengths_positive_equiv (a := a) (factorPiece_memℓp N n) (factorPiece_nonneg N n)
  change ∀ i : {i : ℕ // 0 < R i}, R i = a (e i) at he
  have hpos {x : ℝ} (hx : x ∈ B j) : 0 < x := hδ.trans (hB.1 j hx).1
  have hc : {i | R i ∈ B j}.ncard = {i | a i ∈ B j}.ncard := by
    let f : {i : ℕ // R i ∈ B j} → {i : ℕ // a i ∈ B j} := fun i =>
      ⟨e ⟨i, hpos i.property⟩, by
        rw [← he ⟨i, hpos i.property⟩]
        exact i.property⟩
    apply Set.ncard_congr' (Equiv.ofBijective f ⟨?_, ?_⟩)
    · intro i k hik
      apply Subtype.ext
      exact congrArg (fun i : {i : ℕ // 0 < R i} => i.val)
        (e.injective (Subtype.ext (congrArg (fun i : {i : ℕ // a i ∈ B j} => i.val) hik)))
    · intro k
      let i := e.symm ⟨k, hpos k.property⟩
      have hi : R i ∈ B j := by
        rw [he i, show e i = ⟨k, hpos k.property⟩ from e.apply_symm_apply _]
        exact k.property
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      exact congrArg (fun i : {i : ℕ // 0 < a i} => i.val) (e.apply_symm_apply ⟨k, hpos k.property⟩)
  rw [hc, ← Set.ncard_coe_finset T]
  let f (i : ℕ) := n.primeFactorsList[i]?.getD 0
  have hidx {i : ℕ} (hi : i ∈ {i | a i ∈ B j}) : i < n.primeFactorsList.length := by
    by_contra! h
    exact (hpos hi).ne' (factorPiece_of_ge h)
  have hf (i : ℕ) (hi : i < n.primeFactorsList.length) :
      f i = n.primeFactorsList[i] := by simp [f, List.getElem?_eq_getElem hi]
  apply Set.BijOn.ncard_eq (f := f)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hii := hidx hi
    rw [hf i hii]
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.getElem_mem hii),
        factorPiece_of_lt hii ▸ hi⟩
  · intro i hi j' hj' heq
    have hii := hidx hi
    have hjj := hidx hj'
    let p := f i
    have hip : n.primeFactorsList.get ⟨i, hii⟩ = p := (hf i hii).symm
    have hjp : n.primeFactorsList.get ⟨j', hjj⟩ = p := (hf j' hjj).symm.trans heq.symm
    have hp : p ∈ n.primeFactorsList := hip ▸ List.getElem_mem hii
    have hp' := Nat.prime_of_mem_primeFactorsList hp
    have hlarge : p ∈ largePrimes δ N :=
      mem_largePrimes.mpr ⟨(Nat.le_of_mem_primeFactorsList hp).trans hnN, hp',
        (hB.1 j hi).1.trans_eq (factorPiece_of_lt hii |>.trans (congrArg (piece N) hip))⟩
    have hcount : n.primeFactorsList.count p < 2 := by
      rw [Nat.primeFactorsList_count_eq]
      exact lt_of_not_ge fun h => hrep ⟨p, hlarge, (hp'.pow_dvd_iff_le_factorization hn.ne').mpr h⟩
    rcases lt_trichotomy i j' with h | rfl | h
    · exact False.elim (hcount.not_ge (two_le_count_of_getElem h hip hjp))
    · rfl
    · exact False.elim (hcount.not_ge (two_le_count_of_getElem h hjp hip))
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp'.1)
    refine ⟨i, ?_, (hf i hi).trans hpi⟩
    change factorPiece N n i ∈ B j
    rw [factorPiece_of_lt hi, hpi]
    exact hp'.2

section
open Classical

private def BadSite (δ : ℝ) (N : ℕ+) (m : ℤ) : Prop :=
  ¬ (1 ≤ m ∧ m ≤ ((N : ℕ) : ℤ)) ∨ Repeated δ N m.toNat

private theorem uniformPrefix_real_apply (N : ℕ+) (S : Set ℕ) :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real S =
      ((Finset.Icc 1 (N : ℕ)).filter (· ∈ S)).card / (N : ℝ) := by
  classical
  let I := Finset.Icc 1 (N : ℕ)
  have h : (↑(I.filter (· ∈ S)) : Set ℕ) = (I : Set ℕ) ∩ S := by ext n; simp
  change (uniformOn (Set.Icc 1 (N : ℕ))).real S = _
  rw [measureReal_def, ← Finset.coe_Icc, uniformOn, cond_apply I.measurableSet,
    ← h, Measure.count_apply_finset, Measure.count_apply_finset]
  simp [I, Nat.card_Icc, ENNReal.toReal_mul, div_eq_inv_mul]

private theorem signedMean_bad (δ : ℝ) (N : ℕ+) (h : ℤ) :
    ShiftEndpointSpec.signedMean N (fun m => if BadSite δ N (m + h) then 1 else 0) =
      ((ProcessSpec.uniformPrefix N : Measure ℕ).real {n | BadSite δ N ((n : ℤ) + h)} : ℂ) := by
  classical
  rw [uniformPrefix_real_apply]
  simp only [ShiftEndpointSpec.signedMean, Phase.mean, Complex.ofReal_div,
    Complex.ofReal_natCast, Finset.natCast_card_filter, mem_ofPred_eq]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  split <;> simp_all

private theorem uniformPrefix_bad_zero (δ : ℝ) (N : ℕ+) :
    (ProcessSpec.uniformPrefix N : Measure ℕ).real {n | BadSite δ N (n : ℤ)} =
      repeatedLargePrimeProbability δ N := by
  classical
  rw [uniformPrefix_real_apply, repeatedLargePrimeProbability]
  congr 1
  apply congrArg (fun T : Finset ℕ => (T.card : ℝ))
  ext n
  simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hb⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
    exact ⟨hn, by simpa [BadSite, Repeated, show 1 ≤ (n : ℤ) by exact_mod_cast h₁,
      show (n : ℤ) ≤ ((N : ℕ) : ℤ) by exact_mod_cast h₂] using hb⟩
  · exact fun ⟨hn, hb⟩ => ⟨hn, Or.inr (by simpa [Repeated] using hb)⟩

/- Apply the signed translation bound to the indicator of either failure,
including a shift that leaves the sample interval. -/
private theorem badSite_tendsto {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (h : ℤ) :
    Tendsto (fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ)
      {n | BadSite δ (N j) ((n : ℤ) + h)}) atTop (𝓝 0) := by
  classical
  have hbase := (BinIntensity.repeatedLargePrimeProbabilityLimit δ hδ hδ₁).comp hN
  have hbound (j : ℕ) :
      (ProcessSpec.uniformPrefix (N j) : Measure ℕ).real {n | BadSite δ (N j) ((n : ℤ) + h)} ≤
        repeatedLargePrimeProbability δ (N j) + 2 * (h.natAbs : ℝ) / (N j : ℝ) := by
    have hb := ShiftEndpoints.norm_signedMean_translate_sub_le (N j)
      (fun m => if BadSite δ (N j) m then 1 else 0) 1 h (fun _ => by split <;> simp)
    simp only [ShiftEndpoints.signedMean] at hb
    rw [signedMean_bad δ (N j) h, show ShiftEndpointSpec.signedMean (N j)
        (fun m => if BadSite δ (N j) m then 1 else 0) =
        ShiftEndpointSpec.signedMean (N j) (fun m => if BadSite δ (N j) (m + 0) then 1 else 0) by simp] at hb
    rw [signedMean_bad δ (N j) 0] at hb
    simp only [add_zero, uniformPrefix_bad_zero, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, mul_one] at hb
    linarith [(abs_le.mp hb).2]
  have hsmall : Tendsto (fun j => (2 * (h.natAbs : ℝ)) / (N j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have ht := squeeze_zero (fun j => measureReal_nonneg) hbound (by simpa using hbase.add hsmall)
  apply Tendsto.congr (f₁ := fun j => ENNReal.ofReal ((ProcessSpec.uniformPrefix (N j) :
    Measure ℕ).real {n | BadSite δ (N j) ((n : ℤ) + h)})) (fun j => ?_)
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

private theorem badSites_tendsto {N : ℕ → ℕ+}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (H : Finset ℤ) :
    Tendsto (fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ)
      (⋃ h : H, {n | BadSite δ (N j) ((n : ℤ) + h.val)})) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun j => ∑ h : H, (ProcessSpec.uniformPrefix (N j) : Measure ℕ)
      {n | BadSite δ (N j) ((n : ℤ) + h.val)}) ?_ (fun _ => bot_le) fun j => ?_
  · simpa using tendsto_finsetSum (Finset.univ : Finset H)
      (fun h _ => badSite_tendsto hN hδ hδ₁ h.val)
  · simpa only [tsum_fintype] using measure_iUnion_le
      (μ := (ProcessSpec.uniformPrefix (N j) : Measure ℕ))
      (fun h : H => {n : ℕ | BadSite δ (N j) ((n : ℤ) + h.val)})

private theorem lawDist_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [PseudoMetricSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure X) {F G : X → Y} (hF : Measurable F) (hG : Measurable G)
    {S : Set X} {a b : ℝ} (ha : 0 ≤ a)
    (hd : ∀ᵐ x ∂(μ : Measure X), x ∉ S → dist (F x) (G x) ≤ a)
    (hp : (μ : Measure X) S ≤ ENNReal.ofReal b) :
    levyProkhorovDist (μ.map F : Measure Y) (μ.map G : Measure Y) ≤ max a b := by
  apply levyProkhorovDist_le_of_forall_le _ _ (ha.trans (le_max_left _ _))
  intro ε B hε hB
  rw [ProbabilityMeasure.map_apply' _ hF.aemeasurable hB,
    ProbabilityMeasure.map_apply' _ hG.aemeasurable isOpen_thickening.measurableSet]
  have he : ∀ᵐ x ∂(μ : Measure X), x ∈ F ⁻¹' B → x ∈ G ⁻¹' thickening ε B ∪ S := by
    filter_upwards [hd] with x hx hxB
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · exact Or.inl (mem_thickening_iff.mpr
        ⟨F x, hxB, (dist_comm _ _).trans_le (hx hxS) |>.trans_lt
          ((le_max_left _ _).trans_lt hε)⟩)
  exact (measure_mono_ae he).trans ((measure_union_le _ _).trans
    (add_le_add_right (hp.trans (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans hε.le))) _))

end

private def pairMap {H : Finset ℤ} {A E : Type*} {d : ℕ} (f : A → E)
    (x : H → A × MarkVector d) : H → E × MarkVector d :=
  fun i => (f (x i).1, (x i).2)

private theorem measurable_pairMap {H : Finset ℤ} {A E : Type*}
    [MeasurableSpace A] [MeasurableSpace E] {d : ℕ} {f : A → E} (hf : Measurable f) :
    Measurable (pairMap (H := H) (d := d) f) :=
  Measurable.of_eval fun i =>
    let he : Measurable (fun x : H → A × MarkVector d => x i) := measurable_pi_apply i
    (hf.comp he.fst).prodMk he.snd

private theorem continuous_decodePair {H : Finset ℤ} {d r : ℕ} (δ : ℝ) :
    Continuous (pairMap (H := H) (d := d) (decode δ r)) := by
  apply continuous_pi
  intro i
  have he : Continuous (fun x : H → PrimeCountVector r × MarkVector d => x i) :=
    continuous_apply i
  exact ((continuous_of_discreteTopology (f := decode δ r)).comp he.fst).prodMk he.snd

private theorem ae_goodList :
    ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence), GoodList a := by
  have hm (i : ℕ) : Measurable (fun a : LengthSequence => a i) :=
    (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hG : MeasurableSet {a : LengthSequence | GoodList a} := by
    change MeasurableSet ({a : LengthSequence | ∀ i, 0 ≤ a i} ∩
      ({a : LengthSequence | ∀ i j : ℕ, i ≤ j → a j ≤ a i} ∩
        {a : LengthSequence | (∑' i, a i) ≤ 1}))
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter (fun i => measurableSet_le measurable_const (hm i))
    · simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter (fun i => MeasurableSet.iInter fun j =>
          MeasurableSet.iInter fun (_ : i ≤ j) => measurableSet_le (hm j) (hm i))
    · exact measurableSet_le (Measurable.tsum hm) measurable_const
  apply (ae_map_iff (measurable_rankedLengths.comp measurable_stickLengths).aemeasurable hG).mpr
  filter_upwards [ae_stickInputs_mem_openUnitInterval] with v hv
  have hv' : ∀ i, v i ∈ Icc (0 : ℝ) 1 := fun i => Ioo_subset_Icc_self (hv i)
  have hs := stickLengths_memℓp hv'
  have hn := stickLengths_nonneg hv'
  refine ⟨rankedLengths_nonneg hs hn, rankedLengths_antitone hs hn, ?_⟩
  change (∑' i, rankedLengths (stickLengths v) i) ≤ 1
  rw [tsum_rankedLengths hs hn]
  apply le_of_tendsto hs.summable_of_one.hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun n => by
    have hnonneg : 0 ≤ stickRemainder v n := Finset.prod_nonneg
      (fun j _ => sub_nonneg.mpr (hv' j).2)
    linarith [sum_stickLengths_add_remainder v n]

private def rawLimit {d : ℕ} (H : Finset ℤ) (cov : MarkCovariance d) :
    ProbabilityMeasure (H → LengthSequence × MarkVector d) :=
  ⟨Measure.pi fun _ : H => (poissonDirichletOne : Measure LengthSequence).prod
    (markGaussian cov : Measure (MarkVector d)), inferInstance⟩

private theorem rawLimit_map {E : Type*} [MeasurableSpace E] {d : ℕ}
    (H : Finset ℤ) (cov : MarkCovariance d) {f : LengthSequence → E} (hf : Measurable f) :
    ((rawLimit H cov).map (pairMap f) : Measure (H → E × MarkVector d)) =
      Measure.pi fun _ : H => (poissonDirichletOne.map f : Measure E).prod
        (markGaussian cov : Measure (MarkVector d)) := by
  have hpair : Measurable (fun x : LengthSequence × MarkVector d => (f x.1, x.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  change (Measure.pi fun _ : H => _).map
    (fun (x : H → LengthSequence × MarkVector d) i => (f (x i).1, (x i).2)) = _
  rw [Measure.pi_map_pi (fun _ => hpair.aemeasurable)]
  congr 1
  funext i
  change Measure.map (Prod.map f id) _ = _
  simpa [ProbabilityMeasure.map] using
    (Measure.map_prod_map (poissonDirichletOne : Measure LengthSequence)
      (markGaussian cov : Measure (MarkVector d)) hf measurable_id).symm

private theorem limitLaw_eq_map {d : ℕ} (δ : ℝ) (H : Finset ℤ) (cov : MarkCovariance d) :
    limitLaw δ H cov = (rawLimit H cov).map (pairMap (truncateLengths δ)) := by
  apply Subtype.ext
  exact (rawLimit_map H cov (measurable_truncateLengths δ)).symm

private theorem decodedLimit_eq_map {d : ℕ} (δ : ℝ) (r : ℕ)
    (hB : IsBinning δ (meshBins δ r)) (H : Finset ℤ) (cov : MarkCovariance d) :
    (FiniteCountsSpec.limitLaw H (binLimit (meshBins δ r)) cov).map (pairMap (decode δ r)) =
      (rawLimit H cov).map (pairMap (decode δ r ∘ stickBinCounts (meshBins δ r))) := by
  have hs := measurable_stickBinCounts hB
  have hd : Measurable (pairMap (H := H) (d := d) (decode δ r)) :=
    measurable_pairMap (measurable_of_countable _)
  apply Subtype.ext
  change Measure.map _ (_ : Measure _) = _
  have hm : (FiniteCountsSpec.limitLaw H (binLimit (meshBins δ r)) cov :
      Measure (H → PrimeCountVector r × MarkVector d)) =
        ((rawLimit H cov).map (pairMap (stickBinCounts (meshBins δ r))) : Measure _) :=
    (rawLimit_map H cov hs).symm
  rw [hm]
  exact Measure.map_map hd (measurable_pairMap hs)

private theorem decodedLimit_dist {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {r : ℕ} (hr : 0 < r) (H : Finset ℤ) (cov : MarkCovariance d) :
    levyProkhorovDist (limitLaw δ H cov : Measure (H → LengthSequence × MarkVector d))
      ((FiniteCountsSpec.limitLaw H (binLimit (meshBins δ r)) cov).map (pairMap (decode δ r)) :
        Measure (H → LengthSequence × MarkVector d)) ≤ ((1 - δ) / r) / δ := by
  have hB := meshBins_isBinning hδ₁ hr
  rw [decodedLimit_eq_map δ r hB H cov, limitLaw_eq_map]
  have hs := measurable_stickBinCounts hB
  have hwidth : 0 ≤ ((1 - δ) / (r : ℝ)) / δ := by positivity
  have hgood : ∀ᵐ x ∂(rawLimit H cov : Measure (H → LengthSequence × MarkVector d)),
      ∀ i, GoodList (x i).1 := by
    apply ae_all_iff.mpr
    intro i
    have hp : QuasiMeasurePreserving (fun x : H → LengthSequence × MarkVector d => x i)
        (rawLimit H cov : Measure _) ((poissonDirichletOne : Measure LengthSequence).prod
          (markGaussian cov : Measure (MarkVector d))) :=
      Measure.quasiMeasurePreserving_eval _ i
    exact hp.ae (Measure.quasiMeasurePreserving_fst.ae ae_goodList)
  have h := lawDist_le (rawLimit H cov)
    (measurable_pairMap (measurable_truncateLengths δ))
    (measurable_pairMap ((measurable_of_countable (decode δ r)).comp hs))
    (S := ∅) (b := 0) hwidth ?_ (by simp)
  · simpa [max_eq_left hwidth] using h
  · filter_upwards [hgood] with x hx _
    apply (dist_pi_le_iff hwidth).mpr
    intro i
    simpa [pairMap, Prod.dist_eq, dist_eq_norm, max_eq_left hwidth] using
      max_le (decode_dist hδ hδ₁ hr (hx i)) hwidth

private theorem decodedFinite_dist {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {r : ℕ} (hr : 0 < r) (H : Finset ℤ) (N : ℕ+) (hN : 1 < (N : ℕ))
    (b : ℕ → MarkVector d) (outside : ℤ → LengthSequence × MarkVector d)
    {η : ℝ} (hbad : (ProcessSpec.uniformPrefix N : Measure ℕ)
      (⋃ h : H, {n : ℕ | BadSite δ N ((n : ℤ) + h.val)}) ≤ ENNReal.ofReal η) :
    levyProkhorovDist (finiteLaw δ N b outside H : Measure (H → LengthSequence × MarkVector d))
      ((FiniteCountsSpec.finiteLaw N (primeBins δ (meshBins δ r) N) b (fun _ => 0) H).map
        (pairMap (decode δ r)) : Measure (H → LengthSequence × MarkVector d)) ≤
      max (((1 - δ) / r) / δ) η := by
  let F (n : ℕ) := ProcessSpec.finiteProjection H
    (ProcessSpec.shiftedRow (extendObservation N (fun m =>
      (truncateLengths δ (primeFactorLengthsAt N m), centeredMarkSum N b m)) outside) n)
  let Y (n : ℕ) := ProcessSpec.finiteProjection H
    (shiftedCountMarks N (primeBins δ (meshBins δ r) N) b (fun _ => 0) n)
  let G (n : ℕ) := pairMap (decode δ r) (Y n)
  have hmap : ((FiniteCountsSpec.finiteLaw N (primeBins δ (meshBins δ r) N) b
      (fun _ => 0) H).map (pairMap (decode δ r)) : Measure (H → LengthSequence × MarkVector d)) =
        ((ProcessSpec.uniformPrefix N).map G : Measure (H → LengthSequence × MarkVector d)) :=
    Measure.map_map (measurable_pairMap (measurable_of_countable _)) (measurable_of_countable Y)
  rw [hmap]
  change levyProkhorovDist
    ((ProcessSpec.uniformPrefix N).map F : Measure (H → LengthSequence × MarkVector d))
    ((ProcessSpec.uniformPrefix N).map G : Measure (H → LengthSequence × MarkVector d)) ≤ _
  have hwidth : 0 ≤ ((1 - δ) / (r : ℝ)) / δ := by positivity
  refine lawDist_le (ProcessSpec.uniformPrefix N) (measurable_of_countable F)
    (measurable_of_countable G) hwidth ?_ hbad
  refine Eventually.of_forall fun n hn => (dist_pi_le_iff hwidth).mpr fun i => ?_
  have hi : ¬ BadSite δ N ((n : ℤ) + i.val) :=
    fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
  have hin : 1 ≤ (n : ℤ) + i.val ∧ (n : ℤ) + i.val ≤ ((N : ℕ) : ℤ) :=
    of_not_not (not_or.mp hi).1
  let m := ((n : ℤ) + i.val).toNat
  have hm : 0 < m := by dsimp [m]; omega
  have hmN : m ≤ (N : ℕ) := by dsimp [m]; omega
  have hrep : ¬ Repeated δ N m := (not_or.mp hi).2
  have hB := meshBins_isBinning hδ₁ hr
  have heq := (countVector_primeBins hB hm hmN).trans
    (stickBinCounts_prime hδ hB hm hmN hrep).symm
  change dist (F n i) (G n i) ≤ _
  simp only [F, G, Y, pairMap, ProcessSpec.finiteProjection,
    ProcessSpec.shiftedRow, MarksSpec.shiftedCountMarks, MarksSpec.extendObservation,
    ite_eq_left hin]
  change dist (truncateLengths δ (primeFactorLengthsAt N m), centeredMarkSum N b m)
    (decode δ r (countVector (primeBins δ (meshBins δ r) N) m), centeredMarkSum N b m) ≤ _
  rw [heq]
  simpa [Prod.dist_eq, dist_eq_norm, max_eq_left hwidth] using
    max_le (decode_dist hδ hδ₁ hr (goodList_primeFactorLengthsAt hN hm hmN)) hwidth

/-- At fixed distinct sites, the retained lists and mark vectors converge jointly
to independent copies of the truncated Poisson–Dirichlet and Gaussian pair. -/
theorem truncatedLists_convergence : TruncatedListsSpec.convergenceStatement := by
  intro N d M δ hδ hδ₁ H outside
  let X := H → LengthSequence × MarkVector d
  let μ (j : ℕ) := finiteLaw δ (N j) (M.marks j) (outside j) H
  let ν := limitLaw δ H M.covariance
  have ht : Tendsto μ atTop (𝓝 ν) := by
    apply (LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)).isInducing.tendsto_nhds_iff.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r, hr⟩ := exists_nat_gt (max 1 ((1 - δ) / δ / (ε / 3)))
    have hr₀ : 0 < r := by
      have hh := (le_max_left (1 : ℝ) _).trans_lt hr
      exact_mod_cast zero_lt_one.trans hh
    have hwidth : ((1 - δ) / (r : ℝ)) / δ < ε / 3 := by
      have hr' : (0 : ℝ) < (r : ℝ) := by positivity
      have hh := (le_max_right (1 : ℝ) _).trans_lt hr
      rw [div_lt_iff₀ (by positivity : 0 < ε / 3)] at hh
      rw [div_right_comm, div_lt_iff₀ hr']
      linarith
    let B := meshBins δ r
    have hB := meshBins_isBinning hδ₁ hr₀
    let μ' (j : ℕ) := (FiniteCountsSpec.finiteLaw (N j) (primeBins δ B (N j))
      (M.marks j) (fun _ => 0) H).map (pairMap (decode δ r))
    let ν' := (FiniteCountsSpec.limitLaw H (binLimit B) M.covariance).map (pairMap (decode δ r))
    have hb := markedBins_converge M hδ hδ₁ hB H (fun _ _ => 0)
    have hmap : Tendsto μ' atTop (𝓝 ν') :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hb (continuous_decodePair δ)
    have hlp := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto ν').comp hmap
    have hmiddle := (Metric.tendsto_nhds.mp hlp) (ε / 3) (by positivity)
    have hbad := (badSites_tendsto M.cutoff_tendsto hδ hδ₁ H).eventually
      (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 3)))
    filter_upwards [hmiddle, hbad, M.cutoff_tendsto.eventually (eventually_ge_atTop 2)] with
      j hj hb hjN
    have h₁ := decodedFinite_dist hδ hδ₁ hr₀ H (N j) hjN (M.marks j) (outside j) hb.le
    have h₂ := decodedLimit_dist hδ hδ₁ hr₀ H M.covariance
    have h₃ := levyProkhorovDist_triangle (μ j : Measure X) (μ' j : Measure X) (ν : Measure X)
    have h₄ := levyProkhorovDist_triangle (μ' j : Measure X) (ν' : Measure X) (ν : Measure X)
    rw [levyProkhorovDist_comm (ν' : Measure X) (ν : Measure X)] at h₄
    change levyProkhorovDist (μ' j : Measure X) (ν' : Measure X) < ε / 3 at hj
    change levyProkhorovDist (μ j : Measure X) (ν : Measure X) < ε
    have h₅ : levyProkhorovDist (μ j : Measure X) (μ' j : Measure X) ≤ ε / 3 :=
      h₁.trans (max_le hwidth.le le_rfl)
    exact lt_of_le_of_lt h₃ (by linarith)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht

end

end ShiftLimits.Ranked.TruncatedLists
