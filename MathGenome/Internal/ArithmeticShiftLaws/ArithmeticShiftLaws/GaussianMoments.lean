import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountModel
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.BernoulliMoments
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ArithmeticShiftLaws

noncomputable section

private theorem primitiveDeterminant_ne_zero {s t : ℚ} (hst : s ≠ t) :
    primitiveDeterminant s t ≠ 0 := by
  intro h
  apply hst
  have hcross : s.num * (t.den : ℤ) = t.num * (s.den : ℤ) := by
    change (s.den : ℤ) * t.num - (t.den : ℤ) * s.num = 0 at h
    linear_combination -h
  exact s.num_divInt_den.symm.trans
    (((Rat.divInt_eq_divInt_iff (by exact_mod_cast s.den_ne_zero)
      (by exact_mod_cast t.den_ne_zero)).2 hcross).trans t.num_divInt_den)

theorem goodPrimeRoots : GaussianMomentsSpec.goodPrimeRootsStatement := by
  intro S q p hp
  classical
  let : Fact p.val.Prime := ⟨p.prop⟩
  let a : ℚ → ZMod p.val := fun s => (s.den : ZMod p.val)
  let b : ℚ → ZMod p.val := fun s => (s.num : ZMod p.val)
  let root : ℚ → ZMod p.val := fun s => -(b s) / a s
  have ha (s) (hs : s ∈ S) : a s ≠ 0 :=
    fun h => hp.2.1 s hs ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hz (s) (hs : s ∈ S) : a s * root s + b s = 0 := by
    dsimp [root]
    field_simp [ha s hs]
    ring
  refine ⟨root, ?_, ?_⟩
  · intro s hs t ht heq
    by_contra hne
    have hdet := hp.2.2 s hs t ht (primitiveDeterminant_ne_zero hne)
    apply hdet
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change (((s.den : ℤ) * t.num - (t.den : ℤ) * s.num : ℤ) : ZMod p.val) = 0
    push_cast
    change a s * b t - a t * b s = 0
    have h1 := hz s hs
    have h2 := hz t ht
    rw [← heq] at h2
    linear_combination a s * h2 - a t * h1
  · intro s hs R
    change modelPrimeHit s p R = if R p = root s then 1 else 0
    rw [modelPrimeHit_eq]
    congr 1
    apply propext
    change a s * R p + b s = 0 ↔ R p = root s
    constructor
    · intro h
      apply mul_left_cancel₀ (ha s hs)
      linear_combination h - hz s hs
    · rintro h
      exact h ▸ hz s hs

private abbrev modelMeasure : Measure PrimeResidues := independentPrimeResidues.toMeasure

private theorem measurable_coord_fiber (p : Nat.Primes) (z : ZMod p.val) :
    MeasurableSet {R : PrimeResidues | R p = z} :=
  (measurable_pi_apply (X := fun p : Nat.Primes => ZMod p.val) p) (measurableSet_singleton z)

private theorem measure_coord_fiber (p : Nat.Primes) (z : ZMod p.val) :
    modelMeasure.real {R : PrimeResidues | R p = z} = 1 / (p.val : ℝ) := by
  unfold Measure.real
  change (modelMeasure ((fun R : PrimeResidues => R p) ⁻¹' {z})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton z),
    independentPrimeResidues_eval p, uniformPrimeResidue_singleton p z]
  simp [one_div]

/-- Integrate a test of one centered prime contribution using the disjoint root fibres. -/
private theorem integral_primeContribution_comp (S : Finset ℚ) (q : ℕ+) (v : ℚ → ℝ)
    (p : Nat.Primes) (hp : IsGoodCountPrime S q p) (F : ℝ → ℝ) :
    let c := (∑ s ∈ S, v s) / (p.val : ℝ)
    (∫ R, F (modelPrimeContribution S v p R) ∂modelMeasure) =
      F (-c) + ∑ s ∈ S, (F (v s - c) - F (-c)) / (p.val : ℝ) := by
  classical
  intro c
  obtain ⟨root, hinj, hroot⟩ := goodPrimeRoots S q p hp
  let J (s : ℚ) := ({R : PrimeResidues | R p = root s} : Set PrimeResidues).indicator
    (fun _ => F (v s - c) - F (-c))
  have hJ (s : ℚ) : Integrable (J s) modelMeasure :=
    (integrable_const _).indicator (measurable_coord_fiber p (root s))
  have hA (R : PrimeResidues) : modelPrimeContribution S v p R =
      (∑ s ∈ S, v s * (if R p = root s then 1 else 0)) - c := by
    change (∑ s ∈ S, v s * (modelPrimeHit s p R - 1 / (p.val : ℝ))) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, mul_one_div]
    congr 1
    exact Finset.sum_congr rfl fun s hs => congrArg (fun x : ℝ => v s * x) (hroot s hs R)
  have hpoint (R : PrimeResidues) :
      F (modelPrimeContribution S v p R) = F (-c) + ∑ s ∈ S, J s R := by
    rw [hA]
    by_cases h : ∃ s ∈ S, R p = root s
    · obtain ⟨s, hs, hr⟩ := h
      have hnot : ∀ t ∈ S, t ≠ s → R p ≠ root t :=
        fun t ht hts hrt => hts (hinj ht hs (hrt.symm.trans hr))
      rw [Finset.sum_eq_single s, Finset.sum_eq_single s]
      · simp [J, hr]
      · intro t ht hts
        simp [J, hnot t ht hts]
      · exact fun hn => (hn hs).elim
      · intro t ht hts
        simp [hnot t ht hts]
      · exact fun hn => (hn hs).elim
    · have hn : ∀ s ∈ S, R p ≠ root s := fun s hs hr => h ⟨s, hs, hr⟩
      have h1 : (∑ s ∈ S, v s * (if R p = root s then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun s hs => by rw [ite_eq_right (hn s hs), mul_zero]
      have h2 : (∑ s ∈ S, J s R) = 0 :=
        Finset.sum_eq_zero fun s hs => by simp [J, hn s hs]
      rw [h1, h2, zero_sub, add_zero]
  simp_rw [hpoint]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun s _ => hJ s),
    integral_const, integral_finsetSum _ (fun s _ => hJ s)]
  simp only [probReal_univ, one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  change (∫ R, ({R : PrimeResidues | R p = root s} : Set PrimeResidues).indicator
    (fun _ => F (v s - c) - F (-c)) R ∂modelMeasure) = _
  rw [integral_indicator_const _
    (measurable_coord_fiber p (root s)), measure_coord_fiber, smul_eq_mul]
  ring

theorem primeContributionCentered : GaussianMomentsSpec.primeContributionCenteredStatement := by
  intro S q v p hp
  have h := integral_primeContribution_comp S q v p hp id
  simpa [id, ← Finset.sum_div] using h

theorem primeContributionVariance : GaussianMomentsSpec.primeContributionVarianceStatement := by
  intro S q v p hp
  rw [integral_primeContribution_comp S q v p hp (fun x => x ^ 2)]
  simp_rw [show ∀ (a c : ℝ), (a - c) ^ 2 - (-c) ^ 2 = a ^ 2 - 2 * c * a by
    intro a c; ring]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem primeContributionAbsMoment : GaussianMomentsSpec.primeContributionAbsMomentStatement := by
  intro S v r hr
  let W := ∑ s ∈ S, v s
  refine ⟨|W| ^ r + ∑ s ∈ S, (|v s| + |W|) ^ r, by positivity, ?_⟩
  intro q p hp
  rw [integral_primeContribution_comp S q v p hp (fun x => |x| ^ r)]
  change |-(W / (p.val : ℝ))| ^ r + ∑ s ∈ S,
    (|v s - W / (p.val : ℝ)| ^ r - |-(W / (p.val : ℝ))| ^ r) / (p.val : ℝ) ≤ _
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_lt.le
  have hp0 : (0 : ℝ) < p.val := zero_lt_one.trans_le hp1
  have hW : |W / (p.val : ℝ)| ≤ |W| := by
    rw [abs_div, abs_of_pos hp0]
    exact div_le_self (abs_nonneg _) hp1
  rw [add_div]
  apply add_le_add
  · rw [abs_neg, abs_div, abs_of_pos hp0, div_pow]
    apply div_le_div_of_nonneg_left (by positivity) hp0
    simpa using (pow_le_pow_right₀ hp1 (show 1 ≤ r by omega))
  · conv_rhs => rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro s _
    apply div_le_div_of_nonneg_right _ hp0.le
    calc
      _ ≤ |v s - W / (p.val : ℝ)| ^ r := sub_le_self _ (by positivity)
      _ ≤ (|v s| + |W|) ^ r :=
        pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (v s) (W / (p.val : ℝ))).trans (add_le_add_right hW _)) _

open LocalUniformity (primesUpTo mem_primesUpTo)

private abbrev B := CountRowsSpec.countPrimeReciprocalSum

private def reciprocalMass (x : ℝ) : ℝ := ∑ p ∈ primesUpTo x, 1 / (p : ℝ)

private theorem reciprocalMass_nat (N : ℕ) : reciprocalMass N = B N := by
  unfold reciprocalMass B CountRowsSpec.countPrimeReciprocalSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  rw [mem_primesUpTo N p]
  simp [Finset.mem_range, and_comm]

private theorem mertensRemainder :
    ∃ K : ℝ, Tendsto (fun x => reciprocalMass x - Real.log (Real.log x) - K) atTop (𝓝 0) := by
  obtain ⟨K, C, hC, h⟩ := PrimeEstimates.reciprocalMertens
  refine ⟨K, ?_⟩
  have hlim : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  simpa only [Real.norm_eq_abs, reciprocalMass] using h x hx

private theorem countReciprocalSum_tendsto : Tendsto B atTop atTop := by
  obtain ⟨K, hK⟩ := mertensRemainder
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hN)
  have herr := (hK.comp hN).add (tendsto_const_nhds (x := K))
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at herr
  have h := hlog.atTop_add herr
  simpa only [Function.comp_apply, add_sub_cancel, reciprocalMass_nat] using h

private theorem truncation_log_log :
    ∀ᶠ N in atTop, Real.log (Real.log (countTruncationLevel N)) =
      Real.log (Real.log (N : ℝ)) - Real.log (B N) / 4 := by
  filter_upwards [countReciprocalSum_tendsto.eventually_gt_atTop 0, eventually_ge_atTop (2 : ℕ)]
    with N hB hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hPow : 0 < B N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hB _
  change Real.log (Real.log (CountModelSpec.countTruncationLevel N)) = _
  rw [CountModelSpec.countTruncationLevel, ite_eq_left hB, Real.log_rpow (zero_lt_one.trans hN')]
  rw [one_div_mul_eq_div, Real.log_div (Real.log_pos hN').ne' hPow.ne', Real.log_rpow hB]
  ring

private theorem truncationMass_tendsto :
    Tendsto (fun N => reciprocalMass (countTruncationLevel N) / B N) atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := mertensRemainder
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := (hK.comp hN).add (tendsto_const_nhds (x := K))
  simp only [Function.comp_apply, sub_add_cancel, reciprocalMass_nat, zero_add] at h
  have hsmall := h.div_atTop countReciprocalSum_tendsto
  have hratio : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / B N) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [countReciprocalSum_tendsto.eventually_gt_atTop 0] with N hB
    field_simp [hB.ne']
    ring
  have hlogB := (Real.isLittleO_log_id_atTop.comp_tendsto countReciprocalSum_tendsto).tendsto_div_nhds_zero
  have hyRatio : Tendsto (fun N => Real.log (Real.log (countTruncationLevel N)) / B N)
      atTop (𝓝 1) := by
    have hz := hratio.sub (hlogB.div_const 4)
    simp only [zero_div, sub_zero] at hz
    refine hz.congr' ?_
    filter_upwards [truncation_log_log] with N hN
    rw [hN, sub_div]
    simp only [Function.comp_apply, id_eq]
    ring
  have hyLogLog : Tendsto (fun N => Real.log (Real.log (countTruncationLevel N))) atTop atTop := by
    have hmul := hyRatio.pos_mul_atTop zero_lt_one countReciprocalSum_tendsto
    apply hmul.congr'
    filter_upwards [countReciprocalSum_tendsto.eventually_gt_atTop 0] with N hB
    exact div_mul_cancel₀ _ hB.ne'
  have hy : Tendsto countTruncationLevel atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    have hbig := hyLogLog.eventually_ge_atTop (Real.log (Real.log (max 3 x)))
    filter_upwards [hbig, countReciprocalSum_tendsto.eventually_gt_atTop 0,
      eventually_ge_atTop (2 : ℕ)] with N hbig hB hN
    have hx : 1 < max (3 : ℝ) x := (by norm_num : (1 : ℝ) < 3).trans_le (le_max_left _ _)
    have hNy : 1 < countTruncationLevel N := by
      unfold countTruncationLevel CountModelSpec.countTruncationLevel
      rw [ite_eq_left hB]
      exact Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega))
        (one_div_pos.mpr (Real.rpow_pos_of_pos hB _))
    apply (le_max_right 3 x).trans
    exact (Real.log_le_log_iff (zero_lt_one.trans hx) (zero_lt_one.trans hNy)).1
      ((Real.log_le_log_iff (Real.log_pos hx) (Real.log_pos hNy)).1 hbig)
  have he := (hK.comp hy).add (tendsto_const_nhds (x := K))
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at he
  have hsum := hyRatio.add (he.div_atTop countReciprocalSum_tendsto)
  simpa only [add_zero, ← add_div, add_sub_cancel] using hsum

private theorem goodCountPrime_of_large (q : ℕ+) (S : Finset ℚ) :
    ∃ D : ℕ, ∀ p : Nat.Primes, D < p.val → IsGoodCountPrime S q p := by
  let slopes := ∑ s ∈ S, s.den
  let dets := ∑ s ∈ S, ∑ t ∈ S, (primitiveDeterminant s t).natAbs
  refine ⟨q.val + slopes + dets, fun p h => ⟨?_, ?_, ?_⟩⟩
  · intro hd
    have := Nat.le_of_dvd q.pos hd
    omega
  · intro s hs hd
    have hle : s.den ≤ slopes := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
    have hdiv : p.val ≤ s.den := Nat.le_of_dvd s.den_pos hd
    omega
  · intro s hs t ht hne hd
    have hle : (primitiveDeterminant s t).natAbs ≤ dets :=
      (Finset.single_le_sum (f := fun t => (primitiveDeterminant s t).natAbs)
        (fun _ _ => Nat.zero_le _) ht :
        (primitiveDeterminant s t).natAbs ≤ ∑ t ∈ S, (primitiveDeterminant s t).natAbs).trans
        (Finset.single_le_sum (f := fun s => ∑ t ∈ S, (primitiveDeterminant s t).natAbs)
          (fun _ _ => Nat.zero_le _) hs)
    have hdiv := Int.natAbs_le_of_dvd_ne_zero hd hne
    have hdiv' : p.val ≤ (primitiveDeterminant s t).natAbs := by simpa only [Int.natAbs_natCast] using hdiv
    omega

private theorem bandReciprocalMass_bounded {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (∑ p ∈ CountRowsSpec.poissonPrimeBand θ N, 1 / (p : ℝ)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := PrimeEstimates.reciprocalInterval
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨θ + C / Real.log 3, by positivity, fun N => ?_⟩
  let x := BitDataSpec.bitBase N
  let z := x ^ Real.exp θ
  have hx : 3 ≤ x := le_max_left _ _
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 3).trans_le hx
  have hzx : x ≤ z := by
    rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (Real.one_le_exp hθ.le)
  have heq : CountRowsSpec.poissonPrimeBand θ N = primesUpTo z \ primesUpTo x := by
    classical
    ext p
    rw [Finset.mem_sdiff, mem_primesUpTo z p, mem_primesUpTo x p]
    unfold CountRowsSpec.poissonPrimeBand BitDataSpec.primeBand
    change (p ∈ (Finset.range (⌊z⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ x < (p : ℝ))) ↔ _
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    rw [Nat.le_floor_iff (zero_le_one.trans (hx1.le.trans hzx))]
    push Not
    constructor
    · rintro ⟨hpz, hp, hpx⟩
      exact ⟨⟨hp, hpz⟩, fun _ => hpx⟩
    · rintro ⟨⟨hp, hpz⟩, hpx⟩
      exact ⟨hpz, hp, hpx hp⟩
  have hlogx := Real.log_pos hx1
  have hlogs := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
  have h := hbound x z hx hzx
  rw [← heq, Real.log_rpow (zero_lt_one.trans hx1), mul_div_cancel_right₀ _ hlogx.ne',
    Real.log_exp] at h
  have hc := div_le_div_of_nonneg_left hC hlog3 hlogs
  linarith [le_abs_self ((∑ p ∈ CountRowsSpec.poissonPrimeBand θ N, 1 / (p : ℝ)) - θ)]

private def primeEmbedding : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩

private theorem countReciprocalSum_nonneg (N : ℕ) : 0 ≤ B N :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem retainedReciprocalMass : GaussianMomentsSpec.retainedReciprocalMassStatement := by
  classical
  intro q S omitBand hθ
  obtain ⟨D, hD⟩ := goodCountPrime_of_large q S
  let band : ℕ → Finset ℕ := fun N =>
    omitBand.elim ∅ (fun θ => CountRowsSpec.poissonPrimeBand θ N)
  have hband : ∃ C : ℝ, 0 ≤ C ∧ ∀ N, (∑ p ∈ band N, 1 / (p : ℝ)) ≤ C := by
    cases omitBand with
    | none => exact ⟨0, le_rfl, by simp [band]⟩
    | some θ => exact bandReciprocalMass_bounded (hθ θ rfl)
  obtain ⟨C, hC, hCb⟩ := hband
  let all : ℕ → Finset ℕ := fun N => primesUpTo (countTruncationLevel N)
  let keep : ℕ → Finset ℕ := fun N => (retainedCountPrimes N q S omitBand).map
    primeEmbedding
  have hkeep (N p : ℕ) : p ∈ keep N ↔
      ∃ hp : p.Prime, (p : ℝ) ≤ countTruncationLevel N ∧
        IsGoodCountPrime S q ⟨p, hp⟩ ∧ p ∉ band N := by
    change p ∈ (retainedCountPrimes N q S omitBand).map primeEmbedding ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨⟨j, hj⟩, h, rfl⟩
      obtain ⟨hle, hg, ho⟩ := mem_retainedCountPrimes.mp h
      refine ⟨hj, hle, hg, ?_⟩
      change j ∉ band N
      cases omitBand with
      | none => simp [band]
      | some θ => exact ho
    · rintro ⟨hp, hle, hg, hb⟩
      refine ⟨⟨p, hp⟩, mem_retainedCountPrimes.mpr ⟨hle, hg, ?_⟩, rfl⟩
      cases omitBand with
      | none => trivial
      | some θ => exact hb
  have hsub (N : ℕ) : keep N ⊆ all N := by
    intro p hp
    obtain ⟨hp, hy, _, _⟩ := (hkeep N p).mp hp
    exact (mem_primesUpTo _ _).mpr ⟨hp, hy⟩
  have hsum (N : ℕ) : (∑ p ∈ all N \ keep N, 1 / (p : ℝ)) ≤
        (∑ p ∈ Finset.range (D + 1), 1 / (p : ℝ)) + C := by
    have hsubset : all N \ keep N ⊆ Finset.range (D + 1) ∪ band N := by
      intro p hp
      rw [Finset.mem_union, Finset.mem_range, Nat.lt_succ_iff]
      by_contra h
      push Not at h
      obtain ⟨ht, hk⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hprime, hpy⟩ := (mem_primesUpTo _ _).mp ht
      exact hk ((hkeep _ _).mpr ⟨hprime, hpy, hD ⟨p, hprime⟩ h.1, h.2⟩)
    calc
      _ ≤ ∑ p ∈ Finset.range (D + 1) ∪ band N, 1 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ Finset.range (D + 1), 1 / (p : ℝ)) +
          ∑ p ∈ band N, 1 / (p : ℝ) :=
        calc
          _ ≤ (∑ p ∈ Finset.range (D + 1) ∪ band N, 1 / (p : ℝ)) +
              ∑ p ∈ Finset.range (D + 1) ∩ band N, 1 / (p : ℝ) :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
          _ = _ := Finset.sum_union_inter
      _ ≤ _ := add_le_add_right (hCb N) _
  have hdiff : Tendsto (fun N => (∑ p ∈ all N \ keep N, 1 / (p : ℝ)) / B N) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      (countReciprocalSum_nonneg N)) (fun N => ?_)
      ((tendsto_const_nhds (x := (∑ p ∈ Finset.range (D + 1), 1 / (p : ℝ)) + C)).div_atTop
        countReciprocalSum_tendsto)
    exact div_le_div_of_nonneg_right (hsum N) (countReciprocalSum_nonneg N)
  have hlim := truncationMass_tendsto.sub hdiff
  simp only [sub_zero, Finset.sum_sdiff_eq_sub (hsub _), ← sub_div, reciprocalMass,
    ← show ∀ N, all N = primesUpTo (countTruncationLevel N) from fun _ => rfl,
    sub_sub_cancel] at hlim
  simp only [keep, Finset.sum_map] at hlim
  exact hlim

open Finset PowerSeries

open private logDerivative logDerivative_mul coeff_tendsto_of_logDerivative
  coeff_derivative_eq_sum logDerivative_rescale
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.BernoulliMoments

private abbrev MomentSeries := PowerSeries ℝ

/-- Formal coefficients of the derivatives at zero, with factorial normalization. -/
private def taylorSeries (f : ℝ → ℝ) : MomentSeries :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℝ)

private theorem coeff_taylorSeries (f : ℝ → ℝ) (n : ℕ) :
    coeff n (taylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℝ) :=
  coeff_mk _ _

private theorem taylorSeries_mul (f g : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [coeff_taylorSeries]
  have hle : i ≤ n := by simpa [Finset.mem_range] using hi
  have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hchoose

private theorem taylorSeries_const (c : ℝ) : taylorSeries (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, iteratedDeriv_const, coeff_C]

private theorem taylorSeries_finsetProd {ι : Type*} (P : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ p, ContDiff ℝ ⊤ (f p)) :
    taylorSeries (∏ p ∈ P, f p) = ∏ p ∈ P, taylorSeries (f p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (taylorSeries_const 1).trans (map_one C)
  | insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      taylorSeries_mul _ _ (hf p) (contDiff_prod' (t := P) fun i _ => hf i), ih]

private theorem taylorSeries_deriv (f : ℝ → ℝ) :
    taylorSeries (deriv f) = PowerSeries.derivative (taylorSeries f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private theorem taylorSeries_id : taylorSeries id = (X : MomentSeries) := by
  ext n
  rw [coeff_taylorSeries]
  change iteratedDeriv n (fun x : ℝ => x) 0 / (n.factorial : ℝ) = coeff n X
  rw [iteratedDeriv_fun_id_zero, coeff_X]
  split <;> simp_all

private def momentSeries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) :
    MomentSeries := taylorSeries (mgf Y μ)

private theorem coeff_momentSeries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (hY : integrableExpSet Y μ = Set.univ) (n : ℕ) :
    coeff n (momentSeries μ Y) = (∫ ω, Y ω ^ n ∂μ) / (n.factorial : ℝ) := by
  rw [momentSeries, coeff_taylorSeries, iteratedDeriv_mgf_zero (by simp [hY])]
  simp only [Pi.pow_apply]

private theorem contDiff_mgf_of_integrableExpSet_univ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (hY : integrableExpSet Y μ = Set.univ) :
    ContDiff ℝ ⊤ (mgf Y μ) :=
  contDiff_iff_contDiffAt.mpr fun _ => (analyticAt_mgf (by simp [hY])).contDiffAt

private theorem modelPrimeContribution_measurable (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes)
    (a : ℝ) : Measurable (fun R => a * modelPrimeContribution S v p R) := by
  change Measurable ((fun z : ZMod p.val => a * countPrimeContribution S v p z.val) ∘
    (fun R : PrimeResidues => R p))
  exact (Measurable.of_discrete : Measurable fun z : ZMod p.val =>
    a * countPrimeContribution S v p z.val).comp (measurable_pi_apply p)

private theorem modelPrimeContribution_independent (S : Finset ℚ) (v : ℚ → ℝ) (a : ℝ) :
    iIndepFun (fun p R => a * modelPrimeContribution S v p R) modelMeasure :=
  independentPrimeResidues_independent.comp (fun p z => a * countPrimeContribution S v p z.val)
    (fun _ => Measurable.of_discrete)

private theorem integrable_modelPrimeContribution_comp (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes)
    (F : ℝ → ℝ) : Integrable (fun R => F (modelPrimeContribution S v p R)) modelMeasure := by
  let : NeZero p.val := ⟨p.prop.ne_zero⟩
  let f : ZMod p.val → ℝ := fun z => F (countPrimeContribution S v p z.val)
  change Integrable (f ∘ (fun R : PrimeResidues => R p)) modelMeasure
  rw [← integrable_map_measure (Measurable.of_discrete : Measurable f).aestronglyMeasurable
    (measurable_pi_apply p).aemeasurable, independentPrimeResidues_eval]
  exact Integrable.of_finite

private theorem expSet_contribution (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes) (a : ℝ) :
    integrableExpSet (fun R => a * modelPrimeContribution S v p R) modelMeasure = Set.univ := by
  ext t
  exact ⟨fun _ => Set.mem_univ _, fun _ => integrable_modelPrimeContribution_comp S v p
    (fun x => Real.exp (t * (a * x)))⟩

private theorem momentSeries_row (S : Finset ℚ) (v : ℚ → ℝ) (P : Finset Nat.Primes) (a : ℝ) :
    let Y := fun p R => a * modelPrimeContribution S v p R
    integrableExpSet (∑ p ∈ P, Y p) modelMeasure = Set.univ ∧
      momentSeries modelMeasure (∑ p ∈ P, Y p) = ∏ p ∈ P, momentSeries modelMeasure (Y p) := by
  intro Y
  have hind := modelPrimeContribution_independent S v a
  have hm := fun p => modelPrimeContribution_measurable S v p a
  constructor
  · ext t
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    exact hind.integrable_exp_mul_sum hm fun p _ => integrable_modelPrimeContribution_comp S v p (fun x => Real.exp (t * (a * x)))
  · have heq : mgf (∑ p ∈ P, Y p) modelMeasure = ∏ p ∈ P, mgf (Y p) modelMeasure := by
      funext t
      simpa only [Finset.prod_apply] using hind.mgf_sum (t := t) hm P
    simp only [momentSeries]
    rw [heq, taylorSeries_finsetProd]
    exact fun p => contDiff_mgf_of_integrableExpSet_univ _ _ (expSet_contribution S v p a)

private theorem taylorSeries_gaussian_logDerivative (σ : ℝ≥0) :
    let g := momentSeries (gaussianReal 0 σ) id
    constantCoeff g = 1 ∧ logDerivative g = C (σ : ℝ) * X := by
  let f : ℝ → ℝ := fun t => Real.exp ((σ : ℝ) * t ^ 2 / 2)
  have hmgf : mgf id (gaussianReal 0 σ) = f := by
    funext t
    simp [f, mgf_id_gaussianReal]
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  change constantCoeff (taylorSeries (mgf id (gaussianReal 0 σ))) = 1 ∧ _
  rw [show momentSeries (gaussianReal 0 σ) id = taylorSeries f by rw [momentSeries, hmgf], hmgf]
  have hconst : constantCoeff (taylorSeries f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries]
    simp [f]
  refine ⟨hconst, ?_⟩
  have hderiv : deriv f = (fun _ : ℝ => (σ : ℝ)) * id * f := by
    funext t
    have h := ((((hasDerivAt_id t).pow 2).const_mul (σ : ℝ)).div_const 2).exp
    change deriv f t = (σ : ℝ) * t * f t
    simp only [Pi.pow_apply, id_eq] at h
    rw [h.deriv]
    ring
  have hlin : ContDiff ℝ ⊤ ((fun _ : ℝ => (σ : ℝ)) * id) :=
    contDiff_const.mul contDiff_id
  have hformal : PowerSeries.derivative (taylorSeries f) = C (σ : ℝ) * X * taylorSeries f := by
    rw [← taylorSeries_deriv, hderiv, taylorSeries_mul _ _ hlin hf,
      taylorSeries_mul _ _ contDiff_const contDiff_id, taylorSeries_const, taylorSeries_id]
  unfold logDerivative
  rw [hformal, mul_assoc, (taylorSeries f).mul_inv_cancel (hconst.symm ▸ one_ne_zero), mul_one]


private def primeSeries (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes) (a : ℝ) :
    MomentSeries := momentSeries modelMeasure (fun R => a * modelPrimeContribution S v p R)

private theorem coeff_primeSeries (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes)
    (a : ℝ) (n : ℕ) :
    coeff n (primeSeries S v p a) =
      a ^ n * (∫ R, modelPrimeContribution S v p R ^ n ∂modelMeasure) / (n.factorial : ℝ) := by
  rw [primeSeries, coeff_momentSeries _ _ (expSet_contribution S v p a)]
  simp_rw [mul_pow, integral_const_mul]

private theorem constant_primeSeries (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes) (a : ℝ) :
    constantCoeff (primeSeries S v p a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_primeSeries]
  simp

private theorem primeSeries_rescale (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes) (a : ℝ) :
    primeSeries S v p a = rescale a (primeSeries S v p 1) := by
  ext n
  rw [coeff_rescale, coeff_primeSeries, coeff_primeSeries, one_pow, one_mul, mul_div_assoc]

private theorem coeff_primeSeries_one (S : Finset ℚ) (q : ℕ+) (v : ℚ → ℝ) (p : Nat.Primes)
    (hp : IsGoodCountPrime S q p) :
    coeff 1 (primeSeries S v p 1) = 0 := by
  rw [coeff_primeSeries]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul]
  exact primeContributionCentered S q v p hp

private theorem logDerivative_primeSeries_zero (S : Finset ℚ) (q : ℕ+) (v : ℚ → ℝ)
    (p : Nat.Primes) (hp : IsGoodCountPrime S q p) (a : ℝ) :
    coeff 0 (logDerivative (primeSeries S v p a)) = 0 := by
  have h := coeff_derivative_eq_sum _ (constant_primeSeries S v p 1) 0
  simp only [coeff_derivative, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, zero_add, mul_one, coeff_primeSeries_one S q v p hp] at h
  rw [primeSeries_rescale, logDerivative_rescale _ _ (constant_primeSeries S v p 1),
    coeff_C_mul, coeff_rescale, ← h]
  simp

private theorem logDerivative_primeSeries_one (S : Finset ℚ) (q : ℕ+) (v : ℚ → ℝ)
    (p : Nat.Primes) (hp : IsGoodCountPrime S q p) (a : ℝ) :
    coeff 1 (logDerivative (primeSeries S v p a)) = a ^ 2 *
      ((∑ s ∈ S, v s ^ 2) / (p.val : ℝ) - (∑ s ∈ S, v s) ^ 2 / (p.val : ℝ) ^ 2) := by
  have h := coeff_derivative_eq_sum _ (constant_primeSeries S v p a) 1
  simp only [Finset.sum_range_one, logDerivative_primeSeries_zero S q v p hp a,
    zero_mul, zero_add, coeff_derivative, Nat.cast_one] at h
  rw [← h, coeff_primeSeries, primeContributionVariance S q v p hp]
  norm_num [Nat.factorial]

private theorem coeff_primeSeries_bound (S : Finset ℚ) (v : ℚ → ℝ) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ (n : ℕ) (q : ℕ+) (p : Nat.Primes), IsGoodCountPrime S q p →
        |coeff n (primeSeries S v p 1)| ≤ K n ∧
        (0 < n → |coeff n (primeSeries S v p 1)| ≤ K n / (p.val : ℝ)) := by
  have hn (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ+) (p : Nat.Primes),
      IsGoodCountPrime S q p → |coeff n (primeSeries S v p 1)| ≤ K ∧
        (0 < n → |coeff n (primeSeries S v p 1)| ≤ K / (p.val : ℝ)) := by
    rcases n with _ | _ | n
    · refine ⟨1, zero_le_one, fun q p hp => ?_⟩
      simp [coeff_zero_eq_constantCoeff_apply, constant_primeSeries]
    · exact ⟨0, le_rfl, fun q p hp => by simp [coeff_primeSeries_one S q v p hp]⟩
    · obtain ⟨K, hK, hbound⟩ := primeContributionAbsMoment S v (n + 2) (by omega)
      refine ⟨K, hK, fun q p hp => ?_⟩
      have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_lt.le
      have hfac : (1 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_pos (n + 2)
      have hcoef : |coeff (n + 2) (primeSeries S v p 1)| ≤ K / (p.val : ℝ) := by
        rw [coeff_primeSeries, one_pow, one_mul, abs_div, abs_of_pos (zero_lt_one.trans_le hfac)]
        calc
          _ ≤ |∫ R, modelPrimeContribution S v p R ^ (n + 2) ∂modelMeasure| :=
            div_le_self (abs_nonneg _) hfac
          _ ≤ ∫ R, |modelPrimeContribution S v p R| ^ (n + 2) ∂modelMeasure := by
            simpa only [← Real.norm_eq_abs, norm_pow] using
              (norm_integral_le_integral_norm
                (f := fun R => modelPrimeContribution S v p R ^ (n + 2)) (μ := modelMeasure))
          _ ≤ _ := hbound q p hp
      exact ⟨hcoef.trans (div_le_self hK hp1), fun _ => hcoef⟩
  choose K hK hk using hn
  exact ⟨K, hK, hk⟩

private theorem logDerivative_primeSeries_bound (S : Finset ℚ) (v : ℚ → ℝ) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (q : ℕ+) (p : Nat.Primes) (a : ℝ), IsGoodCountPrime S q p →
        |coeff n (logDerivative (primeSeries S v p a))| ≤
          (D / (p.val : ℝ)) * |a| ^ (n + 1) := by
  obtain ⟨K, hK, hk⟩ := coeff_primeSeries_bound S v
  have h (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ+) (p : Nat.Primes), IsGoodCountPrime S q p →
      |coeff n (logDerivative (primeSeries S v p 1))| ≤ D / (p.val : ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hh (i : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ+) (p : Nat.Primes),
          i < n → IsGoodCountPrime S q p →
          |coeff i (logDerivative (primeSeries S v p 1))| ≤ D / (p.val : ℝ) := by
        by_cases hi : i < n
        · obtain ⟨D, hD, hbound⟩ := ih i hi
          exact ⟨D, hD, fun q p _ => hbound q p⟩
        · exact ⟨0, le_rfl, fun _ _ hi' => (hi hi').elim⟩
      choose D hD hd using hh
      refine ⟨((n : ℝ) + 1) * K (n + 1) + ∑ i ∈ range n, D i * K (n - i),
        add_nonneg (mul_nonneg (by positivity) (hK _))
          (sum_nonneg fun i _ => mul_nonneg (hD i) (hK _)), fun q p hp => ?_⟩
      let f := primeSeries S v p 1
      have hrecur := coeff_derivative_eq_sum f (constant_primeSeries S v p 1) n
      have heq : coeff n (logDerivative f) = coeff n (PowerSeries.derivative f) -
          ∑ i ∈ range n, coeff i (logDerivative f) * coeff (n - i) f := by
        linarith only [hrecur]
      have hleading : |coeff n (PowerSeries.derivative f)| ≤
          ((n : ℝ) + 1) * K (n + 1) / (p.val : ℝ) := by
        rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
        rw [mul_comm, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((hk _ q p hp).2 (Nat.succ_pos _)) (by positivity)
      have hsum : |∑ i ∈ range n, coeff i (logDerivative f) * coeff (n - i) f| ≤
          (∑ i ∈ range n, D i * K (n - i)) / (p.val : ℝ) := by
        rw [Finset.sum_div]
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
        rw [abs_mul, mul_div_right_comm]
        exact mul_le_mul (hd i q p (mem_range.mp hi) hp) ((hk _ q p hp).1)
          (abs_nonneg _) (div_nonneg (hD _) (by positivity))
      change |coeff n (logDerivative f)| ≤ _
      rw [heq, add_div]
      exact (abs_sub _ _).trans (add_le_add hleading hsum)
  obtain ⟨D, hD, hd⟩ := h n
  refine ⟨D, hD, fun q p a hp => ?_⟩
  rw [primeSeries_rescale, logDerivative_rescale _ _ (constant_primeSeries S v p 1),
    coeff_C_mul, coeff_rescale, ← mul_assoc, ← pow_succ', abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hd q p hp) (by positivity)

private theorem row_logDerivative (S : Finset ℚ) (v : ℚ → ℝ) (P : Finset Nat.Primes) (a : ℝ) :
    logDerivative (∏ p ∈ P, primeSeries S v p a) =
      ∑ p ∈ P, logDerivative (primeSeries S v p a) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [logDerivative]
  | insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, logDerivative_mul, ih]
    · exact constant_primeSeries S v p a
    · simp [constant_primeSeries]

private theorem inverseSquarePrimeMass_div_tendsto (P : ℕ → Finset Nat.Primes) :
    Tendsto (fun N => (∑ p ∈ P N, 1 / (p.val : ℝ) ^ 2) / B N) atTop (𝓝 0) := by
  have hs : Summable (fun p : Nat.Primes => 1 / (p.val : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
      Subtype.val_injective
  have hnonneg (p : Nat.Primes) : 0 ≤ 1 / (p.val : ℝ) ^ 2 := by positivity
  refine squeeze_zero (fun N => div_nonneg (Finset.sum_nonneg fun _ _ => hnonneg _)
    (countReciprocalSum_nonneg N)) (fun N => ?_)
    ((tendsto_const_nhds (x := ∑' p : Nat.Primes, 1 / (p.val : ℝ) ^ 2)).div_atTop
      countReciprocalSum_tendsto)
  exact div_le_div_of_nonneg_right (hs.sum_le_tsum (P N) (fun p _ => hnonneg p))
    (countReciprocalSum_nonneg N)


/-- The logarithmic derivative of the moment series adds over independent primes.
After normalization its only surviving coefficient is the linear variance term. -/
theorem modelGaussianMoments : GaussianMomentsSpec.modelGaussianMomentsStatement := by
  classical
  intro q S omitBand v r hθ
  let P := fun N => retainedCountPrimes N q S omitBand
  let a := fun N => (Real.sqrt (B N))⁻¹
  let V := ∑ s ∈ S, v s ^ 2
  let W := ∑ s ∈ S, v s
  let σ := Real.toNNReal V
  let f := fun N => ∏ p ∈ P N, primeSeries S v p (a N)
  let g := momentSeries (gaussianReal 0 σ) id
  let mass := fun N => ∑ p ∈ P N, 1 / (p.val : ℝ)
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp countReciprocalSum_tendsto)
  have ha2 (N : ℕ) : a N ^ 2 = 1 / B N := by
    rw [show a N = (Real.sqrt (B N))⁻¹ from rfl, inv_pow,
      Real.sq_sqrt (countReciprocalSum_nonneg N), one_div]
  have hgood (N : ℕ) (p : Nat.Primes) (hp : p ∈ P N) : IsGoodCountPrime S q p :=
    (mem_retainedCountPrimes.mp hp).2.1
  have hmass : Tendsto (fun N => mass N / B N) atTop (𝓝 1) := retainedReciprocalMass q S omitBand hθ
  have hσ : (σ : ℝ) = V := Real.coe_toNNReal _ (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hg0, hg⟩ := taylorSeries_gaussian_logDerivative σ
  have hf0 (N : ℕ) : constantCoeff (f N) = 1 := by simp [f, constant_primeSeries]
  have hlog (n : ℕ) : Tendsto (fun N => coeff n (logDerivative (f N))) atTop
      (𝓝 (coeff n (logDerivative g))) := by
    change Tendsto (fun N => coeff n (logDerivative (∏ p ∈ P N, primeSeries S v p (a N))))
      atTop (𝓝 (coeff n (logDerivative (momentSeries (gaussianReal 0 σ) id))))
    rw [hg]
    simp only [row_logDerivative, map_sum, coeff_C_mul, coeff_X]
    rcases n with _ | _ | k
    · have hzero (N : ℕ) : (∑ p ∈ P N, coeff 0 (logDerivative (primeSeries S v p (a N)))) = 0 :=
        sum_eq_zero fun p hp => logDerivative_primeSeries_zero S q v p (hgood N p hp) _
      simpa only [show (if (0 : ℕ) = 1 then (1 : ℝ) else 0) = 0 by simp, mul_zero, hzero]
        using (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hvar := (hmass.const_mul V).sub ((inverseSquarePrimeMass_div_tendsto P).const_mul (W ^ 2))
      simp only [mul_one, mul_zero, sub_zero] at hvar
      simp only [ite_true, mul_one, hσ]
      apply hvar.congr
      intro N
      have he :
          (∑ p ∈ P N, coeff 1 (logDerivative (primeSeries S v p (a N)))) =
            ∑ p ∈ P N, (1 / B N) * (V / (p.val : ℝ) - W ^ 2 / (p.val : ℝ) ^ 2) := by
        apply sum_congr rfl
        intro p hp
        rw [logDerivative_primeSeries_one S q v p (hgood N p hp), ha2]
      rw [he, ← mul_sum, sum_sub_distrib]
      simp_rw [div_eq_mul_inv, ← mul_sum]
      simp only [mass, one_mul]
      ring_nf
    · simp only [show k + 2 ≠ 1 by omega, ite_false, mul_zero]
      obtain ⟨D, hD, hbound⟩ := logDerivative_primeSeries_bound S v (k + 2)
      have hsmall := ha.abs.pow (k + 1)
      simp only [abs_zero, zero_pow (Nat.succ_ne_zero _)] at hsmall
      have hlim : Tendsto (fun N => D * (mass N / B N) * |a N| ^ (k + 1)) atTop (𝓝 0) := by
        simpa only [mul_one, mul_zero] using (hmass.const_mul D).mul hsmall
      apply squeeze_zero_norm' _ hlim
      filter_upwards with N
      rw [Real.norm_eq_abs]
      calc
        _ ≤ ∑ p ∈ P N, (D / (p.val : ℝ)) * |a N| ^ (k + 2 + 1) :=
          (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => hbound q p (a N) (hgood N p hp))
        _ = _ := by
          rw [← sum_mul, show (k + 2 + 1) = 2 + (k + 1) by omega, pow_add, sq_abs, ha2]
          simp_rw [div_eq_mul_inv, ← mul_sum]
          simp only [mass, one_mul]
          ring_nf
  have hconv := (coeff_tendsto_of_logDerivative f g hf0 hg0 hlog r).mul_const (r.factorial : ℝ)
  have hcoeff (N : ℕ) : coeff r (f N) * (r.factorial : ℝ) =
      ∫ R, modelTruncatedCountSum N q S omitBand v R ^ r ∂modelMeasure := by
    obtain ⟨hexp, hprod⟩ := momentSeries_row S v (P N) (a N)
    change coeff r (∏ p ∈ P N, primeSeries S v p (a N)) * (r.factorial : ℝ) = _
    change _ = ∏ p ∈ P N, primeSeries S v p (a N) at hprod
    rw [← hprod, coeff_momentSeries _ _ hexp, div_mul_cancel₀ _ (by positivity)]
    simp only [Finset.sum_apply, ← Finset.mul_sum]
    apply integral_congr_ae
    filter_upwards with R
    change (a N * ∑ p ∈ P N, modelPrimeContribution S v p R) ^ r =
      ((∑ p ∈ P N, modelPrimeContribution S v p R) / Real.sqrt (B N)) ^ r
    rw [div_eq_mul_inv, mul_comm]
  have hgcoeff : coeff r g * (r.factorial : ℝ) = ∫ x, x ^ r ∂gaussianReal 0 σ := by
    rw [coeff_momentSeries _ _ integrableExpSet_id_gaussianReal,
      div_mul_cancel₀ _ (by positivity)]
    rfl
  simpa only [hcoeff, hgcoeff] using hconv

end

end ArithmeticShiftLaws
