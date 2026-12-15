import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ClassicalOrbits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSieve
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Entropy
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Topology.ContinuousMap.Compact

open Filter LocalUniformity
open scoped BigOperators ENat Topology

namespace OrdinaryV89.ClassicalOrbits

universe u

open ApSieveSpec ClassicalOrbitsSpec

private theorem liouville_square_multiple {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    liouville (d ^ 2 * m) = liouville m := by
  change LocalUniformity.liouville (d ^ 2 * m) = LocalUniformity.liouville m
  have hsq : LocalUniformity.liouville (d ^ 2) = 1 := by
    rw [pow_two, LocalUniformity.Arith.liouville_completely_multiplicative d d hd hd,
      ← pow_two, LocalUniformity.Arith.liouville_sq d hd]
  rw [LocalUniformity.Arith.liouville_completely_multiplicative (d ^ 2) m (pow_pos hd _) hm,
    hsq, one_mul]

theorem liouvilleSquareDivisors : liouvilleSquareDivisorsStatement := by
  intro n hn
  obtain ⟨d, m, hdm, hm⟩ := exists_sq_mul_squarefree n
  have hd : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this] at hdm
    omega
  have hmem : d ∈ squareDivisors n := by
    have hdiv : d ^ 2 ∣ n := ⟨m, hdm.symm⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self _ (by decide)) hdiv, hn.ne'⟩, hdiv⟩
  rw [Finset.sum_eq_single_of_mem d hmem]
  · rw [← hdm, Nat.mul_div_cancel_left _ (pow_pos hd _),
      liouville_square_multiple hd (Nat.pos_of_ne_zero hm.ne_zero),
      moebius_piecewise _ (Nat.pos_of_ne_zero hm.ne_zero), ite_eq_left hm]
  · intro e he hne
    have hediv : e ^ 2 ∣ n := (Finset.mem_filter.mp he).2
    have hepos : 0 < e := Nat.pos_of_ne_zero (by
      intro h
      simp [h, hn.ne'] at hediv)
    have heq : e ^ 2 * (n / e ^ 2) = n := Nat.mul_div_cancel' hediv
    have hquot : 0 < n / e ^ 2 := by
      have := Nat.le_of_dvd hn hediv
      exact Nat.div_pos this (pow_pos hepos _)
    rw [moebius_piecewise _ hquot]
    refine ite_eq_right fun hs => hne (Nat.eq_of_factorization_eq hepos.ne' hd.ne' fun p => ?_)
    have hp := congrArg (fun x : ℕ => x.factorization p) (heq.trans hdm.symm)
    simp only [Nat.factorization_mul (pow_ne_zero _ hepos.ne') hs.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ hd.ne') hm.ne_zero, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
    have hm₁ := hm.natFactorization_le_one p
    have hs₁ := hs.natFactorization_le_one p
    omega

theorem moebiusSquareDivisors : moebiusSquareDivisorsStatement := by
  intro n hn
  rw [ApSieve.moebiusLiouville n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv := (Finset.mem_filter.mp hd).2
  have hpow : d ^ 2 * (n / d ^ 2) = n := Nat.mul_div_cancel' hdiv
  have hdp : 0 < d := Nat.pos_of_ne_zero (by
    intro h
    simp [h, hn.ne'] at hdiv)
  have hq : 0 < n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hn hdiv) (pow_pos hdp _)
  have heq : liouville n = liouville (n / d ^ 2) :=
    (congrArg liouville hpow.symm).trans (liouville_square_multiple hdp hq)
  rw [heq, mul_comm]

private theorem zeroEntropy_iterate {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {T : Y → Y} (hT : HasZeroOrbitBallEntropy T) {k : ℕ} (hk : 0 < k) :
    HasZeroOrbitBallEntropy (T^[k]) := by
  intro δ hδ ε hε
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hscale : Tendsto (fun J : ℕ => k * J) atTop atTop :=
    tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_left J hk) tendsto_id
  filter_upwards [hscale.eventually (hT δ hδ (ε / k) (div_pos hε hkR))] with J hJ
  obtain ⟨s, hs, hcard⟩ := exists_min_orbitBallCover T δ hδ (k * J)
  have hcover : (Set.univ : Set Y) ⊆ ⋃ x ∈ s, orbitBall (T^[k]) J δ x := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (hs hy)
    refine Set.mem_iUnion₂.mpr ⟨x, hx, (mem_orbitBall _ _ hδ _ _).mpr ?_⟩
    intro j hj
    rw [← Function.iterate_mul]
    exact (mem_orbitBall _ _ hδ _ _).mp hxy (k * j) (Nat.mul_lt_mul_of_pos_left hj hk)
  have hle : orbitBallCoverNumber (T^[k]) δ J ≤ (s.card : ℕ∞) :=
    (iInf_le _ s).trans (iInf_le _ hcover)
  refine (ENat.toENNReal_mono (hle.trans_eq hcard)).trans ?_
  have heq : ε / (k : ℝ) * ((k * J : ℕ) : ℝ) = ε * J := by
    push_cast
    field_simp
  simpa only [heq] using hJ

private theorem mem_initialSegment_iff {n N : ℕ} :
    n ∈ initialSegment N ↔ 0 < n ∧ n ≤ N :=
  Finset.mem_Icc

private theorem squareDivisors_eq_filter {n N : ℕ} (hn : n ∈ initialSegment N) :
    squareDivisors n = (initialSegment N).filter fun d => d ^ 2 ∣ n := by
  obtain ⟨hnpos, hnle⟩ := mem_initialSegment_iff.mp hn
  ext d
  simp only [squareDivisors, Finset.mem_filter, Nat.mem_divisors, mem_initialSegment_iff]
  have hdvd : d ^ 2 ∣ n → d ∣ n :=
    dvd_trans (dvd_pow_self _ (by decide))
  exact ⟨fun ⟨_, h⟩ => ⟨⟨Nat.pos_of_dvd_of_pos (hdvd h) hnpos,
    (Nat.le_of_dvd hnpos (hdvd h)).trans hnle⟩, h⟩,
    fun ⟨_, h⟩ => ⟨⟨hdvd h, hnpos.ne'⟩, h⟩⟩

private theorem sum_multiples {G : Type*} [AddCommMonoid G] (f : ℕ → G)
    (N : ℕ) {k : ℕ} (hk : 0 < k) :
    (∑ n ∈ (initialSegment N).filter (k ∣ ·), f n) =
      ∑ m ∈ initialSegment (N / k), f (k * m) := by
  symm
  refine Finset.sum_bij (fun m _ => k * m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hmp, hml⟩ := mem_initialSegment_iff.mp hm
    exact Finset.mem_filter.mpr ⟨mem_initialSegment_iff.mpr
      ⟨Nat.mul_pos hk hmp, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hk).mp hml⟩,
      dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hk hab
  · intro n hn
    obtain ⟨hn, q, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnp, hnl⟩ := mem_initialSegment_iff.mp hn
    exact ⟨q, mem_initialSegment_iff.mpr ⟨Nat.pos_of_ne_zero (by
      intro h; simp [h] at hnp), (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hnl)⟩, rfl⟩

/-- Contribution from a fixed square divisor root, normalized at the original cutoff. -/
private noncomputable def squareOrbitRow {Y : Type*} (T : Y → Y) (a b : ArithmeticSequence)
    (f : Y → ℂ) (y : Y) (N d : ℕ) : ℂ :=
  (∑ m ∈ initialSegment (N / d ^ 2), a d * (b m * f ((T^[d ^ 2 * m]) y))) / (N : ℂ)

private theorem squareOrbitRow_eq_zero {Y : Type*} (T : Y → Y) (a b : ArithmeticSequence)
    (f : Y → ℂ) (y : Y) {N d : ℕ} (h : d ∉ initialSegment N) :
    squareOrbitRow T a b f y N d = 0 := by
  have hq : N / d ^ 2 = 0 := by
    by_cases hd : d = 0
    · simp [hd]
    have hdN : N < d := by
      rw [mem_initialSegment_iff] at h
      omega
    exact Nat.div_eq_of_lt (hdN.trans_le (le_self_pow₀ (Nat.pos_of_ne_zero hd) (by decide)))
  simp [squareOrbitRow, hq, initialSegment]

private theorem orbitAverage_eq_tsum {Y : Type*} (T : Y → Y) (a b c : ArithmeticSequence)
    (f : Y → ℂ) (y : Y) (N : ℕ)
    (hc : ∀ n > 0, c n = ∑ d ∈ squareDivisors n, a d * b (n / d ^ 2)) :
    orbitAverage T c f y N = ∑' d, squareOrbitRow T a b f y N d := by
  classical
  rw [tsum_eq_sum (s := initialSegment N)
    (fun d hd => squareOrbitRow_eq_zero T a b f y hd)]
  simp only [orbitAverage, squareOrbitRow, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  calc
    _ = ∑ n ∈ initialSegment N, ∑ d ∈ initialSegment N,
        if d ^ 2 ∣ n then a d * (b (n / d ^ 2) * f ((T^[n]) y)) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hc n (mem_initialSegment_iff.mp hn).1, squareDivisors_eq_filter hn,
        Finset.sum_mul, ← Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ d ∈ initialSegment N, ∑ m ∈ initialSegment (N / d ^ 2),
        a d * (b m * f ((T^[d ^ 2 * m]) y)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have hp := pow_pos (mem_initialSegment_iff.mp hd).1 2
      rw [← Finset.sum_filter, sum_multiples _ _ hp]
      exact Finset.sum_congr rfl fun m _ => by rw [Nat.mul_div_cancel_left _ hp]

private theorem norm_squareOrbitRow_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (T : Y → Y) {a b : ArithmeticSequence} (ha : OneBounded a) (hb : OneBounded b)
    (f : C(Y, ℂ)) (y : Y) {N : ℕ} (hN : 0 < N) (d : ℕ) :
    ‖squareOrbitRow T a b f y N d‖ ≤ ‖f‖ * (1 / (d : ℝ) ^ 2) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  by_cases hd : d = 0
  · simp [hd, squareOrbitRow, initialSegment]
  have hdR : 0 < (d : ℝ) ^ 2 := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) _
  rw [squareOrbitRow, norm_div, Complex.norm_natCast, div_le_iff₀ hNR]
  calc
    _ ≤ ∑ _m ∈ initialSegment (N / d ^ 2), ‖f‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hmp := (mem_initialSegment_iff.mp hm).1
      rw [norm_mul, norm_mul]
      calc
        _ ≤ 1 * (1 * ‖f‖) := by
          gcongr
          · exact ha d (Nat.pos_of_ne_zero hd)
          · exact hb m hmp
          · exact ContinuousMap.norm_coe_le_norm f _
        _ = _ := by simp
    _ = ((N / d ^ 2 : ℕ) : ℝ) * ‖f‖ := by
      simp [initialSegment, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ ((N : ℝ) / (d : ℝ) ^ 2) * ‖f‖ := by
      gcongr
      apply (le_div_iff₀ hdR).mpr
      exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
    _ = ‖f‖ * (1 / (d : ℝ) ^ 2) * N := by ring

private theorem tendsto_squareOrbitRow {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (he : HasZeroOrbitBallEntropy T)
    (a b : ArithmeticSequence) (hb : O.{u} b) (f : C(Y, ℂ)) (y : Y) (d : ℕ) :
    Tendsto (fun N => squareOrbitRow T a b f y N d) atTop (𝓝 0) := by
  by_cases hd : d = 0
  · simp [hd, squareOrbitRow, initialSegment]
  let k := d ^ 2
  have hk : 0 < k := pow_pos (Nat.pos_of_ne_zero hd) _
  have hdiv : Tendsto (fun N : ℕ => N / k) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.div_le_div_right h) fun M => ?_
    exact ⟨M * k, (Nat.le_div_iff_mul_le hk).mpr le_rfl⟩
  have horbit := (hb Y (T^[k]) (hT.iterate k) (zeroEntropy_iterate he hk) f y).comp hdiv
  have hlimit : Tendsto (fun N : ℕ => ‖a d‖ * ‖orbitAverage (T^[k]) b f y (N / k)‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero, mul_zero] using horbit.norm.const_mul ‖a d‖
  refine squeeze_zero_norm' ?_ hlimit
  filter_upwards [eventually_ge_atTop k] with N hN
  have hq : 0 < N / k := Nat.div_pos hN hk
  have hqC : (↑(N / k) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast (hk.trans_le hN).ne'
  have hrow : squareOrbitRow T a b f y N d =
      (↑(N / k) : ℂ) / N * (a d * orbitAverage (T^[k]) b f y (N / k)) := by
    simp only [squareOrbitRow, orbitAverage, ← Finset.mul_sum, Function.iterate_mul, k]
    field_simp [k] at ⊢
  rw [hrow, norm_mul, norm_mul]
  refine mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (by exact_mod_cast Nat.div_le_self N k) (by positivity)

private theorem orthogonality_of_squareDivisors {a b c : ArithmeticSequence}
    (ha : OneBounded a) (hb : OneBounded b) (ho : O.{u} b)
    (hc : ∀ n > 0, c n = ∑ d ∈ squareDivisors n, a d * b (n / d ^ 2)) : O.{u} c := by
  intro Y _ _ _ T hT he f y
  have hs : Summable (fun d : ℕ => ‖f‖ * (1 / (d : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left _
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun N d => squareOrbitRow T a b f y N d) (g := fun _ => (0 : ℂ)) hs
    (tendsto_squareOrbitRow T hT he a b ho f y)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact norm_squareOrbitRow_le T ha hb f y hN)
  simpa only [tsum_zero, ← orbitAverage_eq_tsum T a b c f y _ hc] using ht

/-- The Möbius and Liouville forms of pointwise zero-entropy orthogonality are equivalent. -/
theorem pointwiseOrthogonality : pointwiseOrthogonalityStatement.{u} := by
  constructor
  · intro h
    refine orthogonality_of_squareDivisors (a := fun _ => 1)
      (fun _ _ => by simp) LocalUniformity.Arith.moebius_one_bounded h ?_
    intro n hn
    simpa only [one_mul] using liouvilleSquareDivisors n hn
  · intro h
    exact orthogonality_of_squareDivisors LocalUniformity.Arith.moebius_one_bounded
      LocalUniformity.Arith.liouville_one_bounded h moebiusSquareDivisors

end OrdinaryV89.ClassicalOrbits
