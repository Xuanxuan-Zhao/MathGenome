import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitLog
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalLabels
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Filter MeasureTheory Finset Metric
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.LocalLabels

open LocalLabelsSpec

noncomputable abbrev unitPart := @LocalLabelsSpec.unitPart
noncomputable abbrev removedPart := @LocalLabelsSpec.removedPart

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private theorem unitPart_ne_zero (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A) (n : ℕ) :
    χ (unitPart χ G n) ≠ 0 := by
  classical
  change χ (∏ p ∈ n.primeFactors.filter (· ∉ (∅ : Finset ℕ)),
    unitLabel χ G p (primeExponent p n)) ≠ 0
  rw [map_prod]
  refine prod_ne_zero_iff.mpr fun p _ => ?_
  unfold unitLabel
  split <;> simp_all

theorem split : splitStatement := by
  intro A _ _ χ b hb hI G hG
  have hu := primePowerProduct_spec ∅ (unitLabel χ G)
  have hr := primePowerProduct_spec ∅ (removedLabel χ G)
  refine ⟨hu.1, hr.1, fun n hn => ⟨(UnitLog.unitIff χ b hb hI _).2
    (unitPart_ne_zero χ G n), ?_⟩, fun p k hp hk =>
    ⟨hu.2 p k hp (by simp) hk, hr.2 p k hp (by simp) hk⟩⟩
  classical
  have hprod := primePowerProduct_unique ∅ (fun p k => G (p ^ k)) G hG.1
    (fun m n hm hn _ _ h => hG.2 m n hm hn h)
    (fun _ _ _ _ _ => rfl) n hn (by simp [Avoids, CoreSpec.Avoids])
  rw [hprod]
  change (∏ p ∈ n.primeFactors.filter (· ∉ (∅ : Finset ℕ)), G (p ^ primeExponent p n)) =
    (∏ p ∈ n.primeFactors.filter (· ∉ (∅ : Finset ℕ)), removedLabel χ G p (primeExponent p n)) *
    (∏ p ∈ n.primeFactors.filter (· ∉ (∅ : Finset ℕ)), unitLabel χ G p (primeExponent p n))
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  unfold unitLabel removedLabel
  split <;> simp_all

private noncomputable def polarPhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

theorem coordinates : coordinatesStatement := by
  intro A _ _ χ b hb hI G
  let H := unitPart χ G
  let z : ℕ → ℂ := fun n => χ (H n)
  have hz (n : ℕ) : z n ≠ 0 := unitPart_ne_zero χ G n
  have hH : IsMultiplicative H := (primePowerProduct_spec ∅ (unitLabel χ G)).1
  have hz1 : z 1 = 1 := by simp [z, hH.1]
  have hzm (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
      z (m * n) = z m * z n := by simp only [z, hH.2 m n hm hn hc, map_mul]
  let v : Phase := fun n => polarPhase (z n) (hz n)
  let σ (n : ℕ) := Real.log ‖z n‖
  let x (n : ℕ) := UnitLog.logOneAdd b ((z n)⁻¹ • H n - 1)
  have hcoords (n : ℕ) := UnitLog.coordinates χ b hb hI (H n) (hz n)
  let a (n : ℕ) : RingHom.ker χ.toRingHom := ⟨x n, (hcoords n).1⟩
  refine ⟨v, σ, a, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change z 1 / (↑‖z 1‖ : ℂ) = 1
    simp [hz1]
  · intro m n hm hn hc
    apply Subtype.ext
    change z (m * n) / (↑‖z (m * n)‖ : ℂ) =
      (z m / (↑‖z m‖ : ℂ)) * (z n / (↑‖z n‖ : ℂ))
    rw [hzm m n hm hn hc, Complex.norm_mul, Complex.ofReal_mul, div_mul_div_comm]
  · intro m n hm hn hc
    dsimp [σ]
    rw [hzm m n hm hn hc, Complex.norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (hz m)) (norm_ne_zero_iff.mpr (hz n))]
  · intro m n hm hn hc
    apply Subtype.ext
    change x (m * n) = x m + x n
    have he : (z m * z n) • UnitLog.exp b (x m + x n) = H (m * n) := by
      rw [hH.2 m n hm hn hc, UnitLog.expAdd (RingHom.ker χ.toRingHom) b hb hI
        (x m) (a m).property (x n) (a n).property, mul_smul_mul_comm,
        (hcoords m).2.1, (hcoords n).2.1]
    exact ((hcoords (m * n)).2.2 _ _ ((RingHom.ker χ.toRingHom).add_mem
      (a m).property (a n).property) he).2.symm
  · intro n _
    have hp : (v n : ℂ) * (Real.exp (σ n) : ℂ) = z n := by
      change (z n / (↑‖z n‖ : ℂ)) * (↑(Real.exp (Real.log ‖z n‖)) : ℂ) = z n
      rw [Real.exp_log (norm_pos_iff.mpr (hz n)), div_mul_cancel₀]
      exact_mod_cast norm_ne_zero_iff.mpr (hz n)
    rw [hp]
    exact (hcoords n).2.1.symm


private theorem pow_dvd_of_exponent {p n k : ℕ} (hp : p.Prime)
    (hk : k ≤ primeExponent p n) : p ^ k ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  exact (hp.pow_dvd_iff_le_factorization hn).2 hk

private theorem prime_pow_measure_le (N : ℕ) (hN : 0 < N) (p k : ℕ) (hp : p.Prime) :
    (uniformPrefix N hN : Measure ℕ) {n | p ^ k ∣ n} ≤
      ENNReal.ofReal (((p : ℝ) ^ k)⁻¹) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (prime_pow_dvd_probability_le N hN p k hp)

theorem tailBound : tailBoundStatement := by
  intro A _ _ χ G N hN y
  classical
  let μ : Measure ℕ := uniformPrefix N hN
  let E (p : ℕ) : Set ℕ :=
    if y < p ∧ p.Prime ∧ χ (G p) = 0 then {n | p ^ 1 ∣ n} else ∅
  let F (p : ℕ) : Set ℕ :=
    if y < p ∧ p.Prime then {n | p ^ 2 ∣ n} else ∅
  have hsub : removedAbove χ G y ⊆ (⋃ p, E p) ∪ ⋃ p, F p := by
    rintro n ⟨p, hp, hy, hzero⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < primeExponent p n :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    by_cases h : primeExponent p n = 1
    · left
      refine Set.mem_iUnion.mpr ⟨p, ?_⟩
      have hz : χ (G p) = 0 := by simpa [h] using hzero
      simpa [E, hy, hpp, hz] using pow_dvd_of_exponent hpp (k := 1) h.ge
    · right
      refine Set.mem_iUnion.mpr ⟨p, ?_⟩
      simpa [F, hy, hpp] using pow_dvd_of_exponent hpp (k := 2) (by omega)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum fun p => ?_)
    by_cases hy : y < p
    · by_cases hp : p.Prime ∧ χ (G p) = 0
      · simpa [E, hy, hp.1, hp.2, zeroPrimeWeight, μ] using
          prime_pow_measure_le N hN p 1 hp.1
      · simp [E, hy, hp]
    · simp [E, hy]
  · refine (measure_iUnion_le F).trans (ENNReal.tsum_le_tsum fun p => ?_)
    by_cases hy : y < p
    · by_cases hp : p.Prime
      · simpa [F, hy, hp, primeSquareWeight, μ] using prime_pow_measure_le N hN p 2 hp
      · simp [F, hy, hp]
    · simp [F, hy]

private theorem primeSquareWeight_summable : Summable primeSquareWeight := by
  refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_nonneg_of_le ?_ ?_
  · intro p
    unfold primeSquareWeight
    split <;> positivity
  · intro p
    unfold primeSquareWeight
    split
    · rw [one_div]
    · positivity

private theorem weight_tail_vanishes {w : ℕ → ℝ} (hw : Summable w) :
    Tendsto (fun y : ℕ => ∑' p : ℕ, if y < p then ENNReal.ofReal (w p) else 0)
      atTop (𝓝 0) := by
  have ht : Tendsto (Finset.range : ℕ → Finset ℕ) atTop atTop := tendsto_finset_range
  have h := (ENNReal.tendsto_tsum_compl_atTop_zero hw.tsum_ofReal_ne_top).comp
    (ht.comp (tendsto_add_atTop_nat 1))
  convert h using 1
  ext y
  simp only [Function.comp_apply]
  calc
    _ = ∑' p, ({p : ℕ | p ∉ range (y + 1)} : Set ℕ).indicator
        (fun p => ENNReal.ofReal (w p)) p :=
      tsum_congr fun p => by simp [Set.indicator, not_le]
    _ = _ := (_root_.tsum_subtype _ _).symm

private theorem removedPart_eq_small_product (χ : A →ₐ[ℂ] ℂ) (G : ℕ → A)
    {y n : ℕ} (hn : n ∉ removedAbove χ G y) :
    removedPart χ G n =
      ∏ p ∈ (range (y + 1)).filter Nat.Prime,
        if primeExponent p n = 0 then 1 else removedLabel χ G p (primeExponent p n) := by
  classical
  let f (p : ℕ) := if primeExponent p n = 0 then 1 else removedLabel χ G p (primeExponent p n)
  let Q := (range (y + 1)).filter Nat.Prime
  have hmem (p : ℕ) : p ∈ n.primeFactors ↔ primeExponent p n ≠ 0 :=
    (Nat.support_factorization n) ▸ (Finsupp.mem_support_iff (f := n.factorization) (a := p))
  change (∏ p ∈ n.primeFactors.filter (· ∉ (∅ : Finset ℕ)),
    removedLabel χ G p (primeExponent p n)) = ∏ p ∈ Q, f p
  rw [filter_true_of_mem (fun _ _ => notMem_empty _)]
  calc
    _ = ∏ p ∈ n.primeFactors, f p :=
      prod_congr rfl fun p hp => by simp [f, (hmem p).mp hp]
    _ = ∏ p ∈ n.primeFactors ∩ Q, f p := by
      symm
      refine prod_subset inter_subset_left fun p hp hp' => ?_
      have hpQ : p ∉ Q := fun h => hp' (mem_inter.mpr ⟨hp, h⟩)
      have hyp : y < p := by
        by_contra! h
        exact hpQ (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩)
      have hz : χ (G (p ^ primeExponent p n)) ≠ 0 := fun h => hn ⟨p, hp, hyp, h⟩
      simp [f, removedLabel, hz]
    _ = _ := by
      refine prod_subset inter_subset_right fun p hp hp' => ?_
      have hnp : p ∉ n.primeFactors := fun h => hp' (mem_inter.mpr ⟨h, hp⟩)
      simp [f, not_not.mp (mt (hmem p).mpr hnp)]

theorem finiteTable : finiteTableStatement := by
  intro A _ _ χ G hsum ε hε
  classical
  have hε' : 0 < ε / 2 := by positivity
  have hεE : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr hε'
  have ht := (weight_tail_vanishes hsum).add (weight_tail_vanishes primeSquareWeight_summable)
  rw [add_zero] at ht
  obtain ⟨y, hy⟩ := (ht.eventually_lt_const hεE).exists
  let Q := (range (y + 1)).filter Nat.Prime
  have hQ : IsPrimeSet Q := fun _ hp => (mem_filter.mp hp).2
  have htK : Tendsto (fun k : ℕ => (Q.card : ℝ) * ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)).const_mul (Q.card : ℝ)
  obtain ⟨k, hk⟩ := (htK.eventually_lt_const hε').exists
  let table (a : Q → Fin (k + 1)) : A :=
    ∏ p : Q, if (a p : ℕ) = 0 then 1 else removedLabel χ G p (a p)
  refine ⟨Q, hQ, k, table, fun N hN => ?_⟩
  let μ : Measure ℕ := uniformPrefix N hN
  let E (p : ℕ) : Set ℕ := {n | p ^ k ∣ n}
  have hE : μ (⋃ p ∈ Q, E p) < ENNReal.ofReal (ε / 2) := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hε'.le]
    calc
      μ.real (⋃ p ∈ Q, E p) ≤ ∑ p ∈ Q, μ.real (E p) := measureReal_biUnion_finset_le Q E
      _ ≤ ∑ _p ∈ Q, ((2 : ℝ)⁻¹) ^ k := by
        refine sum_le_sum fun p hp => (prime_pow_dvd_probability_le N hN p k (hQ p hp)).trans ?_
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by
          exact_mod_cast (hQ p hp).two_le)) _
      _ < ε / 2 := by simpa using hk
  have hsub : {n | ¬ ∃ a : Q → Fin (k + 1),
      (∀ p : Q, primeExponent p n = (a p : ℕ)) ∧ removedPart χ G n = table a} ⊆
      removedAbove χ G y ∪ ⋃ p ∈ Q, E p := by
    intro n hn
    by_contra hout
    have ha (p : Q) : primeExponent p n < k + 1 := by
      by_contra! hh
      exact hout (Or.inr (Set.mem_iUnion₂.mpr
        ⟨p, p.property, pow_dvd_of_exponent (hQ p p.property) (by omega)⟩))
    let a (p : Q) : Fin (k + 1) := ⟨primeExponent p n, ha p⟩
    exact hn ⟨a, fun _ => rfl, by
      rw [removedPart_eq_small_product χ G (fun h => hout (Or.inl h))]
      change (∏ p ∈ Q, _) = _
      exact (prod_coe_sort Q _).symm⟩
  calc
    _ ≤ μ (removedAbove χ G y) + μ (⋃ p ∈ Q, E p) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add ((tailBound χ G N hN y).trans_lt hy) hE
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε'.le hε'.le, add_halves]


open MvPolynomial in
theorem observations : observationsStatement := by
  intro A _ _ _ χ b hb
  classical
  let I := RingHom.ker χ.toRingHom
  let d := Module.finrank ℝ I
  let B : Module.Basis (Fin d) ℝ I := Module.finBasis ℝ I
  refine ⟨d, B, fun r L => ?_⟩
  let c (k : ℕ) : ℂ := 1 / (k.factorial : ℂ)
  let P (j : ℕ) : MvPolynomial (Fin d) ℂ :=
    ∑ k ∈ range b, ∑ t : Fin k → Fin d,
      C (c k * L j (r * ∏ i : Fin k, (B (t i) : A))) * ∏ i : Fin k, X (t i)
  refine ⟨P, fun j => ?_, fun j x => ?_⟩
  · apply totalDegree_finsetSum_le
    intro k hk
    apply totalDegree_finsetSum_le
    intro t _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_finsetProd _ _).trans (by simpa using
      (Nat.le_sub_one_of_lt (mem_range.mp hk) : k ≤ b - 1))
  · let z (i : Fin d) : ℂ := ((B.repr x i : ℝ) : ℂ)
    have hsum : ∑ i : Fin d, z i • (B i : A) = (x : A) := by
      have h := congrArg (fun s : I => (s : A)) (B.sum_repr x)
      simpa only [z, Complex.coe_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    have hpow (k : ℕ) : (x : A) ^ k =
        ∑ t : Fin k → Fin d, (∏ i : Fin k, z (t i)) • ∏ i : Fin k, (B (t i) : A) := by
      calc
        _ = ∏ _i : Fin k, ∑ l : Fin d, z l • (B l : A) := by simp [hsum]
        _ = ∑ t : Fin k → Fin d, ∏ i : Fin k, z (t i) • (B (t i) : A) :=
          Fintype.prod_sum _
        _ = _ := by
          apply sum_congr rfl
          intro t _
          simp only [Algebra.smul_def, map_prod, ← prod_mul_distrib]
    change L j (r * ∑ k ∈ range b, c k • (x : A) ^ k) = eval z (P j)
    simp only [P, map_sum, map_mul, eval_C, eval_X, map_prod, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [hpow]
    simp only [smul_sum, mul_sum, map_sum, smul_smul, mul_smul_comm, map_smul, smul_eq_mul]
    apply sum_congr rfl
    intro t _
    ring

private noncomputable def prefixMean (N : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun := prefixAverage N
  map_add' f g := by simp [prefixAverage, CoreSpec.prefixAverage, sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [prefixAverage, CoreSpec.prefixAverage, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sum, mul_div_assoc]
    rfl

private theorem prefixMean_const (N : ℕ) (_hN : 0 < N) (c : ℝ) :
    prefixMean N (fun _ => c) = c := by
  have hNR : (N : ℝ) ≠ 0 := by positivity
  change (∑ _n ∈ Icc 1 N, c) / (N : ℝ) = c
  rw [sum_const, Nat.card_Icc]
  simp [nsmul_eq_mul, mul_comm _ c, hNR]

private theorem prefixMean_indicator (N : ℕ) (hN : 0 < N) (E : Set ℕ) (c : ℝ) :
    prefixMean N (E.indicator fun _ => c) = (uniformPrefix N hN : Measure ℕ).real E * c := by
  change prefixAverage N _ = _
  rw [prefixAverage_eq_integral N hN]
  simpa only [smul_eq_mul] using integral_indicator_const
    (μ := (uniformPrefix N hN : Measure ℕ)) (s := E) c MeasurableSet.of_discrete

private theorem prefixMean_mono {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 N, f n ≤ g n) : prefixMean N f ≤ prefixMean N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private noncomputable def hit (p n : ℕ) : ℝ :=
  if primeExponent p n = 1 then 1 else 0

private noncomputable def hitRate (p : ℕ) : ℝ :=
  (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹

private theorem hitRate_bounds {p : ℕ} (hp : p.Prime) :
    (p : ℝ)⁻¹ / 2 ≤ hitRate p ∧ hitRate p ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0 : ℝ) < p := by linarith
  have hi : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hisq : ((p : ℝ) ^ 2)⁻¹ ≤ (p : ℝ)⁻¹ * (1 / 2) := by
    rw [← inv_pow, pow_two]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  unfold hitRate
  constructor
  · linarith
  · linarith [show 0 ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]

private theorem hit_mean (N : ℕ → ℕ) (hN : IsCutoffSequence N) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun j => prefixMean (N j) (hit p)) atTop (𝓝 (hitRate p)) := by
  have hh : hit p = {n | primeExponent p n = 1}.indicator (fun _ => (1 : ℝ)) := by
    ext n
    simp [hit, Set.indicator]
  simp_rw [hh, prefixMean_indicator _ (hN.1 _), mul_one]
  simpa [hitRate] using
    exact_one_probability_tendsto N hN {p} (by simpa [IsPrimeSet, CoreSpec.IsPrimeSet] using hp)

private theorem hit_pair_mean (N : ℕ → ℕ) (hN : IsCutoffSequence N) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Tendsto (fun j => prefixMean (N j) (fun n => hit p n * hit q n))
      atTop (𝓝 (hitRate p * hitRate q)) := by
  have hh : (fun n => hit p n * hit q n) =
      {n | primeExponent p n = 1 ∧ primeExponent q n = 1}.indicator (fun _ => (1 : ℝ)) := by
    ext n
    by_cases h : primeExponent p n = 1 <;> simp [hit, h, Set.indicator]
  have hQ : IsPrimeSet {p, q} := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  simp_rw [hh, prefixMean_indicator _ (hN.1 _), mul_one]
  simpa [hitRate, hne] using
    exact_one_probability_tendsto N hN {p, q} hQ

private theorem hit_variance (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (Q : Finset ℕ) (hQ : IsPrimeSet Q) :
    Tendsto (fun j => prefixMean (N j) (fun n =>
      ((∑ p ∈ Q, hit p n) - ∑ p ∈ Q, hitRate p) ^ 2)) atTop
      (𝓝 (∑ p ∈ Q, (hitRate p - hitRate p ^ 2))) := by
  classical
  let f (p n : ℕ) := hit p n - hitRate p
  have he (j : ℕ) (p q : ℕ) :
      prefixMean (N j) (fun n => f p n * f q n) =
        prefixMean (N j) (fun n => hit p n * hit q n) -
        hitRate q * prefixMean (N j) (hit p) - hitRate p * prefixMean (N j) (hit q) +
        hitRate p * hitRate q := by
    have hfun : (fun n => f p n * f q n) =
        (fun n => hit p n * hit q n) - hitRate q • hit p - hitRate p • hit q +
          (fun _ => hitRate p * hitRate q) := by
      ext n
      simp [f, smul_eq_mul]
      ring
    rw [hfun, map_add, map_sub, map_sub, map_smul, map_smul, prefixMean_const _ (hN.1 j)]
    rfl
  have hterm (p q : ℕ) (hp : p ∈ Q) (hq : q ∈ Q) :
      Tendsto (fun j => prefixMean (N j) (fun n => f p n * f q n)) atTop
        (𝓝 (if p = q then hitRate p - hitRate p ^ 2 else 0)) := by
    simp_rw [he]
    have h1 := hit_mean N hN (hQ p hp)
    have h2 := hit_mean N hN (hQ q hq)
    by_cases h : p = q
    · subst q
      simp only [ite_true]
      have hf : (fun n => hit p n * hit p n) = hit p := by
        ext n
        unfold hit
        split <;> simp
      rw [hf]
      have hval : hitRate p - hitRate p * hitRate p - hitRate p * hitRate p +
          hitRate p * hitRate p = hitRate p - hitRate p ^ 2 := by ring
      simpa only [hval] using
        ((h1.sub (h1.const_mul (hitRate p))).sub (h1.const_mul (hitRate p))).add
          (tendsto_const_nhds (x := hitRate p * hitRate p))
    · simp only [h, ite_false]
      have hval : hitRate p * hitRate q - hitRate q * hitRate p -
          hitRate p * hitRate q + hitRate p * hitRate q = 0 := by ring
      simpa only [hval] using
        (((hit_pair_mean N hN (hQ p hp) (hQ q hq) h).sub
          (h1.const_mul (hitRate q))).sub (h2.const_mul (hitRate p))).add
            (tendsto_const_nhds (x := hitRate p * hitRate q))
  have hh := tendsto_finsetSum Q fun p hp => tendsto_finsetSum Q fun q hq => hterm p q hp hq
  have hd (p : ℕ) (hp : p ∈ Q) :
      (∑ q ∈ Q, if p = q then hitRate p - hitRate p ^ 2 else 0) =
        hitRate p - hitRate p ^ 2 := by
    rw [sum_eq_single_of_mem p hp]
    · simp
    · intro q _ hne
      simp [Ne.symm hne]
  convert hh using 1
  · funext j
    have hf : (fun n => ((∑ p ∈ Q, hit p n) - ∑ p ∈ Q, hitRate p) ^ 2) =
        ∑ p ∈ Q, ∑ q ∈ Q, (fun n => f p n * f q n) := by
      funext n
      simp only [Finset.sum_apply]
      simp [f, ← sum_sub_distrib, sq, sum_mul_sum]
    rw [hf]
    simp only [map_sum]
  · congr 1
    exact sum_congr rfl fun p hp => (hd p hp).symm

private theorem many_hits_zero (χ : A →ₐ[ℂ] ℂ) {b : ℕ}
    (hI : (RingHom.ker χ.toRingHom) ^ b = ⊥) (G : ℕ → A) (hG : IsMultiplicative G)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ χ (G p) = 0) {n : ℕ} (hn : 0 < n)
    (hc : (b : ℝ) ≤ ∑ p ∈ Q, hit p n) : G n = 0 := by
  classical
  let S := Q.filter (fun p => primeExponent p n = 1)
  have hcard : (∑ p ∈ Q, hit p n) = (S.card : ℝ) := by
    simp [S, hit]
  rw [hcard] at hc
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq (show b ≤ S.card by exact_mod_cast hc)
  have hTsub : T ⊆ n.primeFactors := by
    intro p hp
    have he := (mem_filter.mp (hTS hp)).2
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    change primeExponent p n ≠ 0
    simp [he]
  have hzero : (∏ p ∈ T, G (p ^ primeExponent p n)) = 0 := by
    have hm := Ideal.prod_mem_prod (s := T) (I := fun _ => RingHom.ker χ.toRingHom)
      (x := fun p => G (p ^ primeExponent p n)) (by
        intro p hp
        obtain ⟨hpQ, he⟩ := mem_filter.mp (hTS hp)
        change χ (G (p ^ primeExponent p n)) = 0
        simpa [he] using (hQ p hpQ).2)
    rw [prod_const, hTcard, hI] at hm
    exact hm
  have hprod := primePowerProduct_unique ∅ (fun p k => G (p ^ k)) G hG.1
    (fun m n hm hn _ _ h => hG.2 m n hm hn h)
    (fun _ _ _ _ _ => rfl) n hn (by simp [Avoids, CoreSpec.Avoids])
  rw [hprod]
  change (∏ p ∈ n.primeFactors.filter (· ∉ (∅ : Finset ℕ)), G (p ^ primeExponent p n)) = 0
  rw [filter_true_of_mem (fun _ _ => notMem_empty _), ← prod_sdiff hTsub, hzero, mul_zero]

theorem vanishes : vanishesStatement := by
  intro A _ _ χ b _hb hI G hG hdiv N hN
  classical
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := 1 - a
    have hε : 0 < ε := sub_pos.mpr ha
    have hw (p : ℕ) : 0 ≤ zeroPrimeWeight χ G p := by
      unfold zeroPrimeWeight
      split <;> positivity
    have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg hw).mp hdiv
    obtain ⟨k, hk⟩ := (hd.eventually_gt_atTop (2 * max (2 * (b : ℝ)) (4 / ε))).exists
    let Q := (range k).filter (fun p => p.Prime ∧ χ (G p) = 0)
    have hQ (p : ℕ) (hp : p ∈ Q) := (mem_filter.mp hp).2
    let M : ℝ := ∑ p ∈ Q, hitRate p
    have hM : max (2 * (b : ℝ)) (4 / ε) < M := by
      have hh : (∑ p ∈ range k, zeroPrimeWeight χ G p) / 2 ≤ M := by
        rw [show (∑ p ∈ range k, zeroPrimeWeight χ G p) = ∑ p ∈ Q, (p : ℝ)⁻¹ by
          simp [Q, zeroPrimeWeight, sum_filter], sum_div]
        exact sum_le_sum fun p hp => (hitRate_bounds (hQ p hp).1).1
      linarith
    have hMb : 2 * (b : ℝ) < M := (le_max_left _ _).trans_lt hM
    have hMε : 4 / ε < M := (le_max_right _ _).trans_lt hM
    have hMpos : 0 < M := (by positivity : 0 < 4 / ε).trans hMε
    have hgap : M < ε * (M - b) ^ 2 := by
      have h1 : 4 < M * ε := (div_lt_iff₀ hε).mp hMε
      have h2 : M ^ 2 < 4 * (M - b) ^ 2 := by nlinarith
      nlinarith [mul_pos hε (sub_pos.mpr h2), mul_pos hMpos (sub_pos.mpr h1)]
    have hv := hit_variance N hN Q (fun p hp => (hQ p hp).1)
    have hvle : (∑ p ∈ Q, (hitRate p - hitRate p ^ 2)) ≤ M :=
      sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)
    filter_upwards [hv.eventually_lt_const (hvle.trans_lt hgap)] with j hj
    let E : Set ℕ := {n | G n = 0}
    have hcheb : (1 - (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real E) * (M - b) ^ 2 ≤
        prefixMean (N j) (fun n => ((∑ p ∈ Q, hit p n) - M) ^ 2) := by
      rw [← probReal_univ (μ := (uniformPrefix (N j) (hN.1 j) : Measure ℕ)),
        ← measureReal_compl MeasurableSet.of_discrete, ← prefixMean_indicator]
      refine prefixMean_mono fun n hn => ?_
      by_cases hnE : n ∈ E
      · simpa [Set.indicator, hnE] using
          (sq_nonneg ((∑ p ∈ Q, hit p n) - M))
      have hc : (∑ p ∈ Q, hit p n) < (b : ℝ) :=
        lt_of_not_ge fun h => hnE (many_hits_zero χ hI G hG Q hQ (mem_Icc.mp hn).1 h)
      rw [Set.indicator_of_mem (show n ∈ Eᶜ from hnE)]
      nlinarith
    have hs : 0 < (M - b) ^ 2 := by
      apply sq_pos_of_pos
      linarith [show 0 ≤ (b : ℝ) by positivity]
    have hlt := (lt_of_mul_lt_mul_right (hcheb.trans_lt hj) hs.le)
    change a < (uniformPrefix (N j) (hN.1 j) : Measure ℕ).real E
    dsimp [ε] at hlt
    linarith
  · intro a ha
    exact Eventually.of_forall fun _ => measureReal_le_one.trans_lt ha

theorem observationFactorization : observationFactorizationStatement := by
  intro A _ _ _ χ b hb hI G
  obtain ⟨v, σ, a, hv, hσ, ha, hG⟩ := coordinates χ b hb hI G
  obtain ⟨d, B, hB⟩ := observations χ b hb
  refine ⟨v, σ, a, d, B, hv, hσ, ha, fun r L => ?_⟩
  obtain ⟨P, hdeg, heval⟩ := hB r L
  refine ⟨P, hdeg, fun j n hn => ?_⟩
  rw [hG n hn, mul_smul_comm, map_smul, smul_eq_mul, heval]

end ArithmeticShiftLaws.LocalLabels
