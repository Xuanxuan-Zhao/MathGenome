import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailCriteria
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignedObstruction
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Squarefree

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

noncomputable section

open private prefix_dvd_probability_tendsto prefix_dvd_probability_le from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw

private def unitDirection (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr hz)⟩

private theorem unitDirection_coe (z : ℂ) :
    (unitDirection z : ℂ) = if z = 0 then 1 else z / (‖z‖ : ℂ) := by
  by_cases hz : z = 0 <;> simp [unitDirection, hz]

private def alignedPhase (J : ℕ → ℂ) : Phase :=
  primePowerProduct ∅ (fun p k => unitDirection (J p) ^ k)

private theorem alignedPhase_prime (J : ℕ → ℂ) (p : ℕ) (hp : p.Prime) :
    alignedPhase J p = unitDirection (J p) := by
  simpa [alignedPhase] using
    (primePowerProduct_spec (∅ : Finset ℕ) (fun p k => unitDirection (J p) ^ k)).2
      p 1 hp (notMem_empty _) (by decide)

private theorem alignedPhase_complete (J : ℕ → ℂ) :
    IsCompletelyMultiplicative (alignedPhase J) := by
  refine ⟨(primePowerProduct_spec _ _).1.1, fun m n hm hn => ?_⟩
  have hprod (a : ℕ) : alignedPhase J a =
      a.factorization.prod (fun p k => unitDirection (J p) ^ k) := by
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    unfold alignedPhase primePowerProduct PrimePartsSpec.primePowerProduct
    rw [Finset.filter_true_of_mem (fun _ _ => notMem_empty _)]
    rfl
  simp only [hprod]
  rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.prod_add_index']
  · simp
  · intro p a b
    exact pow_add _ _ _

private theorem squarefree_alignment (J : ℕ → ℂ) (hJ : IsMultiplicative J) (n : ℕ) :
    Squarefree n → J n = (‖J n‖ : ℂ) * alignedPhase J n := by
  refine Nat.recOnPrimeCoprime (motive := fun m => Squarefree m → J m = (‖J m‖ : ℂ) * alignedPhase J m) ?_ ?_ ?_ n
  · simp
  · intro p k hp hk
    have hprime : J p = (‖J p‖ : ℂ) * alignedPhase J p := by
      rw [alignedPhase_prime J p hp, unitDirection_coe]
      split_ifs with h
      · simp [h]
      · rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]
    by_cases hz : k = 0
    · subst k
      simp [(alignedPhase_complete J).1, hJ.1]
    · have hk' := (Nat.squarefree_pow_iff hp.ne_one hz).mp hk
      simpa [hk'] using hprime
  · intro a b ha hb hab iha ihb hs
    obtain ⟨_, hsa, hsb⟩ := Nat.squarefree_mul_iff.mp hs
    have hmul := hJ.2 a b (by omega) (by omega) hab
    nth_rw 1 [hmul]
    rw [hmul, norm_mul, Complex.ofReal_mul,
      (alignedPhase_complete J).2 a b (by omega) (by omega), Circle.coe_mul]
    calc
      J a * J b = _ := by nth_rw 1 [iha hsa, ihb hsb]; ring

private theorem squarefree_tail_norm (J : ℕ → ℂ) (hJ : IsMultiplicative J)
    (D n : ℕ) (hn : Squarefree n) :
    ‖truncationError J (fun m => (alignedPhase J m : ℂ)) D n‖ =
      absoluteDivisorTail J D n := by
  rw [truncationError_eq_sum]
  have hs : ∀ d ∈ n.divisors.filter (D < ·),
      J d * (alignedPhase J (n / d) : ℂ) = (‖J d‖ : ℂ) * alignedPhase J n := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hp : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hp
    have hquot := Nat.div_pos (Nat.le_of_dvd hp hdvd) hdpos
    nth_rw 1 [squarefree_alignment J hJ d (hn.squarefree_of_dvd hdvd)]
    rw [mul_assoc,
      ← Circle.coe_mul, ← (alignedPhase_complete J).2 d (n / d) hdpos hquot,
      Nat.mul_div_cancel' hdvd]
  rw [Finset.sum_congr rfl hs, ← Finset.sum_mul, norm_mul, Circle.norm_coe, mul_one]
  rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  rfl

private def clippedWeight (J : ℕ → ℂ) (p : ℕ) : ℝ := min 1 ‖J p‖

private theorem clippedWeight_nonneg (J : ℕ → ℂ) (p : ℕ) :
    0 ≤ clippedWeight J p := le_min zero_le_one (norm_nonneg _)

private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private def weightedHits (J : ℕ → ℂ) (Q : Finset Nat.Primes) (n : ℕ) : ℝ :=
  ∑ p ∈ Q, clippedWeight J p * hit p n

private theorem weightedHits_le_tail (J : ℕ → ℂ) (Q : Finset Nat.Primes) (D n : ℕ)
    (hQ : ∀ p ∈ Q, D < (p : ℕ)) (hn : n ≠ 0) :
    weightedHits J Q n ≤ absoluteDivisorTail J D n := by
  classical
  simp only [weightedHits, hit, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  let S := Q.filter (fun p : Nat.Primes => (p : ℕ) ∣ n)
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  change ∑ p ∈ S, clippedWeight J p ≤ ∑ d ∈ n.divisors.filter (D < ·), ‖J d‖
  calc
    _ ≤ ∑ p ∈ S, ‖J (p : ℕ)‖ := Finset.sum_le_sum fun _ _ => min_le_right _ _
    _ = ∑ p ∈ S.map e, ‖J p‖ := (Finset.sum_map S e (fun p => ‖J p‖)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨hqQ, hdvd⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, hQ q hqQ⟩)
      (fun _ _ _ => norm_nonneg _)

private theorem exists_large_prime_mean (J : ℕ → ℂ) (hJ : ¬ PrimeTailCriterion J)
    (D : ℕ) (M : ℝ) : ∃ Q : Finset Nat.Primes, (∀ p ∈ Q, D < (p : ℕ)) ∧
      M < ∑ p ∈ Q, clippedWeight J p * ((p : ℕ) : ℝ)⁻¹ := by
  classical
  by_contra! h
  apply hJ
  let w := fun p : Nat.Primes => clippedWeight J p * ((p : ℕ) : ℝ)⁻¹
  suffices Summable w by simpa [PrimeTailCriterion, TailCriteriaSpec.PrimeTailCriterion, w, clippedWeight, div_eq_mul_inv] using this
  let small : Set Nat.Primes := {p | (p : ℕ) ≤ D}
  have hsmall : small.Finite := (Set.finite_le_nat D).preimage Subtype.val_injective.injOn
  refine summable_of_sum_le (c := M + ∑ p ∈ hsmall.toFinset, w p)
    (fun p => mul_nonneg (clippedWeight_nonneg J p) (by positivity)) (fun Q => ?_)
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun p : Nat.Primes => D < (p : ℕ)) w]
  apply add_le_add (h _ fun p hp => (Finset.mem_filter.mp hp).2)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => hsmall.mem_toFinset.mpr
    (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2))
    (fun p _ _ => mul_nonneg (clippedWeight_nonneg J p) (by positivity))

private theorem prefixAverage_mono_on (N : ℕ) {a b : ℕ → ℝ}
    (h : ∀ n ∈ Finset.Icc 1 N, a n ≤ b n) : prefixAverage N a ≤ prefixAverage N b :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem average_sum {ι : Type*} (N : ℕ) (S : Finset ι) (a : ι → ℕ → ℝ) :
    prefixAverage N (fun n => ∑ i ∈ S, a i n) = ∑ i ∈ S, prefixAverage N (a i) := by
  unfold prefixAverage CoreSpec.prefixAverage
  rw [Finset.sum_comm, Finset.sum_div]

private theorem average_sub (N : ℕ) (a b : ℕ → ℝ) :
    prefixAverage N (fun n => a n - b n) = prefixAverage N a - prefixAverage N b := by
  simp [prefixAverage, CoreSpec.prefixAverage, Finset.sum_sub_distrib, sub_div]

private theorem average_const_mul (N : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    prefixAverage N (fun n => c * a n) = c * prefixAverage N a := by
  simp only [prefixAverage, CoreSpec.prefixAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem average_const (N : ℕ) (hN : 0 < N) (c : ℝ) :
    prefixAverage N (fun _ => c) = c := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [prefixAverage, CoreSpec.prefixAverage, Nat.card_Icc, nsmul_eq_mul,
    mul_comm (N : ℝ), hn]

private theorem average_hit_tendsto (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N => prefixAverage N (hit d)) atTop (𝓝 (d : ℝ)⁻¹) := by
  let K := fun N : ℕ => max 1 N
  have hK : IsCutoffSequence K :=
    ⟨fun N => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
      tendsto_atTop_mono (fun N => le_max_right 1 N) tendsto_id⟩
  apply (prefix_dvd_probability_tendsto K hK d hd).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hKN : K N = N := max_eq_right hN
  have h := prefixEventProbability_eq_prefixAverage (K N) (hK.1 N) {n | d ∣ n}
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability at h
  rw [dite_eq_left (hK.1 N)] at h
  rw [h, hKN]
  congr 1
  ext n
  by_cases hn : d ∣ n <;> simp [hit, Set.indicator, hn]

private theorem average_hit_mul_tendsto (p q : Nat.Primes) :
    Tendsto (fun N => prefixAverage N (fun n => hit p n * hit q n)) atTop
      (𝓝 (if p = q then ((p : ℕ) : ℝ)⁻¹ else
        ((p : ℕ) : ℝ)⁻¹ * ((q : ℕ) : ℝ)⁻¹)) := by
  by_cases hpq : p = q
  · subst q
    rw [ite_eq_left rfl]
    apply (average_hit_tendsto p p.property.pos).congr
    intro N
    congr 1
    ext n
    by_cases h : (p : ℕ) ∣ n <;> simp [hit, h]
  · rw [ite_eq_right hpq]
    have hc : (p : ℕ).Coprime (q : ℕ) :=
      (Nat.coprime_primes p.property q.property).2 (fun h => hpq (Subtype.ext h))
    simp only [← mul_inv, ← Nat.cast_mul]
    apply (average_hit_tendsto (p * (q : ℕ)) (Nat.mul_pos p.property.pos q.property.pos)).congr
    intro N
    congr 1
    ext n
    have hiff : (p : ℕ) * q ∣ n ↔ (p : ℕ) ∣ n ∧ (q : ℕ) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h₁ : (p : ℕ) ∣ n <;> by_cases h₂ : (q : ℕ) ∣ n <;> simp [hit, hiff, h₁, h₂]

private def reciprocal (p : Nat.Primes) : ℝ := ((p : ℕ) : ℝ)⁻¹

private def centeredHit (p : Nat.Primes) (n : ℕ) : ℝ := hit p n - reciprocal p

private theorem average_centeredHit_mul_tendsto (p q : Nat.Primes) :
    Tendsto (fun N => prefixAverage N (fun n => centeredHit p n * centeredHit q n))
      atTop (𝓝 (if p = q then reciprocal p - reciprocal p ^ 2 else 0)) := by
  have hp := average_hit_tendsto p p.property.pos
  have hq := average_hit_tendsto q q.property.pos
  have hprod := average_hit_mul_tendsto p q
  change Tendsto _ _ (𝓝 (reciprocal p)) at hp
  change Tendsto _ _ (𝓝 (reciprocal q)) at hq
  change Tendsto _ _ (𝓝 (if p = q then reciprocal p else reciprocal p * reciprocal q)) at hprod
  have hlim := ((hprod.sub (hp.const_mul (reciprocal q))).sub
    (hq.const_mul (reciprocal p))).add
      (tendsto_const_nhds (x := reciprocal p * reciprocal q))
  have heq : ((if p = q then reciprocal p else reciprocal p * reciprocal q) -
      reciprocal q * reciprocal p - reciprocal p * reciprocal q +
      reciprocal p * reciprocal q) =
        if p = q then reciprocal p - reciprocal p ^ 2 else 0 := by
    split_ifs with h
    · subst q
      ring
    · ring
  rw [← heq]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hfun : (fun n => centeredHit p n * centeredHit q n) =
      fun n => ((hit p n * hit q n - reciprocal q * hit p n) -
        reciprocal p * hit q n) - (-(reciprocal p * reciprocal q)) := by
    ext n
    unfold centeredHit
    ring
  rw [hfun, average_sub, average_sub, average_sub, average_const_mul, average_const_mul,
    average_const N hN, sub_neg_eq_add]

private theorem diagonal_bound (J : ℕ → ℂ) (p : Nat.Primes) :
    (clippedWeight J p * clippedWeight J p) * (reciprocal p - reciprocal p ^ 2) ≤
      clippedWeight J p * reciprocal p := by
  have hw := clippedWeight_nonneg J p
  have hw' : clippedWeight J p ≤ 1 := min_le_left _ _
  have hr : 0 ≤ reciprocal p := by unfold reciprocal; positivity
  calc
    _ ≤ (clippedWeight J p * clippedWeight J p) * reciprocal p :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (mul_nonneg hw hw)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw hw') hr

private theorem weightedHits_low_event (J : ℕ → ℂ) (Q : Finset Nat.Primes) (ε : ℝ)
    (hε : 0 < ε) (hmean : 2 < ∑ p ∈ Q, clippedWeight J p * reciprocal p)
    (hlarge : 4 / ε < ∑ p ∈ Q, clippedWeight J p * reciprocal p) :
    ∀ᶠ N : ℕ in atTop, prefixEventProbability N {n | weightedHits J Q n ≤ 1} < ε := by
  classical
  let w := clippedWeight J
  let m := ∑ p ∈ Q, w p * reciprocal p
  let V := ∑ p ∈ Q, (w p * w p) * (reciprocal p - reciprocal p ^ 2)
  have hV : V ≤ m := Finset.sum_le_sum fun p _ => diagonal_bound J p
  have hlim : Tendsto (fun N => prefixAverage N (fun n => (weightedHits J Q n - m) ^ 2))
      atTop (𝓝 V) := by
    have step (p q : Nat.Primes) := (average_centeredHit_mul_tendsto p q).const_mul (w p * w q)
    have h := tendsto_finsetSum Q fun p _ => tendsto_finsetSum Q fun q _ => step p q
    have hv : (∑ p ∈ Q, ∑ q ∈ Q,
        (w p * w q) * (if p = q then reciprocal p - reciprocal p ^ 2 else 0)) = V := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Ne.symm hqp]
      · exact fun hn => (hn hp).elim
    rw [hv] at h
    apply h.congr
    intro N
    have hfun : (fun n => (weightedHits J Q n - m) ^ 2) =
        fun n => ∑ p ∈ Q, ∑ q ∈ Q,
          (w p * w q) * (centeredHit p n * centeredHit q n) := by
      ext n
      have hcenter : weightedHits J Q n - m = ∑ p ∈ Q, w p * centeredHit p n := by
        simp [weightedHits, m, w, centeredHit, mul_sub, Finset.sum_sub_distrib]
      rw [hcenter, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp only [hfun, average_sum, average_const_mul]
  have hm : 2 < m := hmean
  have hml : 4 < m * ε := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hlarge
  have ht : V < ε * (m - 1) ^ 2 := by
    have hsq : m ^ 2 / 4 ≤ (m - 1) ^ 2 := by nlinarith [sq_nonneg (m - 2)]
    have hm' := mul_lt_mul_of_pos_left hml (show 0 < m from by linarith)
    have hs := mul_le_mul_of_nonneg_left hsq hε.le
    nlinarith
  filter_upwards [hlim.eventually_lt_const ht, eventually_ge_atTop (1 : ℕ)] with N hN hpos
  have hbound : prefixEventProbability N {n | weightedHits J Q n ≤ 1} * (m - 1) ^ 2 ≤
      prefixAverage N (fun n => (weightedHits J Q n - m) ^ 2) := by
    rw [prefixEventProbability_eq_prefixAverage N hpos, mul_comm, ← average_const_mul]
    apply prefixAverage_mono_on
    intro n _
    by_cases hn : weightedHits J Q n ≤ 1
    · simp only [Set.indicator_of_mem (show n ∈ {n | weightedHits J Q n ≤ 1} from hn),
        Pi.one_apply, mul_one]
      have hx : m - 1 ≤ -(weightedHits J Q n - m) := by linarith
      nlinarith [mul_nonneg (show 0 ≤ m - 1 from by linarith)
        (show 0 ≤ 1 - weightedHits J Q n from sub_nonneg.mpr hn),
        sq_nonneg (1 - weightedHits J Q n)]
    · simpa [Set.indicator_of_notMem (show n ∉ {n | weightedHits J Q n ≤ 1} from hn)] using
        sq_nonneg (weightedHits J Q n - m)
  exact (lt_of_mul_lt_mul_right (hbound.trans_lt hN) (sq_nonneg _))

private theorem square_reciprocals_bound (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 3 / 4 - ((N : ℝ) + 1)⁻¹ := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hz : N = 0
    · subst N
      norm_num
    · have hi := ih (Nat.pos_of_ne_zero hz)
      rw [Finset.sum_range_succ]
      push_cast
      have h₁ : 0 < (N : ℝ) + 1 := by positivity
      have h₂ : 0 < (N : ℝ) + 2 := by positivity
      have hterm : (((N : ℝ) + 2) ^ 2)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ - ((N : ℝ) + 2)⁻¹ := by
        field_simp
        linarith
      rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
      push_cast at hi
      linarith

private theorem prefix_not_squarefree_le (N : ℕ) (hN : 0 < N) :
    (uniformPrefix N hN : Measure ℕ).real {n | ¬ Squarefree n} ≤ 3 / 4 := by
  let μ : Measure ℕ := uniformPrefix N hN
  let E (k : ℕ) : Set ℕ := {n | (k + 2) ^ 2 ∣ n}
  have hsupport : ∀ᵐ n ∂μ, n ∈ Set.Icc 1 N := by
    change ∀ᵐ n ∂ProbabilityTheory.uniformOn (Set.Icc 1 N), n ∈ Set.Icc 1 N
    exact ProbabilityTheory.ae_cond_of_forall_mem MeasurableSet.of_discrete fun _ hn => hn
  have hsub : {n : ℕ | ¬ Squarefree n} ≤ᵐ[μ] ⋃ k ∈ Finset.range N, E k := by
    filter_upwards [hsupport] with n hn hsq
    change ¬ Squarefree n at hsq
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, hd⟩ := hsq
    have hpn : p ≤ n := Nat.le_of_dvd hn.1 ((dvd_mul_right p p).trans hd)
    refine Set.mem_iUnion.mpr ⟨p - 2, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · have hn' := hn.2
      have hp' := hp.two_le
      omega
    · change (p - 2 + 2) ^ 2 ∣ n
      simpa [pow_two, Nat.sub_add_cancel hp.two_le] using hd
  calc
    _ ≤ μ.real (⋃ k ∈ Finset.range N, E k) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ ∑ k ∈ Finset.range N, μ.real (E k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h := prefix_dvd_probability_le N hN ((k + 2) ^ 2)
      push_cast at h ⊢
      exact h
    _ ≤ _ := (square_reciprocals_bound N hN).trans (sub_le_self _ (by positivity))

theorem signedObstruction : SignedObstructionSpec.signedObstructionStatement := by
  intro J hJ hdiv
  refine ⟨alignedPhase J, alignedPhase_complete J, ?_, 1 / 8, by norm_num, ?_⟩
  · intro p hp
    rw [alignedPhase_prime J p hp, unitDirection_coe]
  intro D
  obtain ⟨Q, hQ, hlarge⟩ := exists_large_prime_mean J hdiv D 32
  have hrare := weightedHits_low_event J Q (1 / 8) (by norm_num)
    (lt_trans (by norm_num) hlarge) (by norm_num; exact hlarge)
  let A : Set ℕ := {n | 1 < ‖truncationError J (fun m => (alignedPhase J m : ℂ)) D n‖}
  let B : Set ℕ := {n | ¬ Squarefree n}
  let C : Set ℕ := {n | weightedHits J Q n ≤ 1}
  change (1 : ℝ) / 8 ≤ liminf (fun N : ℕ => prefixEventProbability N A) atTop
  have hsub : Aᶜ ⊆ B ∪ C := by
    intro n hn
    by_cases hs : Squarefree n
    · right
      have ht : ¬ (1 < ‖truncationError J (fun m => (alignedPhase J m : ℂ)) D n‖) := hn
      rw [squarefree_tail_norm J hJ D n hs] at ht
      exact (weightedHits_le_tail J Q D n hQ hs.ne_zero).trans (le_of_not_gt ht)
    · exact Or.inl hs
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop
    (fun N => prefixEventProbability_le_one N A))
  filter_upwards [hrare, eventually_ge_atTop (1 : ℕ)] with N hC hN
  have hpos : 0 < N := hN
  have hB := prefix_not_squarefree_le N hpos
  change prefixEventProbability N C < 1 / 8 at hC
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability at hC ⊢
  rw [dite_eq_left hpos] at hC ⊢
  have hcompl := (measureReal_mono (μ := (uniformPrefix N hpos : Measure ℕ)) hsub).trans
    (measureReal_union_le B C)
  have hadd := measureReal_add_measureReal_compl (μ := (uniformPrefix N hpos : Measure ℕ))
    (s := A) MeasurableSet.of_discrete
  have h1 : (uniformPrefix N hpos : Measure ℕ).real Set.univ = 1 := probReal_univ
  change (uniformPrefix N hpos : Measure ℕ).real B ≤ 3 / 4 at hB
  linarith

end
end ArithmeticShiftLaws
