import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineSplit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineExtraction
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Group.Tannery

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits

open AffineSplitSpec AffineExtractionSpec
open private radial_integer_bound radial_direction from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineExtraction

noncomputable section
open Classical

private def primeProduct (b : ℕ → ℂ) (n : Positive) : ℂ :=
  n.val.factorization.prod (fun p v => b p ^ v)

private theorem primeProduct_mul (b : ℕ → ℂ) : IsCompletelyMultiplicative (primeProduct b) := by
  intro m n
  change (m.val * n.val).factorization.prod _ = _
  rw [Nat.factorization_mul m.ne_zero n.ne_zero]
  exact Finsupp.prod_add_index' (fun p => pow_zero (b p)) (fun p => pow_add (b p))

private theorem primeProduct_pow (b : ℕ → ℂ) (p : Nat.Primes) (v : ℕ) :
    primeProduct b (affinePrimePower p v) = b p.val ^ v := by
  simp [primeProduct, AffineFactorsSpec.affinePrimePower, p.property.factorization_pow,
    Finsupp.prod_single_index]

private theorem primeProduct_bound (b : ℕ → ℂ) (hb : ∀ p, ‖b p‖ ≤ 1) (n : Positive) :
    ‖primeProduct b n‖ ≤ 1 := by
  rw [primeProduct, Nat.prod_factorization_eq_prod_primeFactors]
  refine (Finset.norm_prod_le _ _).trans ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb p))

private theorem norm_prod_difference {α : Type*} (S : Finset α) (a b : α → ℂ)
    (ha : ∀ p ∈ S, ‖a p‖ ≤ 1) (hb : ∀ p ∈ S, ‖b p‖ ≤ 1) :
    ‖(∏ p ∈ S, a p) - ∏ p ∈ S, b p‖ ≤ ∑ p ∈ S, ‖a p - b p‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    simp only [Finset.prod_insert hp, Finset.sum_insert hp]
    have hab := ih (fun q hq => ha q (Finset.mem_insert_of_mem hq))
      (fun q hq => hb q (Finset.mem_insert_of_mem hq))
    have hprod : ‖∏ q ∈ S, a q‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun q hq => ha q (Finset.mem_insert_of_mem hq)))
    rw [show a p * (∏ q ∈ S, a q) - b p * (∏ q ∈ S, b q) =
      (a p - b p) * (∏ q ∈ S, a q) + b p * ((∏ q ∈ S, a q) - ∏ q ∈ S, b q) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hprod)
      ((mul_le_of_le_one_left (norm_nonneg _) (hb p (Finset.mem_insert_self _ _))).trans hab)

private theorem mem_primesThrough (p : Nat.Primes) (M : ℕ) :
    p ∈ primesThrough M ↔ p.val ≤ M := by
  change (show {n : ℕ // n.Prime} from p) ∈ (Finset.range (M + 1)).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

private theorem mean_valuation_indicator (M : Positive) (p : Nat.Primes) (v : ℕ)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ m ∈ Finset.range M.val, if v ≤ (m + 1).factorization p.val then c else 0) /
      (M.val : ℝ) ≤ c / (p.val : ℝ)^v := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hd (m : ℕ) : v ≤ (m + 1).factorization p.val ↔ p.val ^ v ∣ m + 1 :=
    (p.property.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).symm
  simp_rw [hd, ← Finset.sum_filter, Finset.sum_const, Nat.card_multiples, nsmul_eq_mul]
  have hdiv : ((M.val / p.val ^ v : ℕ) : ℝ) ≤ (M.val : ℝ) / (p.val : ℝ) ^ v := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self M.val (p.val ^ v)
  calc
    _ ≤ ((M.val : ℝ) / (p.val : ℝ)^v * c) / (M.val : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hc) (by positivity)
    _ = _ := by field_simp

private theorem mean_valuation_le (M : Positive) (p : Nat.Primes) (g : ℕ → ℝ)
    (hg : ∀ v, 0 ≤ g v) (hs : Summable (fun v => g v / (p.val : ℝ)^v)) :
    (∑ m ∈ Finset.range M.val, g ((m + 1).factorization p.val)) / (M.val : ℝ) ≤
      ∑' v, g v / (p.val : ℝ)^v := by
  let f (m : ℕ) := (m + 1).factorization p.val
  let S := (Finset.range M.val).image f
  change (∑ m ∈ Finset.range M.val, g (f m)) / _ ≤ _
  calc
    _ = (∑ v ∈ S, ∑ m ∈ Finset.range M.val, if v = f m then g v else 0) / _ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_eq_single (f m)]
      · simp
      · intro v _ hv
        simp [hv]
      · exact fun h => False.elim (h (Finset.mem_image_of_mem f hm))
    _ ≤ ∑ v ∈ S, g v / (p.val : ℝ)^v := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro v _
      refine le_trans ?_ (mean_valuation_indicator M p v (g v) (hg v))
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro m _
      change (if v = f m then g v else 0) ≤ if v ≤ f m then g v else 0
      split_ifs with h₁ h₂ h₃
      · exact le_rfl
      · exact False.elim (h₂ h₁.le)
      · exact hg v
      · exact le_rfl
    _ ≤ _ := hs.sum_le_tsum S (fun v _ => div_nonneg (hg v) (by positivity))

private def lowCost (H h : Positive → ℂ) (p : Nat.Primes) : ℝ :=
  ∑' v : ℕ, ‖H (affinePrimePower p v) - h (affinePrimePower p v)‖ / (p.val : ℝ)^v

private theorem lowCost_bound (H h : Positive → ℂ)
    (hH : ∀ n, ‖H n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1) (p : Nat.Primes) (v : ℕ) :
    ‖H (affinePrimePower p v) - h (affinePrimePower p v)‖ / (p.val : ℝ)^v ≤
      2 * ((p.val : ℝ)⁻¹)^v := by
  rw [inv_pow, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans (by
    linarith only [hH (affinePrimePower p v), hh (affinePrimePower p v)])

private theorem geometric_bound_summable (p : Nat.Primes) :
    Summable (fun v : ℕ => 2 * ((p.val : ℝ)⁻¹)^v) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).mul_left 2

private theorem lowCost_summable (H h : Positive → ℂ)
    (hH : ∀ n, ‖H n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1) (p : Nat.Primes) :
    Summable (fun v : ℕ =>
      ‖H (affinePrimePower p v) - h (affinePrimePower p v)‖ / (p.val : ℝ)^v) :=
  (geometric_bound_summable p).of_nonneg_of_le (fun _ => by positivity) (lowCost_bound H h hH hh p)

private theorem lowCost_tendsto (H : ℕ → Positive → ℂ) (h : Positive → ℂ)
    (hH : ∀ i n, ‖H i n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1)
    (ht : ∀ n, Tendsto (fun i => H i n) atTop (𝓝 (h n))) (p : Nat.Primes) :
    Tendsto (fun i => lowCost (H i) h p) atTop (𝓝 0) := by
  unfold lowCost
  have aux (v : ℕ) : Tendsto (fun i =>
      ‖H i (affinePrimePower p v) - h (affinePrimePower p v)‖ / (p.val : ℝ)^v)
      atTop (𝓝 0) := by
    simpa using (((ht (affinePrimePower p v)).sub (tendsto_const_nhds (x := h (affinePrimePower p v)))).norm.div_const
      ((p.val : ℝ)^v))
  simpa using tendsto_tsum_of_dominated_convergence (geometric_bound_summable p)
    aux (Eventually.of_forall fun i v => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact lowCost_bound (H i) h (hH i) hh p v)


private def residualValue (P : ℕ) (H : Positive → ℂ) (w : Phase) (p : ℕ) : ℂ :=
  if hp : p.Prime then
    if p ≤ P then 1 else H (affinePrimePower ⟨p, hp⟩ 1) * star (w p : ℂ)
  else 1

private theorem residualValue_bound (P : ℕ) (H : Positive → ℂ) (w : Phase)
    (hH : ∀ n, ‖H n‖ ≤ 1) (p : ℕ) : ‖residualValue P H w p‖ ≤ 1 := by
  unfold residualValue
  split
  · split
    · simp
    · simpa [norm_mul] using hH _
  · simp

private theorem residualValue_of_prime (P : ℕ) (H : Positive → ℂ) (w : Phase) (p : Nat.Primes) :
    residualValue P H w p.val =
      if p.val ≤ P then 1 else H (affinePrimePower p 1) * star (w p.val : ℂ) := by
  rw [residualValue, dite_eq_left p.property]
  rfl

private theorem circle_mul_star_self (q : Circle) : (q : ℂ) * star (q : ℂ) = 1 := by
  change (q : ℂ) * (starRingEnd ℂ) (q : ℂ) = 1
  rw [Complex.mul_conj', Circle.norm_coe]
  norm_num

private theorem direction_cost (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1 - (unitDirection z : ℂ).re ≤ 2 * (1 - z.re) := by
  let q := unitDirection z
  have h := radial_direction z
  have hzq : z = (‖z‖ : ℂ) * (q : ℂ) := by
    change z * star (q : ℂ) = _ at h
    have he := congrArg (fun a : ℂ => a * (q : ℂ)) h
    change (z * star (q : ℂ)) * (q : ℂ) = _ at he
    rw [mul_assoc, mul_comm (star (q : ℂ)) (q : ℂ), circle_mul_star_self, mul_one] at he
    exact he
  have hre : z.re = ‖z‖ * (q : ℂ).re := by
    conv_lhs => rw [hzq]
    simp [Complex.mul_re]
  have hlo : -1 ≤ (q : ℂ).re := by
    have := Complex.abs_re_le_norm (q : ℂ)
    rw [Circle.norm_coe] at this
    exact (abs_le.mp this).1
  change 1 - (q : ℂ).re ≤ _
  rw [hre]
  by_cases hq : 0 ≤ (q : ℂ).re
  · have := mul_le_of_le_one_left hq hz
    have hq' : (q : ℂ).re ≤ 1 := by simpa using Complex.re_le_norm (q : ℂ)
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) (le_of_not_ge hq)
    linarith

private theorem complex_prime_cost (z : ℂ) (q : Circle) (hz : ‖z‖ ≤ 1) :
    1 - (z * star (q : ℂ)).re ≤ 2 * (1 - z.re) + 2 * (1 - (q : ℂ).re) := by
  have hz' : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hq' : (q : ℂ).re ^ 2 + (q : ℂ).im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  change 1 - (z * (starRingEnd ℂ) (q : ℂ)).re ≤ _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (z.re + (q : ℂ).re - 2), sq_nonneg (z.im + (q : ℂ).im)]

private theorem prime_distance_after_split (M : ℕ) (P : ℕ) (H h : Positive → ℂ) (w : Phase)
    (hH : ∀ n, ‖H n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1)
    (hw : ∀ p : Nat.Primes, w p.val = unitDirection (h (affinePrimePower p 1)))
    (hs : Summable (fun p : Nat.Primes => (1 - (h (affinePrimePower p 1)).re) / (p.val : ℝ))) :
    residualPrimeDistance M (primeProduct (residualValue P H w)) ≤
      2 * residualPrimeDistance M H +
        4 * ∑' p : Nat.Primes, (1 - (h (affinePrimePower p 1)).re) / (p.val : ℝ) := by
  let c (p : Nat.Primes) := (1 - (h (affinePrimePower p 1)).re) / (p.val : ℝ)
  have hcn (p : Nat.Primes) : 0 ≤ c p := by
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hh _))) (by positivity)
  calc
    _ ≤ ∑ p ∈ primesThrough M, (2 * ((1 - (H (affinePrimePower p 1)).re) /
        (p.val : ℝ)) + 4 * c p) := by
      apply Finset.sum_le_sum
      intro p _
      rw [primeProduct_pow, pow_one, residualValue_of_prime]
      split_ifs with hp
      · simp only [Complex.one_re, sub_self, zero_div]
        have hh' : 0 ≤ 1 - (H (affinePrimePower p 1)).re :=
          sub_nonneg.mpr ((Complex.re_le_norm _).trans (hH _))
        exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg hh' (by positivity)))
          (mul_nonneg (by norm_num) (hcn p))
      · have hb := complex_prime_cost (H (affinePrimePower p 1)) (w p.val) (hH _)
        have hq := direction_cost (h (affinePrimePower p 1)) (hh _)
        rw [hw p] at hb
        calc
          _ ≤ (2 * (1 - (H (affinePrimePower p 1)).re) +
                4 * (1 - (h (affinePrimePower p 1)).re)) / (p.val : ℝ) :=
            div_le_div_of_nonneg_right (by rw [hw p]; linarith) (by positivity)
          _ = _ := by dsimp [c]; ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum (primesThrough M) (fun p _ => hcn p)) (show (0 : ℝ) ≤ 4 by norm_num))

private theorem prime_distance_dilate (M D : Positive) (r : Positive → ℂ)
    (hr : ∀ n, ‖r n‖ ≤ 1) :
    residualPrimeDistance (D * M).val r ≤ residualPrimeDistance M.val r + 2 * (D.val + 1 : ℝ) := by
  let S := primesThrough (D * M).val
  let T := primesThrough M.val
  let c (p : Nat.Primes) := (1 - (r (affinePrimePower p 1)).re) / (p.val : ℝ)
  have hsub : T ⊆ S := by
    intro p hp
    exact (mem_primesThrough _ _).2 (((mem_primesThrough _ _).1 hp).trans
      (Nat.le_mul_of_pos_left _ D.pos))
  change ∑ p ∈ S, c p ≤ (∑ p ∈ T, c p) + _
  rw [← Finset.sum_sdiff hsub]
  have hcard : (S \ T).card ≤ D.val * M.val + 1 := by
    apply (Finset.card_le_card Finset.sdiff_subset).trans
    change ((Finset.range ((D * M).val + 1)).subtype Nat.Prime).card ≤ _
    rw [Finset.card_subtype]
    simpa using Finset.card_filter_le (Finset.range ((D * M).val + 1)) Nat.Prime
  have hsum : ∑ p ∈ S \ T, c p ≤ 2 * (D.val + 1 : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ S \ T, (2 / (M.val : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hm : M.val ≤ p.val :=
          (lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hp).2 ((mem_primesThrough _ _).2 h))).le
        have hr' := Complex.abs_re_le_norm (r (affinePrimePower p 1))
        have hlo := (abs_le.mp (hr'.trans (hr _))).1
        exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hm))
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hc : ((S \ T).card : ℝ) ≤ (D.val : ℝ) * M.val + 1 := by exact_mod_cast hcard
        have hm : (1 : ℝ) ≤ M.val := by exact_mod_cast M.pos
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
  linarith


private theorem split_local_error (P Y : ℕ) (H h u : Positive → ℂ) (w : Phase)
    (hH : ∀ n, ‖H n‖ ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hH₁ : H 1 = 1) (hu₁ : u 1 = 1)
    (hu_eq : ∀ n, u n = h n * star (w n.val : ℂ))
    (hPY : Y ≤ P) (p : Nat.Primes) (v : ℕ) :
    ‖(if Y < p.val then H (affinePrimePower p v) else 1) -
      (if Y < p.val then (w (affinePrimePower p v).val : ℂ) * u (affinePrimePower p v) else 1) *
        residualValue P H w p.val ^ v‖ ≤
        if p.val ≤ P then ‖H (affinePrimePower p v) - h (affinePrimePower p v)‖
        else ‖u (affinePrimePower p v) - 1‖ + (if 2 ≤ v then 2 else 0) := by
  rw [residualValue_of_prime]
  by_cases hp : p.val ≤ P
  · have he : (w (affinePrimePower p v).val : ℂ) * u (affinePrimePower p v) =
        h (affinePrimePower p v) := by
      rw [hu_eq]
      calc
        _ = h (affinePrimePower p v) *
              ((w (affinePrimePower p v).val : ℂ) * star (w (affinePrimePower p v).val : ℂ)) := by ring
        _ = _ := by rw [circle_mul_star_self, mul_one]
    simp only [hp, ite_true, one_pow, mul_one, he]
    split_ifs
    · exact le_rfl
    · simp
  · have hy : Y < p.val := lt_of_le_of_lt hPY (lt_of_not_ge hp)
    simp only [hp, hy, ite_false, ite_true]
    rcases v with _ | v
    · have he : affinePrimePower p 0 = 1 := Subtype.ext (pow_zero _)
      rw [he, hH₁, hu₁]
      simp
    rcases v with _ | v
    · let n := affinePrimePower p 1
      change ‖H n - (w n.val : ℂ) * u n * (H n * star (w p.val : ℂ)) ^ 1‖ ≤
        ‖u n - 1‖ + (if 2 ≤ (1 : ℕ) then 2 else 0)
      have hn : n.val = p.val := by simp [n, AffineFactorsSpec.affinePrimePower]
      rw [pow_one, hn]
      have he : (w p.val : ℂ) * u n * (H n * star (w p.val : ℂ)) = H n * u n := by
        calc
          _ = (H n * u n) * ((w p.val : ℂ) * star (w p.val : ℂ)) := by ring
          _ = _ := by rw [circle_mul_star_self, mul_one]
      rw [he]
      have he' : H n - H n * u n = H n * (1 - u n) := by ring
      rw [he', norm_mul, norm_sub_rev (1 : ℂ)]
      simpa using mul_le_of_le_one_left (norm_nonneg (u n - 1)) (hH n)
    · rw [ite_eq_left (show 2 ≤ v + 1 + 1 by omega)]
      have hr := residualValue_bound P H w hH p.val
      rw [residualValue_of_prime, ite_eq_right hp] at hr
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Circle.norm_coe, one_mul]
      have hpow := pow_le_one₀ (n := v + 1 + 1) (norm_nonneg _) hr
      have hh := hH (affinePrimePower p (v + 1 + 1))
      have hu' := hu (affinePrimePower p (v + 1 + 1))
      have hh' := mul_le_of_le_one_right (norm_nonneg (u (affinePrimePower p (v + 1 + 1)))) hpow
      simp only [norm_mul] at hh'
      linarith only [hh, hu', hh', norm_nonneg (u (affinePrimePower p (v + 1 + 1)) - 1)]

private def localSplitCost (P : ℕ) (H h u : Positive → ℂ) (p : Nat.Primes) (v : ℕ) : ℝ :=
  if p.val ≤ P then ‖H (affinePrimePower p v) - h (affinePrimePower p v)‖
  else ‖u (affinePrimePower p v) - 1‖ + (if 2 ≤ v then 2 else 0)

private theorem localSplitCost_nonneg (P : ℕ) (H h u : Positive → ℂ) (p : Nat.Primes) (v : ℕ) :
    0 ≤ localSplitCost P H h u p v := by
  unfold localSplitCost
  split_ifs <;> positivity

private theorem split_error_le (M n : Positive) (hn : n.val ≤ M.val)
    (P Y : ℕ) (H h u : Positive → ℂ) (w : Phase)
    (hH : ∀ n, ‖H n‖ ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hH₁ : H 1 = 1) (hu₁ : u 1 = 1)
    (hu_eq : ∀ n, u n = h n * star (w n.val : ℂ)) (hPY : Y ≤ P) :
    splitError Y H w u (primeProduct (residualValue P H w)) n ≤
      ∑ p ∈ primesThrough M.val, localSplitCost P H h u p (n.val.factorization p.val) := by
  let S := n.val.primeFactors
  let e (p : {p // p ∈ S}) : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
  let v (p : ℕ) := n.val.factorization p
  let a (p : {p // p ∈ S}) := if Y < p.val then H (affinePrimePower (e p) (v p.val)) else 1
  let b (p : {p // p ∈ S}) := (if Y < p.val then
    (w (affinePrimePower (e p) (v p.val)).val : ℂ) * u (affinePrimePower (e p) (v p.val))
    else 1) * residualValue P H w p.val ^ v p.val
  have he : splitError Y H w u (primeProduct (residualValue P H w)) n =
      ‖(∏ p ∈ S.attach, a p) - ∏ p ∈ S.attach, b p‖ := by
    unfold splitError primeProduct AffineFactorsSpec.restrictAffinePrimes
    rw [Nat.prod_factorization_eq_prod_primeFactors, ← Finset.prod_attach S
      (fun p => residualValue P H w p ^ n.val.factorization p), ← Finset.prod_mul_distrib]
  rw [he]
  have ha (p : {p // p ∈ S}) : ‖a p‖ ≤ 1 := by dsimp [a]; split_ifs; exact hH _; simp
  have hb (p : {p // p ∈ S}) : ‖b p‖ ≤ 1 := by
    have hv := pow_le_one₀ (n := v p.val) (norm_nonneg _) (residualValue_bound P H w hH p.val)
    dsimp [b]
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (norm_nonneg _) hv).trans ?_
    split_ifs
    · simpa [norm_mul] using hu (affinePrimePower (e p) (v p.val))
    · simp
  refine (norm_prod_difference _ a b (fun p _ => ha p) (fun p _ => hb p)).trans ?_
  refine Finset.sum_le_sum_of_injOn e (fun p _ q _ heq => Subtype.ext (congrArg (fun q : Nat.Primes => q.val) heq))
    ?_ (fun p _ => split_local_error P Y H h u w hH hu hH₁ hu₁ hu_eq hPY (e p) (v p.val))
    (fun p _ _ => localSplitCost_nonneg _ _ _ _ _ _)
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact (mem_primesThrough _ _).2 ((Nat.le_of_dvd n.pos (Nat.dvd_of_mem_primeFactors q.property)).trans hn)


private def highCost (u : Positive → ℂ) (p : Nat.Primes) : ℝ :=
  affineRadialCost u p + 2 / (p.val : ℝ)^2

private theorem highCost_nonneg (u : Positive → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (p : Nat.Primes) :
    0 ≤ highCost u p := by
  have h : 0 ≤ 1 - (u (affinePrimePower p 1)).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hu _))
  unfold highCost affineRadialCost
  positivity

private theorem highCost_summable (u : Positive → ℂ) (hu₁ : u 1 = 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hur : ∀ p : Nat.Primes, u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ))
    (hs : Summable (fun p : Nat.Primes => (1 - (u (affinePrimePower p 1)).re) / (p.val : ℝ))) :
    Summable (highCost u) := by
  apply (affineRadialTail u hu₁ hu hur hs).1.add
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 2
  change Summable (fun p : {n : ℕ // n.Prime} => 2 / (p.val : ℝ)^2)
  simpa [div_eq_mul_inv, Function.comp_def] using h.subtype (fun n : ℕ => n.Prime)

private def highTail (u : Positive → ℂ) (P : ℕ) : ℝ :=
  ∑' p : Nat.Primes, if p.val ≤ P then 0 else highCost u p

private theorem highTail_tendsto (u : Positive → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hs : Summable (highCost u)) :
    Tendsto (highTail u) atTop (𝓝 0) := by
  have ht (p : Nat.Primes) : Tendsto (fun P : ℕ => if p.val ≤ P then 0 else highCost u p)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop p.val] with P hP
    simp [hP]
  unfold highTail
  simpa using tendsto_tsum_of_dominated_convergence hs ht
    (Eventually.of_forall fun P p => by split_ifs <;> simp [abs_of_nonneg (highCost_nonneg u hu p), highCost_nonneg u hu p])

private theorem prefix_error_bound (M : Positive) (P Y : ℕ) (H h u : Positive → ℂ) (w : Phase)
    (hH : ∀ n, ‖H n‖ ≤ 1) (hh : ∀ n, ‖h n‖ ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hH₁ : H 1 = 1) (hu₁ : u 1 = 1)
    (hu_eq : ∀ n, u n = h n * star (w n.val : ℂ))
    (hur : ∀ p : Nat.Primes, u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ))
    (hs : Summable (highCost u)) (hPY : Y ≤ P) :
    (∑ m ∈ Finset.range M.val,
      splitError Y H w u (primeProduct (residualValue P H w)) ⟨m+1, Nat.succ_pos _⟩) /
      (M.val : ℝ) ≤ (∑ p ∈ primesThrough P, lowCost H h p) + highTail u P := by
  let S := primesThrough M.val
  let v (m : ℕ) (p : Nat.Primes) := (m + 1).factorization p.val
  let c (p : Nat.Primes) := if p.val ≤ P then lowCost H h p else highCost u p
  have hc_nonneg (p : Nat.Primes) : 0 ≤ lowCost H h p := by
    exact tsum_nonneg (fun _ => by positivity)
  calc
    _ ≤ (∑ m ∈ Finset.range M.val, ∑ p ∈ S, localSplitCost P H h u p (v m p)) / _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro m hm
      exact split_error_le M ⟨m + 1, Nat.succ_pos _⟩ (Finset.mem_range.mp hm)
        P Y H h u w hH hu hH₁ hu₁ hu_eq hPY
    _ ≤ ∑ p ∈ S, c p := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_le_sum
      intro p _
      simp only [localSplitCost, c]
      by_cases hp : p.val ≤ P
      · simp only [hp, ite_true]
        exact mean_valuation_le M p _ (fun _ => norm_nonneg _) (lowCost_summable H h hH hh p)
      · simp only [hp, ite_false, v, Finset.sum_add_distrib, add_div, highCost]
        exact add_le_add (radial_integer_bound u hu₁ hu p (hur p) M)
          (mean_valuation_indicator M p 2 2 zero_le_two)
    _ = (∑ p ∈ S.filter (fun p => p.val ≤ P), lowCost H h p) +
        (∑ p ∈ S, if p.val ≤ P then 0 else highCost u p) := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      dsimp [c]
      split_ifs <;> simp
    _ ≤ _ := by
      apply add_le_add
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => (mem_primesThrough p P).2 (Finset.mem_filter.mp hp).2)
          (fun p _ _ => hc_nonneg p)
      · apply Summable.sum_le_tsum
        · intro p _
          split_ifs
          · exact le_rfl
          · exact highCost_nonneg u hu p
        · exact hs.of_nonneg_of_le (fun p => by split_ifs; exact le_rfl; exact highCost_nonneg u hu p)
            (fun p => by split_ifs; exact highCost_nonneg u hu p; exact le_rfl)

private theorem choose_prime_cutoff {k : ℕ} (H : ℕ → Fin k → Positive → ℂ) (h : Fin k → Positive → ℂ)
    (hH : ∀ i j n, ‖H i j n‖ ≤ 1) (hh : ∀ j n, ‖h j n‖ ≤ 1)
    (ht : ∀ j n, Tendsto (fun i => H i j n) atTop (𝓝 (h j n))) :
    ∃ P : ℕ → ℕ, Tendsto P atTop atTop ∧ ∀ i j,
      (∑ p ∈ primesThrough (P i), lowCost (H i j) (h j) p) ≤ 1 / ((P i : ℝ) + 1) := by
  let cost (i L : ℕ) := ∑ j : Fin k, ∑ p ∈ primesThrough L, lowCost (H i j) (h j) p
  have ht' (L : ℕ) : Tendsto (fun i => cost i L) atTop (𝓝 0) := by
    simpa [cost] using tendsto_finsetSum (s := Finset.univ) fun j _ =>
      (by simpa using tendsto_finsetSum (s := primesThrough L) fun p _ =>
        lowCost_tendsto (fun i => H i j) (h j) (fun i => hH i j) (hh j) (ht j) p :
          Tendsto (fun i => ∑ p ∈ primesThrough L, lowCost (H i j) (h j) p) atTop (𝓝 0))
  let S (i : ℕ) := (Finset.range (i + 1)).filter (fun L => cost i L ≤ 1 / ((L : ℝ) + 1))
  have hS (i : ℕ) : (S i).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    have he : primesThrough 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact p.property.pos.not_ge ((mem_primesThrough p 0).1 hp)
    simp [cost, he]
  let P (i : ℕ) := (S i).max' (hS i)
  refine ⟨P, tendsto_atTop.2 ?_, ?_⟩
  · intro L
    filter_upwards [eventually_ge_atTop L, (ht' L).eventually (gt_mem_nhds (show
      (0 : ℝ) < 1 / ((L : ℝ) + 1) by positivity))] with i hi hgood
    refine Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩)
    exact hgood.le
  · intro i j
    refine le_trans ?_ ((Finset.mem_filter.mp (Finset.max'_mem (S i) (hS i))).2)
    change (∑ p ∈ primesThrough (P i), lowCost (H i j) (h j) p) ≤
      ∑ l : Fin k, ∑ p ∈ primesThrough (P i), lowCost (H i l) (h l) p
    exact Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun p _ =>
      show 0 ≤ lowCost (H i l) (h l) p from tsum_nonneg (fun _ => by positivity)))
      (Finset.mem_univ j)


private theorem affine_prefix_bound {k : ℕ} (forms : AffineForms k) (j : Fin k) :
    ∃ D : Positive, ∀ (N : Positive) (g : Positive → ℝ), (∀ x, 0 ≤ g x) →
      (∑ n ∈ Finset.range N.val,
        if hp : 0 < affineArgument forms j ((n + 1 : ℕ) : ℤ) then
          g ⟨(affineArgument forms j ((n + 1 : ℕ) : ℤ)).toNat, Int.pos_iff_toNat_pos.mp hp⟩
        else 0) / (N.val : ℝ) ≤
      (D.val : ℝ) * ((∑ m ∈ Finset.range (D * N).val,
        g ⟨m + 1, Nat.succ_pos _⟩) / ((D * N).val : ℝ)) := by
  let a := (forms.slope j).val
  let b := forms.intercept j
  let D : Positive := ⟨a + b.natAbs, by have := (forms.slope j).pos; dsimp [a]; omega⟩
  refine ⟨D, ?_⟩
  intro N g hg
  let L (n : ℕ) := affineArgument forms j ((n + 1 : ℕ) : ℤ)
  let S := (Finset.range N.val).filter (fun n => 0 < L n)
  let e (n : ℕ) := (L n).toNat - 1
  have hidx (n : ℕ) (hn : n ∈ S) : e n + 1 = (L n).toNat := by
    have hp := Int.pos_iff_toNat_pos.mp (Finset.mem_filter.mp hn).2
    dsimp [e]
    omega
  have he_inj : Set.InjOn e (↑S : Set ℕ) := by
    intro n hn m hm he
    have he' : (L n).toNat = (L m).toNat := by rw [← hidx n hn, ← hidx m hm, he]
    have hL : L n = L m := by
      have hn' := (Finset.mem_filter.mp hn).2
      have hm' := (Finset.mem_filter.mp hm).2
      omega
    have hL' : (a : ℤ) * (n + 1 : ℕ) = (a : ℤ) * (m + 1 : ℕ) := by
      change (a : ℤ) * (n + 1 : ℕ) + b = (a : ℤ) * (m + 1 : ℕ) + b at hL
      exact add_right_cancel hL
    have ha : (a : ℤ) ≠ 0 := by exact_mod_cast (forms.slope j).ne_zero
    have heq := mul_left_cancel₀ ha hL'
    omega
  have he_mem : S.image e ⊆ Finset.range (D * N).val := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hnN : n + 1 ≤ N.val := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hL : L n ≤ ((D * N).val : ℤ) := by
      change (a : ℤ) * ((n + 1 : ℕ) : ℤ) + b ≤ (((a + b.natAbs) * N.val : ℕ) : ℤ)
      push_cast
      have ha : (0 : ℤ) ≤ a := by positivity
      have hn' : ((n : ℕ) : ℤ) + 1 ≤ N.val := by exact_mod_cast hnN
      have hb : b ≤ (b.natAbs : ℤ) := by omega
      have hN : (1 : ℤ) ≤ N.val := by exact_mod_cast N.pos
      have hbb : b ≤ |b| := le_abs_self b
      have hprod := mul_le_mul_of_nonneg_left hN (abs_nonneg b)
      calc
        _ ≤ (a : ℤ) * N.val + |b| := add_le_add (mul_le_mul_of_nonneg_left hn' ha) hbb
        _ ≤ _ := by nlinarith only [hprod]
    have hp := (Finset.mem_filter.mp hn).2
    have hidx' := hidx n hn
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ n ∈ Finset.range N.val, if hp : 0 < L n then
      g ⟨(L n).toNat, Int.pos_iff_toNat_pos.mp hp⟩ else 0) ≤
      ∑ m ∈ Finset.range (D * N).val, g ⟨m+1, Nat.succ_pos _⟩ := by
    let g' (n : ℕ) := g ⟨e n + 1, Nat.succ_pos _⟩
    have hrewrite : (∑ n ∈ Finset.range N.val, if hp : 0 < L n then
      g ⟨(L n).toNat, Int.pos_iff_toNat_pos.mp hp⟩ else 0) = ∑ n ∈ S, g' n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs with hp
      · exact congrArg g (Subtype.ext (hidx n (Finset.mem_filter.mpr ⟨hn, hp⟩)).symm)
      · rfl
    rw [hrewrite]
    exact Finset.sum_le_sum_of_injOn e he_inj he_mem (fun _ _ => le_rfl) (fun _ _ _ => hg _)
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  have hn : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  have hd : (0 : ℝ) < D.val := by exact_mod_cast D.pos
  change (∑ m ∈ Finset.range (D * N).val, g ⟨m+1, Nat.succ_pos _⟩) / (N.val : ℝ) =
    (D.val : ℝ) * ((∑ m ∈ Finset.range (D * N).val, g ⟨m+1, Nat.succ_pos _⟩) /
      ((D.val * N.val : ℕ) : ℝ))
  rw [Nat.cast_mul]
  field_simp

theorem affineSplit : affineSplitStatement := by
  intro k N H h u w C _ _ hH₁ hH hd ht hw _ hu₁ hu hu_eq hur hs₁ hs₂
  have hh (j : Fin k) (n : Positive) : ‖h j n‖ ≤ 1 :=
    le_of_tendsto (ht j n).norm (Eventually.of_forall (fun i => hH i j n))
  have hur' (j : Fin k) (p : Nat.Primes) :
      u j (affinePrimePower p 1) = (‖u j (affinePrimePower p 1)‖ : ℂ) := by
    conv_lhs => rw [hur j p]
    conv_rhs => rw [hur j p, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  obtain ⟨P, hP, hlow⟩ := choose_prime_cutoff H h hH hh ht
  let r (i : ℕ) (j : Fin k) := primeProduct (residualValue (P i) (H i j) (w j))
  have hr (i : ℕ) (j : Fin k) (n : Positive) : ‖r i j n‖ ≤ 1 :=
    primeProduct_bound _ (residualValue_bound _ _ _ (hH i j)) n
  have hpref (M : ℕ → Positive) (Y : ℕ) (j : Fin k) :
      Tendsto (fun i => (∑ m ∈ Finset.range (M i).val,
        splitError Y (H i j) (w j) (u j) (r i j) ⟨m + 1, Nat.succ_pos _⟩) /
          ((M i).val : ℝ)) atTop (𝓝 0) := by
    have hs := highCost_summable (u j) (hu₁ j) (hu j) (hur' j) (hs₂ j)
    have hh' := (highTail_tendsto (u j) (hu j) hs).comp hP
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).comp hP).add hh'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_add] using hlim)
    · exact Eventually.of_forall (fun i => by unfold splitError; positivity)
    · filter_upwards [hP.eventually_ge_atTop Y] with i hi
      exact (prefix_error_bound (M i) (P i) Y (H i j) (h j) (u j) (w j)
        (hH i j) (hh j) (hu j) (hH₁ i j) (hu₁ j) (hu_eq j) (hur' j) hs hi).trans
          (add_le_add (hlow i j) le_rfl)
  refine ⟨P, r, hP, fun i j => primeProduct_mul _, fun i j => by simp [r, primeProduct],
    hr, ?_, ?_, ?_, fun D Y j => hpref (fun i => D * N i) Y j, ?_⟩
  · intro i j p
    simpa only [r, primeProduct_pow, pow_one] using residualValue_of_prime (P i) (H i j) (w j) p
  · intro j n
    filter_upwards [hP.eventually_ge_atTop n.val] with i hi
    unfold r primeProduct
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    apply Finset.prod_eq_one
    intro p hp
    rw [residualValue_of_prime (P i) (H i j) (w j) ⟨p, Nat.prime_of_mem_primeFactors hp⟩,
      ite_eq_left ((Nat.le_of_dvd n.pos (Nat.dvd_of_mem_primeFactors hp)).trans hi), one_pow]
  · intro D
    let c (j : Fin k) := ∑' p : Nat.Primes, (1 - (h j (affinePrimePower p 1)).re) / (p.val : ℝ)
    refine ⟨2 * C + 4 * (∑ j, c j) + 2 * (D.val + 1 : ℝ), ?_⟩
    intro i j
    have hc (l : Fin k) : 0 ≤ c l := tsum_nonneg (fun p =>
      div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hh _ _))) (by positivity))
    have hc' : c j ≤ ∑ l, c l := Finset.single_le_sum (fun l _ => hc l) (Finset.mem_univ j)
    have hsmall := prime_distance_after_split (N i).val (P i) (H i j) (h j) (w j)
      (hH i j) (hh j) (hw j) (hs₁ j)
    change residualPrimeDistance (N i).val (r i j) ≤
      2 * residualPrimeDistance (N i).val (H i j) + 4 * c j at hsmall
    linarith only [prime_distance_dilate (N i) D (r i j) (hr i j), hsmall, hd i j, hc']
  · intro forms Y j
    obtain ⟨D, hD⟩ := affine_prefix_bound forms j
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (hpref (fun i => D * N i) Y j).const_mul (D.val : ℝ))
    · apply Eventually.of_forall
      intro i
      apply div_nonneg _ (by positivity)
      apply Finset.sum_nonneg
      intro n _
      split
      · exact norm_nonneg _
      · exact le_rfl
    · exact Eventually.of_forall (fun i => hD (N i)
        (splitError Y (H i j) (w j) (u j) (r i j)) (fun _ => norm_nonneg _))


theorem restrictAffinePrimes_zero (H : Positive → ℂ) (hm : IsMultiplicative H)
    (h₁ : H 1 = 1) (n : Positive) :
    AffineFactorsSpec.restrictAffinePrimes (fun p => 0 < p) H n = H n := by
  let F (m : ℕ) : ℂ := if hm : 0 < m then H ⟨m, hm⟩ else 0
  have hF (m : Positive) : F m.val = H m := by
    dsimp [F]
    rw [dite_eq_left m.pos]
    rfl
  have hmF (a b : ℕ) (hc : a.Coprime b) : F (a * b) = F a * F b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [F]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [F]
    exact (hF (⟨a, ha⟩ * ⟨b, hb⟩ : Positive)).trans
      ((hm ⟨a, ha⟩ ⟨b, hb⟩ hc).trans (congrArg₂ (· * ·)
        (hF ⟨a, ha⟩).symm (hF ⟨b, hb⟩).symm))
  have hfac := Nat.multiplicative_factorization F hmF ((hF 1).trans h₁) n.ne_zero
  rw [hF, Nat.prod_factorization_eq_prod_primeFactors, ← Finset.prod_attach] at hfac
  rw [hfac]
  unfold AffineFactorsSpec.restrictAffinePrimes
  apply Finset.prod_congr rfl
  intro p _
  let q : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
  rw [ite_eq_left q.property.pos]
  exact (hF (affinePrimePower q (n.val.factorization p.val))).symm

theorem splitError_zero (H : Positive → ℂ) (w : Phase) (u r : Positive → ℂ)
    (hH : IsMultiplicative H) (hH₁ : H 1 = 1)
    (hu : IsMultiplicative u) (hu₁ : u 1 = 1) (n : Positive) :
    splitError 0 H w u r n = ‖H n - (w n.val : ℂ) * u n * r n‖ := by
  have hm : IsMultiplicative (fun n : Positive => (w n.val : ℂ) * u n) := by
    intro a b hab
    change (w (a.val * b.val) : ℂ) * u (a * b) = _
    rw [w.map_mul a.pos b.pos, hu a b hab, Circle.coe_mul]
    ring
  unfold splitError
  rw [restrictAffinePrimes_zero H hH hH₁, restrictAffinePrimes_zero _ hm (by simp [hu₁])]

theorem residualPrimeDistance_untwisted {k : ℕ} {q : Positive} (row : AffineRow k q)
    (χ : Fin k → ModelCharacter) (t : Fin k → ℝ) (j : Fin k) (M : ℕ) :
    residualPrimeDistance M (affineUntwisted row χ t j) =
      affineDistance M (row.functions j) (χ j) (t j) := by
  let d (p : ℕ) := (1 - (row.functions j ⟨max p 1, by omega⟩ *
    star (characterStar (χ j) p : ℂ) * (twist (-t j) p : ℂ)).re) / (p : ℝ)
  have he (p : Nat.Primes) : (1 - (affineUntwisted row χ t j (affinePrimePower p 1)).re) /
      (p.val : ℝ) = d p.val := by
    have hp : (⟨max p.val 1, by omega⟩ : Positive) = affinePrimePower p 1 := by
      apply Subtype.ext
      simp [AffineFactorsSpec.affinePrimePower, max_eq_left p.property.one_lt.le]
    unfold d affineUntwisted AffineFactorsSpec.affineUntwisted
    rw [hp]
    simp [AffineFactorsSpec.affinePrimePower]
  unfold residualPrimeDistance
  rw [Finset.sum_congr rfl (fun p _ => he p)]
  change (∑ p ∈ (Finset.range (M + 1)).subtype Nat.Prime, d p.val) =
    ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, d p
  rw [Finset.sum_subtype_eq_sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
  exact ⟨fun ⟨h, hp⟩ => ⟨⟨hp.pos, h⟩, hp⟩, fun ⟨h, hp⟩ => ⟨h.2, hp⟩⟩

end
end ComplexShiftLimits
