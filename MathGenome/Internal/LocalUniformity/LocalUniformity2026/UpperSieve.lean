import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.UpperSieve
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SieveWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathGenome.Internal.ElementaryNumberTheory.P203.Ch03.MertensReciprocal

open scoped BigOperators
open Finset Filter

namespace LocalUniformity.UpperSieve

open SieveWeightSpec UpperSieveSpec

private theorem sifted_le_sieve {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (S q₀ R : ℕ) (hR : 0 < R) (ρ : ℕ → ℝ) (hρ : ρ 1 = 1) :
    siftedProportion A t S q₀ R ≤ boxAverage S d (sieveSquare A t q₀ R ρ) := by
  classical
  unfold siftedProportion boxAverage finiteAverage Finset.expect
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro z _
  let v : Fin d → ℤ := fun j => ((z j : ℕ) : ℤ)
  have he : (∀ q ∈ sievePrimes q₀ R, ∀ i, ¬ (q : ℤ) ∣ affineValue A t v i) ↔
      (∀ q ∈ sievePrimes q₀ R, ¬ (q : ℤ) ∣ affineProduct A t v) := by
    constructor
    · intro h p hp hd
      have hp' := Nat.prime_iff_prime_int.mp (mem_filter.mp hp).2
      obtain ⟨i, _, hi⟩ := (hp'.dvd_finsetProd_iff (affineValue A t v)).mp hd
      exact h p hp i hi
    · intro h p hp i hi
      exact h p hp (hi.trans (dvd_prod_of_mem _ (mem_univ i)))
  change (if ∀ q ∈ sievePrimes q₀ R, ∀ i, ¬ (q : ℤ) ∣ affineValue A t v i
    then (1 : ℝ) else 0) ≤ sieveSquare A t q₀ R ρ v
  rw [if_congr he rfl rfl]
  exact SieveWeights.sieveSquare_majorizes A t q₀ R hR ρ hρ v

private theorem sifted_le_one {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (S q₀ R : ℕ) (hS : 0 < S) : siftedProportion A t S q₀ R ≤ 1 := by
  classical
  let : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  rw [← Fintype.expect_const (ι := Fin d → Fin S) (1 : ℝ)]
  unfold siftedProportion boxAverage finiteAverage Finset.expect
  exact smul_le_smul_of_nonneg_left (sum_le_sum fun _ _ => by dsimp; split_ifs <;> norm_num)
    (by positivity)

private theorem powerset_weighted_sum (s : Finset ℕ) (a l : ℕ → ℝ)
    (ha : ∀ p ∈ s, a p ≠ 1) :
    (∑ u ∈ s.powerset, (∏ p ∈ u, a p / (1 - a p)) * (∑ p ∈ u, l p)) =
      (∏ p ∈ s, (1 + a p / (1 - a p))) * (∑ p ∈ s, a p * l p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have h1 : 1 - a p ≠ 0 := sub_ne_zero.mpr (Ne.symm (ha p (mem_insert_self _ _)))
      have hh : a p / (1 - a p) = (1 + a p / (1 - a p)) * a p := by
        field_simp
        ring
      rw [sum_powerset_insert hp, prod_insert hp, sum_insert hp]
      have heq :
          (∑ u ∈ s.powerset, (∏ q ∈ insert p u, a q / (1 - a q)) *
            (∑ q ∈ insert p u, l q)) =
          (a p / (1 - a p)) *
            ((∑ u ∈ s.powerset, ∏ q ∈ u, a q / (1 - a q)) * l p +
              ∑ u ∈ s.powerset, (∏ q ∈ u, a q / (1 - a q)) * (∑ q ∈ u, l q)) := by
        rw [mul_add, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro u hu
        have hpu : p ∉ u := fun h => hp (mem_powerset.mp hu h)
        rw [prod_insert hpu, sum_insert hpu]
        ring
      rw [heq, ← prod_one_add, ih (fun q hq => ha q (mem_insert_of_mem hq))]
      calc
        _ = (1 + a p / (1 - a p)) * (∏ q ∈ s, (1 + a q / (1 - a q))) *
              (∑ q ∈ s, a q * l q) +
            (a p / (1 - a p)) * ((∏ q ∈ s, (1 + a q / (1 - a q))) * l p) := by ring
        _ = _ := by nth_rw 2 [hh]; ring

private theorem mem_sievePrimes_iff {q₀ U p : ℕ} :
    p ∈ sievePrimes q₀ U ↔ q₀ < p ∧ p ≤ U ∧ p.Prime := by
  simp [sievePrimes, and_assoc]

private theorem prime_sum_bounds (m q₀ : ℕ) :
    ∃ K B X : ℝ, 0 ≤ B ∧ 2 ≤ X ∧
      ∀ x ≥ X, ∀ a : ℕ → ℝ,
        (∀ q ∈ sievePrimes q₀ ⌊x⌋₊,
          (m : ℝ) / q - (m.choose 2 : ℝ) / (q : ℝ)^2 ≤ a q ∧
          a q ≤ (m : ℝ) / q) →
        (m : ℝ) * Real.log (Real.log x) - K ≤ ∑ q ∈ sievePrimes q₀ ⌊x⌋₊, a q ∧
        (∑ q ∈ sievePrimes q₀ ⌊x⌋₊, a q * Real.log (q : ℝ)) ≤
          (m : ℝ) * (Real.log x + B) := by
  classical
  obtain ⟨D, E, hE, X, hX, hM⟩ := P203.MertensReciprocal.mertensReciprocal
  obtain ⟨B, hB, hW⟩ := P203.MertensWeighted.weightedPrimeSum_bound
  let F := ∑ q ∈ Nat.primesLE q₀, 1 / (q : ℝ)
  let T := ∑' q : ℕ, 1 / (q : ℝ)^2
  let X' := max X (Real.exp 1)
  refine ⟨(m : ℝ) * (E - D + F) + (m.choose 2 : ℝ) * T, B, X', hB,
    hX.trans (le_max_left ..), ?_⟩
  intro x hx a ha
  have hxX : X ≤ x := (le_max_left ..).trans hx
  have hx2 : 2 ≤ x := hX.trans hxX
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr
    ((le_max_right ..).trans hx)
  let s := sievePrimes q₀ ⌊x⌋₊
  let P := Nat.primesLE ⌊x⌋₊
  have hs : s ⊆ P := fun q hq =>
    Nat.mem_primesLE.mpr ⟨(mem_sievePrimes_iff.mp hq).2.1, (mem_sievePrimes_iff.mp hq).2.2⟩
  have hsmall : P \ s ⊆ Nat.primesLE q₀ := by
    intro q hq
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hq
    obtain ⟨hqu, hqp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun h => hn
      (mem_sievePrimes_iff.mpr ⟨h, hqu, hqp⟩), hqp⟩
  have hsmallSum : (∑ q ∈ P \ s, 1 / (q : ℝ)) ≤ F :=
    sum_le_sum_of_subset_of_nonneg hsmall (fun _ _ _ => by positivity)
  have hrecip : Real.log (Real.log x) + D - E - F ≤ ∑ q ∈ s, 1 / (q : ℝ) := by
    have hh := (abs_le.mp (hM x hxX)).1
    have hdiv := div_le_self hE hlog
    change -(E / Real.log x) ≤ (∑ q ∈ P, 1 / (q : ℝ)) - Real.log (Real.log x) - D at hh
    have hh' := sum_sdiff (f := fun q : ℕ => 1 / (q : ℝ)) hs
    linarith
  have hsquare : (∑ q ∈ s, 1 / (q : ℝ)^2) ≤ T :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum _
      (fun _ _ => by positivity)
  constructor
  · calc
      _ = (m : ℝ) * (Real.log (Real.log x) + D - E - F) - (m.choose 2 : ℝ) * T := by ring
      _ ≤ (m : ℝ) * (∑ q ∈ s, 1 / (q : ℝ)) -
          (m.choose 2 : ℝ) * (∑ q ∈ s, 1 / (q : ℝ)^2) :=
        sub_le_sub (mul_le_mul_of_nonneg_left hrecip (by positivity))
          (mul_le_mul_of_nonneg_left hsquare (by positivity))
      _ = ∑ q ∈ s, ((m : ℝ) / q - (m.choose 2 : ℝ) / (q : ℝ)^2) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun q hq => (ha q hq).1
  · calc
      _ ≤ ∑ q ∈ s, (m : ℝ) / q * Real.log (q : ℝ) := by
        apply sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_right (ha q hq).2
          (Real.log_nonneg (by exact_mod_cast (mem_sievePrimes_iff.mp hq).2.2.one_le))
      _ ≤ ∑ q ∈ P, (m : ℝ) / q * Real.log (q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hs fun q hq _ =>
          mul_nonneg (by positivity)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le))
      _ = (m : ℝ) * P203Specs.MertensWeighted.M x := by
        unfold P203Specs.MertensWeighted.M P203Specs.PrimeProduct.primes
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hW x hx2)).2])
        (by positivity)

/-- The terms indexed by subsets with product at most R retain most of the Euler product. -/
private theorem truncated_euler_product {m d q₀ U R : ℕ} (A : Rows m d)
    (t : Fin m → ℤ) (hUR : U ≤ R) (hR : 1 < R)
    (ha : ∀ q ∈ sievePrimes q₀ U, 0 ≤ residueDensity A t q ∧ residueDensity A t q < 1)
    (hg : ∀ q ∈ sievePrimes q₀ R, 0 ≤ residueDensity A t q ∧ residueDensity A t q < 1)
    (hmean : (∑ q ∈ sievePrimes q₀ U, residueDensity A t q * Real.log (q : ℝ)) ≤
      Real.log (R : ℝ) / 4) :
    (3 / 4 : ℝ) * Real.exp (∑ q ∈ sievePrimes q₀ U, residueDensity A t q) ≤
      G A t q₀ R := by
  classical
  let s := sievePrimes q₀ U
  let a := residueDensity A t
  let w (q : ℕ) := a q / (1 - a q)
  let N (u : Finset ℕ) := ∏ q ∈ u, q
  let W (u : Finset ℕ) := ∏ q ∈ u, w q
  let V := ∏ q ∈ s, (1 + w q)
  have hp {u : Finset ℕ} (hu : u ∈ s.powerset) (q : ℕ) (hq : q ∈ u) : q.Prime :=
    (mem_sievePrimes_iff.mp (mem_powerset.mp hu hq)).2.2
  have hN {u : Finset ℕ} (hu : u ∈ s.powerset) : 0 < N u :=
    prod_pos fun q hq => (hp hu q hq).pos
  have hpf {u : Finset ℕ} (hu : u ∈ s.powerset) : (N u).primeFactors = u :=
    Nat.primeFactors_prod (hp hu)
  have hW {u : Finset ℕ} (hu : u ∈ s.powerset) : 0 ≤ W u :=
    prod_nonneg fun q hq => div_nonneg (ha q (mem_powerset.mp hu hq)).1
      (sub_nonneg.mpr (ha q (mem_powerset.mp hu hq)).2.le)
  have hlog {u : Finset ℕ} (hu : u ∈ s.powerset) :
      Real.log (N u : ℝ) = ∑ q ∈ u, Real.log (q : ℝ) := by
    unfold N
    rw [Nat.cast_prod, Real.log_prod]
    exact fun q hq => Nat.cast_ne_zero.mpr (hp hu q hq).ne_zero
  have hV : 0 < V := prod_pos fun q hq => by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (ha q hq).1 (sub_nonneg.mpr (ha q hq).2.le))
  have htotal : (∑ u ∈ s.powerset, W u) = V := (prod_one_add s).symm
  have hmoment : (∑ u ∈ s.powerset, W u * Real.log (N u : ℝ)) =
      V * (∑ q ∈ s, a q * Real.log (q : ℝ)) := by
    rw [← powerset_weighted_sum s a (fun q => Real.log (q : ℝ))
      (fun q hq => (ha q hq).2.ne)]
    exact sum_congr rfl fun u hu => by rw [hlog hu]
  let good := s.powerset.filter fun u => N u ≤ R
  let bad := s.powerset.filter fun u => ¬ N u ≤ R
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hbad : (∑ u ∈ bad, W u) ≤ V / 4 := by
    have hbsub : bad ⊆ s.powerset := filter_subset _ _
    have hmom : (∑ u ∈ bad, W u) * Real.log (R : ℝ) ≤
        V * (Real.log (R : ℝ) / 4) := by
      rw [sum_mul]
      calc
        _ ≤ ∑ u ∈ bad, W u * Real.log (N u : ℝ) := by
          apply sum_le_sum
          intro u hu
          have huR : R ≤ N u := le_of_lt (lt_of_not_ge (mem_filter.mp hu).2)
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (by exact_mod_cast huR)) (hW (hbsub hu))
        _ ≤ ∑ u ∈ s.powerset, W u * Real.log (N u : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hbsub fun u hu _ =>
            mul_nonneg (hW hu) (Real.log_nonneg (by exact_mod_cast (hN hu)))
        _ ≤ _ := by rw [hmoment]; exact mul_le_mul_of_nonneg_left hmean hV.le
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply le_of_mul_le_mul_right _ hlogR
    nlinarith only [hmom]
  have hgood : (3 / 4 : ℝ) * V ≤ ∑ u ∈ good, W u := by
    have hh := sum_filter_add_sum_filter_not s.powerset (fun u => N u ≤ R) W
    change (∑ u ∈ good, W u) + (∑ u ∈ bad, W u) = _ at hh
    rw [htotal] at hh
    linarith
  have hG : (∑ u ∈ good, W u) ≤ G A t q₀ R := by
    have hsub : good.image N ⊆ sieveDivisors q₀ R := by
      intro n hn
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
      obtain ⟨hus, huR⟩ := mem_filter.mp hu
      apply SieveWeights.mem_sieveDivisors.mpr
      exact ⟨prod_dvd_prod_of_subset _ _ _ (fun q hq =>
        let ⟨hl, hr, hq'⟩ := mem_sievePrimes_iff.mp (mem_powerset.mp hus hq)
        mem_sievePrimes_iff.mpr ⟨hl, hr.trans hUR, hq'⟩), huR⟩
    calc
      _ = ∑ n ∈ good.image N, g A t n := by
        rw [sum_image (fun u hu v hv huv => by
          rw [← hpf (mem_filter.mp hu).1, ← hpf (mem_filter.mp hv).1, huv])]
        apply sum_congr rfl
        intro u hu
        have hus := (mem_filter.mp hu).1
        rw [g, ArithmeticFunction.prodPrimeFactors_apply (hN hus).ne', hpf hus]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro n hn _
        have hn0 := Nat.pos_of_mem_divisors (mem_filter.mp hn).1
        rw [g, ArithmeticFunction.prodPrimeFactors_apply hn0.ne']
        apply prod_nonneg
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        obtain ⟨_, hnR, hcut⟩ := SieveWeights.mem_sieveDivisors_iff.mp hn
        have hh := hg q (mem_sievePrimes_iff.mpr
          ⟨hcut q hq, (Nat.le_of_dvd hn0 hq'.2.1).trans hnR, hq'.1⟩)
        exact div_nonneg hh.1 (sub_nonneg.mpr hh.2.le)
  have hexp : Real.exp (∑ q ∈ s, a q) ≤ V := by
    apply (Real.le_log_iff_exp_le hV).mp
    unfold V
    rw [Real.log_prod]
    · apply sum_le_sum
      intro q hq
      have hh := ha q hq
      have hden : 0 < 1 - a q := sub_pos.mpr hh.2
      have he : 1 + w q = (1 - a q)⁻¹ := by
        dsimp [w]
        field_simp
        ring
      rw [he, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos hden]
    · intro q hq
      exact (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (ha q hq).1 (sub_nonneg.mpr (ha q hq).2.le))).ne'
  exact (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans (hgood.trans hG)

private theorem sieve_denominator_lower {m d q₀ : ℕ} (A : Rows m d) (hm : 0 < m)
    (hdens : ∀ (t : Fin m → ℤ) (q : ℕ), q.Prime → q₀ < q →
      (m : ℝ) / q - (Nat.choose m 2 : ℝ) / (q : ℝ)^2 ≤ residueDensity A t q ∧
      residueDensity A t q ≤ (m : ℝ) / q ∧ (0 < m → 0 < residueDensity A t q))
    (hq₀ : 2 * m < q₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ t : Fin m → ℤ,
      c * (Real.log (R : ℝ))^m ≤ G A t q₀ R := by
  classical
  obtain ⟨K, B, X, _, hX, hbound⟩ := prime_sum_bounds m q₀
  let e : ℝ := 1 / (8 * (m : ℝ))
  have hem : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by
    dsimp [e]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨(3 / 4 : ℝ) * Real.exp (-K) * e^m, by positivity, ?_⟩
  have ht : Tendsto (fun R : ℕ => (R : ℝ)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually_ge_atTop X,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop B] with R hR hRX hRB
  intro t
  let x := (R : ℝ)^e
  change B ≤ Real.log x at hRB
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hx2 : 2 ≤ x := hX.trans hRX
  have hx0 : 0 ≤ x := by linarith
  have hxR : ⌊x⌋₊ ≤ R := (Nat.floor_le hx0).trans
    (Real.rpow_le_self_of_one_le hR1 he1) |> Nat.cast_le.mp
  have hlogx : Real.log x = e * Real.log (R : ℝ) := Real.log_rpow hRp _
  have ha (U : ℕ) (q : ℕ) (hq : q ∈ sievePrimes q₀ U) :=
    hdens t q (mem_sievePrimes_iff.mp hq).2.2 (mem_sievePrimes_iff.mp hq).1
  have hunit (U : ℕ) (q : ℕ) (hq : q ∈ sievePrimes q₀ U) :
      0 ≤ residueDensity A t q ∧ residueDensity A t q < 1 := by
    have hd := ha U q hq
    have hq' : (2 : ℝ) * m < q := by
      exact_mod_cast (hq₀.trans (mem_sievePrimes_iff.mp hq).1)
    have hqp : 0 < (q : ℝ) := by linarith
    refine ⟨(hd.2.2 hm).le, hd.2.1.trans_lt ?_⟩
    apply (div_lt_iff₀ hqp).mpr
    linarith
  obtain ⟨hl, hu⟩ := hbound x hRX (residueDensity A t)
    (fun q hq => ⟨(ha _ q hq).1, (ha _ q hq).2.1⟩)
  have hav : (∑ q ∈ sievePrimes q₀ ⌊x⌋₊, residueDensity A t q * Real.log (q : ℝ)) ≤
      Real.log (R : ℝ) / 4 := by
    calc
      _ ≤ (m : ℝ) * (Real.log x + B) := hu
      _ ≤ (m : ℝ) * (2 * Real.log x) := mul_le_mul_of_nonneg_left (by linarith only [hRB]) hem.le
      _ = _ := by rw [hlogx]; dsimp [e]; field_simp; ring
  calc
    _ = (3 / 4 : ℝ) * Real.exp ((m : ℝ) * Real.log (Real.log x) - K) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (Real.log_pos (by linarith)),
        hlogx, mul_pow, Real.exp_neg]
      ring
    _ ≤ (3 / 4 : ℝ) * Real.exp (∑ q ∈ sievePrimes q₀ ⌊x⌋₊, residueDensity A t q) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (by norm_num)
    _ ≤ _ := truncated_euler_product A t hxR (by omega) (hunit _) (hunit _) hav

private theorem cutoff_estimates (m : ℕ) :
    ∀ᶠ S : ℕ in atTop,
      let R : ℕ := ⌊(S : ℝ) ^ (1 / 12 : ℝ)⌋₊
      Real.log (S : ℝ) / 24 ≤ Real.log (R : ℝ) ∧
        (R : ℝ)^6 / S * (Real.log (S : ℝ))^m ≤ (2 : ℝ)^m := by
  let y (S : ℕ) := (S : ℝ) ^ (1 / 12 : ℝ)
  let z (S : ℕ) := (S : ℝ) ^ (1 / 2 : ℝ)
  have hy : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hz : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun S : ℕ => Real.log (z S)^m / z S) atTop (nhds 0) := by
    simpa only [one_mul, add_zero, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp hz
  filter_upwards [eventually_ge_atTop (2 : ℕ), hy.eventually_ge_atTop 4,
    ht.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with S hS hyS htS
  let R : ℕ := ⌊y S⌋₊
  change Real.log (S : ℝ) / 24 ≤ Real.log (R : ℝ) ∧
    (R : ℝ)^6 / S * (Real.log (S : ℝ))^m ≤ (2 : ℝ)^m
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  have hy0 : 0 < y S := by linarith
  have hR2 : 2 ≤ R := (Nat.le_floor_iff hy0.le).mpr (by simp; linarith)
  have hR2' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  have hR0 : (0 : ℝ) < R := by linarith
  have hyR : y S ≤ (R : ℝ)^2 := by
    have hfloor : y S < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith [mul_nonneg (show 0 ≤ (R : ℝ) - 2 by linarith) hR0.le]
  have hlogy : Real.log (y S) = (1 / 12 : ℝ) * Real.log (S : ℝ) := Real.log_rpow hS0 _
  have hlogz : Real.log (z S) = (1 / 2 : ℝ) * Real.log (S : ℝ) := Real.log_rpow hS0 _
  have hz0 : 0 < z S := Real.rpow_pos_of_pos hS0 _
  have hy6 : (y S)^6 = z S := by
    dsimp [y, z]
    rw [← Real.rpow_mul_natCast hS0.le]
    norm_num
  have hz2 : (z S)^2 = (S : ℝ) := by
    dsimp [z]
    rw [← Real.rpow_mul_natCast hS0.le]
    norm_num
  constructor
  · have hh := Real.log_le_log hy0 hyR
    rw [hlogy, Real.log_pow] at hh
    linarith
  · have hR6 : (R : ℝ)^6 ≤ z S := hy6 ▸
      pow_le_pow_left₀ (by positivity) (Nat.floor_le hy0.le) _
    have hlogs : (Real.log (S : ℝ))^m = (2 : ℝ)^m * Real.log (z S)^m := by
      rw [← mul_pow, hlogz]
      congr 1
      ring
    calc
      _ ≤ z S / S * (Real.log (S : ℝ))^m :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR6 hS0.le)
          (pow_nonneg (Real.log_nonneg hS1) _)
      _ = (2 : ℝ)^m * (Real.log (z S)^m / z S) := by
        rw [hlogs, ← hz2]
        field_simp
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left htS (by positivity : 0 ≤ (2 : ℝ)^m)

theorem avoidingLinearCongruences : avoidingLinearCongruencesStatement := by
  intro m d A hA
  by_cases hm : m = 0
  · subst m
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro t S hS
    simpa using sifted_le_one A t S 1 _ (by omega)
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  obtain ⟨C, hC, hweights⟩ := SieveWeights.sieveWeights d
  obtain ⟨q₀, hq₀, hdens, hw⟩ := hweights m A hA
  obtain ⟨c, hc, hG⟩ := sieve_denominator_lower A hm0 hdens hq₀
  let R (S : ℕ) := ⌊(S : ℝ) ^ (1 / 12 : ℝ)⌋₊
  have hR : Tendsto R atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have hevent : ∀ᶠ S : ℕ in atTop, ∀ t : Fin m → ℤ,
      siftedProportion A t S q₀ (R S) ≤
        ((c * (1 / 24 : ℝ)^m)⁻¹ + C * (2 : ℝ)^m) / (Real.log (S : ℝ))^m := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hR.eventually_ge_atTop 1,
      hR.eventually hG, cutoff_estimates m] with S hS hRS hGS hcut
    intro t
    change ∀ t, c * Real.log (R S : ℝ)^m ≤ G A t q₀ (R S) at hGS
    change Real.log (S : ℝ) / 24 ≤ Real.log (R S : ℝ) ∧
      (R S : ℝ)^6 / S * Real.log (S : ℝ)^m ≤ (2 : ℝ)^m at hcut
    have hlog : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
    have hp : 0 < Real.log (S : ℝ)^m := pow_pos hlog _
    obtain ⟨_, ρ, hρ, _, _, _, hbox⟩ := hw t (R S) hRS
    have hmain : (G A t q₀ (R S))⁻¹ ≤ (c * (1 / 24 : ℝ)^m)⁻¹ / Real.log (S : ℝ)^m := by
      have hh : c * (1 / 24 : ℝ)^m * Real.log (S : ℝ)^m ≤ G A t q₀ (R S) := by
        rw [mul_assoc, ← mul_pow, show (1 / 24 : ℝ) * Real.log (S : ℝ) =
          Real.log (S : ℝ) / 24 by ring]
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hcut.1 _) hc.le).trans (hGS t)
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) hh
    have herr : C * (R S : ℝ)^6 / S ≤ C * (2 : ℝ)^m / Real.log (S : ℝ)^m := by
      apply (le_div_iff₀ hp).mpr
      calc
        _ = C * ((R S : ℝ)^6 / S * Real.log (S : ℝ)^m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcut.2 hC
    have hupper := (abs_le.mp (hbox S (by omega))).2
    calc
      _ ≤ boxAverage S d (sieveSquare A t q₀ (R S) ρ) :=
        sifted_le_sieve A t S q₀ (R S) hRS ρ hρ
      _ ≤ (G A t q₀ (R S))⁻¹ + C * (R S : ℝ)^6 / S := by linarith
      _ ≤ _ := by rw [add_div]; exact add_le_add hmain herr
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let D : ℝ := (c * (1 / 24 : ℝ)^m)⁻¹ + C * (2 : ℝ)^m
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨q₀, D + (Real.log (N : ℝ))^m, hq₀, ?_, ?_⟩
  · exact add_nonneg hD (pow_nonneg (Real.log_natCast_nonneg N) _)
  intro t S hS
  have hlog : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
  have hp : 0 < Real.log (S : ℝ)^m := pow_pos hlog _
  by_cases hSN : N ≤ S
  · exact (hN S hSN t).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right
        (pow_nonneg (Real.log_natCast_nonneg N) _)) hp.le)
  · refine (sifted_le_one A t S q₀ (R S) (by omega)).trans ?_
    apply (le_div_iff₀ hp).mpr
    rw [one_mul]
    exact (pow_le_pow_left₀ hlog.le
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : S ≤ N))) _).trans
      (le_add_of_nonneg_left hD)

end LocalUniformity.UpperSieve
