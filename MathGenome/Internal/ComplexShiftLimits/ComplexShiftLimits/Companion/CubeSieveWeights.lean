import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieveWeights
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeSieveDensity
import Mathlib.Data.Nat.Choose.Bounds
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open LocalUniformity.SieveWeightSpec

namespace ComplexShiftLimits.Companion.CubeSieveWeights

open CubeSieveDensitySpec CubeSieveWeightsSpec

open private primeProduct_squarefree selberg_weights terms_eq_g
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SieveWeights

/-- The Bonferroni bounds give the strict density range needed at the
source's lower cutoff for primes. -/
private theorem prime_density_range {s p : ℕ} (hp : p.Prime) (hcut : 2 * 2 ^ s < p) :
    0 < residueValue s p ∧ residueValue s p < 1 / 2 := by
  let d : ℕ := 2 ^ s
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hcut' : (2 : ℝ) * d < p := by exact_mod_cast hcut
  have hratio : (d : ℝ) / p < 1 / 2 := by
    rw [div_lt_iff₀ hp₀]
    linarith
  have hpos : 0 < (d : ℝ) / p := div_pos hd hp₀
  have hchoose : (d.choose 2 : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
    simpa using (Nat.choose_le_pow_div (α := ℝ) 2 d)
  have herror : (d.choose 2 : ℝ) / (p : ℝ) ^ 2 ≤ ((d : ℝ) / p) ^ 2 / 2 := by
    rw [div_pow, div_right_comm]
    exact div_le_div_of_nonneg_right hchoose (sq_nonneg _)
  have hbounds := CubeSieveDensity.prime_bounds s p hp
  have hdcast : (d : ℝ) = (2 : ℝ) ^ s := by simp [d]
  rw [← hdcast] at hbounds
  change (d : ℝ) / p - (d.choose 2 : ℝ) / (p : ℝ)^2 ≤ residueValue s p ∧
    residueValue s p ≤ (d : ℝ) / p at hbounds
  refine ⟨?_, hbounds.2.trans_lt hratio⟩
  have hsq := mul_nonneg hpos.le (sub_nonneg.mpr hratio.le)
  nlinarith [hbounds.1, herror]

theorem weights : weightsStatement := by
  intro s P _ hP
  let q₀ : ℕ := 2 * 2 ^ s
  let R := cutoffValue P
  let M := primeProduct q₀ R
  have hR : 0 < R := by
    change 0 < ⌊(P : ℝ) ^ (1 / 10 : ℝ)⌋₊
    rw [Nat.floor_pos]
    exact Real.one_le_rpow (by exact_mod_cast hP) (by norm_num)
  have hM : Squarefree M := primeProduct_squarefree q₀ R
  have hprimeFactors : M.primeFactors = sievePrimes q₀ R :=
    Nat.primeFactors_prod (fun _ h => (Finset.mem_filter.mp h).2)
  have hsmall (p : ℕ) (hp : p.Prime) (hpM : p ∣ M) :
      0 < alpha (rows s) 0 p ∧ alpha (rows s) 0 p < 1 / 2 := by
    have hmem : p ∈ sievePrimes q₀ R := by
      rw [← hprimeFactors]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpM, hM.ne_zero⟩
    rw [LocalUniformity.SieveWeights.alpha_prime _ _ hp]
    exact prime_density_range hp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).1
  -- Only the modulus and local densities enter the Selberg quadratic form.
  let sieve : BoundingSieve := {
    support := ∅
    prodPrimes := M
    prodPrimes_squarefree := hM
    weights := fun _ => 0
    weights_nonneg := fun _ => le_rfl
    totalMass := 0
    nu := alpha (rows s) 0
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
    nu_pos_of_prime := fun p hp hpM => (hsmall p hp hpM).1
    nu_lt_one_of_prime := fun p hp hpM => (hsmall p hp hpM).2.trans (by norm_num) }
  have hdiv {a : ℕ} (ha : a ∈ moduliValue s P) : a ∣ M :=
    (LocalUniformity.SieveWeights.mem_sieveDivisors.mp
      (show a ∈ sieveDivisors q₀ R from ha)).1
  have htruncated : (∑ a ∈ moduliValue s P, sieve.selbergTerms a) = truncatedValue s P := by
    unfold truncatedValue
    apply Finset.sum_congr rfl
    intro a ha
    have ha₀ := ne_zero_of_dvd_ne_zero hM.ne_zero (hdiv ha)
    rw [terms_eq_g (rows s) 0 sieve rfl a ha₀]
    exact ArithmeticFunction.prodPrimeFactors_apply ha₀
  have hdensity {a : ℕ} (ha : a ∣ M) : sieve.nu a = densityValue s a :=
    ArithmeticFunction.prodPrimeFactors_apply (ne_zero_of_dvd_ne_zero hM.ne_zero ha)
  obtain ⟨hpos, α, hone, hsupport, hbound, hform⟩ :=
    selberg_weights sieve R hR (fun p hp hpM => (hsmall p hp hpM).2)
  change 0 < ∑ a ∈ moduliValue s P, sieve.selbergTerms a at hpos
  change (∑ a ∈ moduliValue s P, ∑ b ∈ moduliValue s P, α a * α b * sieve.nu (a.lcm b)) =
    (∑ a ∈ moduliValue s P, sieve.selbergTerms a)⁻¹ at hform
  rw [htruncated] at hpos hform
  refine ⟨hpos, α, hone, hsupport, hbound, ?_⟩
  rw [← hform]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [hdensity (Nat.lcm_dvd (hdiv ha) (hdiv hb))]

end ComplexShiftLimits.Companion.CubeSieveWeights
