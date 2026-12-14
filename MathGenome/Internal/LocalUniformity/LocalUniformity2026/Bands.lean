import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bands
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LocalUniformity

namespace Bands

noncomputable section

abbrev completePrimeBand := LocalUniformity.completePrimeBand
abbrev harmonicMass := LocalUniformity.harmonicMass
abbrev harmonicLaw := LocalUniformity.harmonicLaw
abbrev bandWeight := LocalUniformity.bandWeight
abbrev primeDrawWeight := LocalUniformity.primeDrawWeight

end
end Bands

theorem mem_completePrimeBand : BandsSpec.memCompletePrimeBandStatement := by
  intro lower upper p
  have hmem : p ∈ primesUpTo upper ↔ p.Prime ∧ (p : ℝ) ≤ upper := mem_primesUpTo upper p
  simp only [completePrimeBand, Finset.mem_filter, hmem]
  tauto

theorem harmonicMass_pos : BandsSpec.harmonicMassPosStatement := by
  intro band hband hprime
  exact Finset.sum_pos (fun p hp => one_div_pos.mpr (Nat.cast_pos.mpr (hprime p hp).pos)) hband

theorem harmonicLaw_isProbabilityWeight : BandsSpec.harmonicLawProbabilityStatement := by
  intro band hband hprime
  have hmass := harmonicMass_pos band hband hprime
  constructor
  · intro p hp
    exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg p) hmass.le)
  · simp only [harmonicLaw, ← one_div_mul_one_div, ← Finset.sum_mul]
    rw [← harmonicMass, mul_one_div, div_self hmass.ne']

theorem primeDrawWeight_one : BandsSpec.primeDrawWeightOneStatement := by
  intro band ν n
  simp only [primeDrawWeight, weightedAverage, smul_eq_mul, Fin.prod_univ_one]
  refine Finset.sum_equiv (Equiv.funUnique (Fin 1) ℕ) (fun ps => ?_) (fun _ _ => rfl)
  simp [Fintype.mem_piFinset, Fin.forall_fin_one, Equiv.funUnique, Equiv.piUnique]

theorem primeDrawWeight_two : BandsSpec.primeDrawWeightTwoStatement := by
  intro band ν n
  simp only [primeDrawWeight, weightedAverage, smul_eq_mul, Fin.prod_univ_two]
  rw [← Finset.sum_product' band band
    (fun p q => (ν p * ν q) * (if p * q ∣ n then ((p * q : ℕ) : ℝ) else 0))]
  refine Finset.sum_equiv (finTwoArrowEquiv ℕ) (fun ps => ?_) (fun _ _ => rfl)
  simp [Fintype.mem_piFinset, Fin.forall_fin_two, finTwoArrowEquiv, piFinTwoEquiv]

theorem primeDrawWeight_two_split : BandsSpec.primeDrawWeightTwoSplitStatement := by
  intro band ν n hprime
  rw [primeDrawWeight_two, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← band.sum_erase_add _ hp, add_comm]
  congr 1
  · simp only [pow_two, Nat.cast_mul]
    by_cases hdvd : p * p ∣ n
    · simp only [hdvd, ite_true, mul_one]
      ring
    · simp [hdvd]
  · apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    have hcop := (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne.symm
    have hdvd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h : p ∣ n ∧ q ∣ n
    · simp [hdvd, h, Nat.cast_mul]
      ring
    · simp [hdvd, h]

theorem bandWeight_eq_primeDrawWeight : BandsSpec.bandWeightEqPrimeDrawWeightStatement := by
  intro band n hband hprime
  rw [primeDrawWeight_one, bandWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hprime p hp).pos).ne'
  have hm := (harmonicMass_pos band hband hprime).ne'
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ite_true, mul_one, harmonicLaw]
    field_simp
  · simp [hdvd]

private theorem dvd_mul_iff_of_coprime {a d n : ℕ} (h : a.Coprime d) :
    a ∣ d * n ↔ a ∣ n :=
  ⟨h.dvd_of_dvd_mul_left, fun ha => Nat.dvd_mul_left_of_dvd ha d⟩

theorem primeDrawWeight_coprime_dilation : BandsSpec.primeDrawWeightCoprimeDilationStatement := by
  intro band ν s d n hcop
  unfold primeDrawWeight weightedAverage
  apply Finset.sum_congr rfl
  intro ps hps
  have hprod : (∏ i, ps i).Coprime d :=
    Nat.coprime_fintype_prod_left_iff.mpr fun i => hcop (ps i) (Fintype.mem_piFinset.mp hps i)
  simp only [dvd_mul_iff_of_coprime hprod]

theorem bandWeight_coprime_dilation : BandsSpec.bandWeightCoprimeDilationStatement := by
  intro band d n hcop
  unfold bandWeight
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [dvd_mul_iff_of_coprime (hcop p hp)]

theorem disjoint_primeProduct_coprime : BandsSpec.disjointPrimeProductCoprimeStatement := by
  intro band other s qs hdisjoint hband hother hqs p hp
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro i
  apply (Nat.coprime_primes (hband p hp) (hother (qs i) (hqs i))).mpr
  intro heq
  exact Finset.disjoint_left.mp hdisjoint hp (heq ▸ hqs i)

end LocalUniformity
