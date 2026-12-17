import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ENormalizations
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WindowIntegral
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ACharacterLaws

open LocalUniformity
open scoped BigOperators

namespace ArithmeticShiftLaws.ENormalizations

open ComplexShiftLimits.Companion ENormalizationsSpec

theorem window_cube_count : windowCubeCountStatement := by
  intro s x H
  change (CubeSpec.intervalCubes s ⟨x, H⟩).card =
    (OrdinaryV89.cubes s (⌊x + H⌋ - ⌊x⌋).toNat).card
  simpa only [ShortInterval.integers, Int.card_Ioc] using
    OrdinaryV89.CubeIntervals.cubeCount s ⟨x, H⟩

theorem translate_window : translateWindowStatement := WindowIntegral.translate

theorem unit_cell : unitCellStatement := WindowIntegral.unitCell

theorem mean_local_gowers : meanLocalGowersStatement := by
  intro s H f X
  have hcard : (Finset.Ioc X (2 * X)).card = X := by
    rw [Nat.card_Ioc]
    omega
  change AnalyticData.meanLocalGowers s f X H =
    (∑ u ∈ Finset.Ioc X (2 * X), CubeWindows.A s H f u) / (X : ℝ)
  simpa only [Finset.expect_eq_sum_div_card, hcard] using
    WindowIntegral.meanLocalGowers s H f X

private theorem completed_twist_at_prime (ξ : ModelCharacter) (t : ℝ)
    (p : ℕ) (hp : p.Prime) (hnd : ¬ p ∣ ξ.character.conductor) :
    ((characterStar ξ.character * twist t) p : ℂ) = characterTwist ξ.character t p := by
  have hlevel : ¬ p ∣ (ξ.level : ℕ) := ξ.primitive ▸ hnd
  change ((characterStar ξ.character p * twist t p : Circle) : ℂ) = _
  rw [Circle.coe_mul, characterStar_apply_prime _ _ hp, ite_eq_right hlevel, twist_apply _ _ hp.pos]
  unfold characterTwist archimedeanTwist
  rw [mul_comm Complex.I (t : ℂ)]
  rfl

private theorem sq_norm_sub_of_circle (z w : Circle) :
    ‖(z : ℂ) - (w : ℂ)‖ ^ 2 = 2 * (1 - ((z : ℂ) * conjugate (w : ℂ)).re) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Circle.norm_coe, Circle.norm_coe]
  change 1 ^ 2 + 1 ^ 2 - 2 * ((z : ℂ) * conjugate (w : ℂ)).re = _
  ring

theorem prime_summand : primeSummandStatement := by
  intro f ξ t p hp hnd
  rw [sq_norm_sub_of_circle, completed_twist_at_prime ξ t p hp hnd, mul_div_assoc]

private theorem raw_twist_at_conductor_prime (ξ : ModelCharacter) (t : ℝ)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ ξ.character.conductor) :
    characterTwist ξ.character t p = 0 := by
  have hlevel : p ∣ (ξ.level : ℕ) := ξ.primitive ▸ hd
  have hunit : ¬ IsUnit (p : ZMod ξ.level) := by
    rw [ZMod.isUnit_iff_coprime]
    exact fun hc => hp.coprime_iff_not_dvd.mp hc hlevel
  unfold characterTwist
  rw [characterSequence_eq_zero ξ.character p hunit, zero_mul]

theorem prime_distance : primeDistanceStatement := by
  intro f ξ t X
  let P := primesUpTo X
  let q := ξ.character.conductor
  let a (p : ℕ) := ‖(f p : ℂ) - ((characterStar ξ.character * twist t) p : ℂ)‖ ^ 2 / (p : ℝ)
  let b (p : ℕ) := 2 * ((1 - ((f p : ℂ) * conjugate (characterTwist ξ.character t p)).re) / (p : ℝ))
  change |(∑ p ∈ P, a p) - 2 * (∑ p ∈ P, (1 -
    ((f p : ℂ) * conjugate (characterTwist ξ.character t p)).re) / (p : ℝ))| ≤ _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  change |∑ p ∈ P, (a p - b p)| ≤ 4 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ)
  calc
    _ ≤ ∑ p ∈ P, |a p - b p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, (if p ∣ q then 4 * (1 / (p : ℝ)) else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2
      by_cases hd : p ∣ q
      · rw [ite_eq_left hd]
        have hnorm : ‖(f p : ℂ) - ((characterStar ξ.character * twist t) p : ℂ)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])
        have ha : a p ≤ 4 * (1 / (p : ℝ)) := by
          dsimp only [a]
          rw [← mul_div_assoc, mul_one]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
          nlinarith [norm_nonneg ((f p : ℂ) - ((characterStar ξ.character * twist t) p : ℂ))]
        have ha0 : 0 ≤ a p := div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)
        have hb : b p = 2 * (1 / (p : ℝ)) := by
          simp [b, raw_twist_at_conductor_prime ξ t p hprime hd, conjugate]
        have hpos : 0 ≤ (1 : ℝ) / p := div_nonneg zero_le_one (Nat.cast_nonneg p)
        rw [abs_le, hb]
        constructor <;> linarith
      · rw [ite_eq_right hd, show a p = b p from prime_summand f ξ t p hprime hd, sub_self, abs_zero]
    _ ≤ _ := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
        have hprime : p.Prime := (Finset.mem_filter.mp hp).2
        have hq : q ≠ 0 := ξ.character.conductor_ne_zero
        exact Nat.mem_primeFactors.mpr ⟨hprime, hd, hq⟩
      · intro p _ _
        positivity

theorem rough_prime_coprime : roughPrimeCoprimeStatement := by
  intro X a ha p hp hR
  have hcut : 1 ≤ EDataSpec.roughCutoff X := Real.one_le_exp (sq_nonneg _)
  have hq : (a.xi.character.conductor : ℝ) ≤ EDataSpec.roughCutoff X :=
    ha.1.trans (Real.sqrt_le_self_iff.mpr (Or.inr hcut))
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hle : (p : ℝ) ≤ a.xi.character.conductor := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero a.xi.character.conductor_ne_zero) hd
  exact hR.not_ge (hle.trans hq)

private theorem rough_distance_of_circle {X : ℝ} {a : EDataSpec.ModelPair}
    (ha : EDataSpec.AdmissiblePair X a) {f : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → EDataSpec.roughCutoff X < (p : ℝ) →
      ∃ z : Circle, (z : ℂ) = f p) :
    EDataSpec.roughDistance X f a =
      2 * roughDistanceSq X (EDataSpec.roughCutoff X) f a.xi.character a.tau := by
  unfold EDataSpec.roughDistance EDataSpec.roughPrimeDistance roughDistanceSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp, hR⟩ := Finset.mem_filter.mp hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  have hnd := hprime.coprime_iff_not_dvd.mp (rough_prime_coprime X a ha p hprime hR)
  obtain ⟨z, hz⟩ := hf p hprime hR
  have hconj : conjugate (characterTwist a.xi.character a.tau p) =
      conjugate (characterSequence a.xi.character p) * archimedeanTwist (-a.tau) p := by
    unfold characterTwist
    simp only [conjugate, star_mul', archimedeanTwist, RCLike.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  rw [← hz, ← completed_twist_at_prime a.xi a.tau p hprime hnd, sq_norm_sub_of_circle,
    completed_twist_at_prime a.xi a.tau p hprime hnd, hconj, mul_assoc, mul_div_assoc]

theorem rough_distance : roughDistanceStatement := by
  intro f X a ha
  exact rough_distance_of_circle ha (fun p _ _ => ⟨f p, rfl⟩)

theorem rough_pair_distance : roughPairDistanceStatement := by
  intro X a b ha hb
  apply rough_distance_of_circle hb
  intro p hp hR
  exact ⟨(characterStar a.xi.character * twist a.tau) p,
    completed_twist_at_prime a.xi a.tau p hp
      (hp.coprime_iff_not_dvd.mp (rough_prime_coprime X a ha p hp hR))⟩

end ArithmeticShiftLaws.ENormalizations
