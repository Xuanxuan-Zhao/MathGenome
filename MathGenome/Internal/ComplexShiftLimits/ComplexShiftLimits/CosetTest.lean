import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CosetTest
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveModulus

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

abbrev comparisonModulus := CosetTestSpec.comparisonModulus
abbrev IsAllowedDisplacement := CosetTestSpec.IsAllowedDisplacement
abbrev residuePrimeCharacter := @CosetTestSpec.residuePrimeCharacter
abbrev comparisonCentre := CosetTestSpec.comparisonCentre
abbrev comparisonRatio := CosetTestSpec.comparisonRatio
abbrev comparisonCandidates := CosetTestSpec.comparisonCandidates
abbrev comparisonPhases := CosetTestSpec.comparisonPhases
abbrev ambiguityOrder := CosetTestSpec.ambiguityOrder

/-- A displacement that vanishes modulo every prime factor preserves units. -/
theorem isUnit_add_of_isAllowedDisplacement {L : ℕ+} {a x : ZMod (L : ℕ)}
    (ha : IsAllowedDisplacement L a) (hx : IsUnit x) : IsUnit (x + a) := by
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  by_contra hn
  have hc : ¬(x + a).val.Coprime (L : ℕ) := by
    simpa only [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] using hn
  obtain ⟨p, hp, hval, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  let reduce := ZMod.castHom hpL (ZMod p)
  have hz : reduce (x + a) = 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hval
  have ha' : reduce a = 0 := ha ⟨p, hp⟩ hpL
  rw [map_add, ha', add_zero] at hz
  let : Fact p.Prime := ⟨hp⟩
  exact (hx.map reduce).ne_zero hz

/-- At a prime retained by the live modulus, all prime powers from divisors of
the conductor argument are available for reduction. -/
theorem primePower_dvd_liveModulus {B : Set Nat.Primes} {k : ℕ} {q q' : ℕ+}
    {p : Nat.Primes} (hp : p ∈ liveModulusPrimes B k q) (hq : (q' : ℕ) ∣ (q : ℕ)) :
    p.val ^ (q' : ℕ).factorization p.val ∣ (liveModulus B k q : ℕ) := by
  apply (p.prop.pow_dvd_iff_le_factorization (liveModulus B k q).ne_zero).2
  rw [liveModulusFactorization B k q p, ite_eq_left hp]
  exact ((Nat.factorization_le_iff_dvd q'.ne_zero q.ne_zero).2 hq p.val).trans (le_max_right ..)

/-- On units the residue evaluator is the CRT character after reduction. -/
theorem coe_residuePrimeCharacter {χ : ResidueSpec.ModelCharacter} {p : Nat.Primes}
    {L : ℕ+} (hp : p.val ∈ (χ.level : ℕ).primeFactors)
    (hd : p.val ^ (χ.level : ℕ).factorization p.val ∣ (L : ℕ))
    {x : ZMod (L : ℕ)} (hx : IsUnit x) :
    (residuePrimeCharacter χ p (L := L) x : ℂ) =
      LocalPairsSpec.conductorPrimeCharacter χ ⟨p.val, hp⟩
        (ZMod.castHom hd (ZMod (p.val ^ (χ.level : ℕ).factorization p.val)) x) := by
  have hunit : IsUnit (ZMod.cast x : ZMod (p.val ^ (χ.level : ℕ).factorization p.val)) :=
    hx.map (ZMod.castHom hd _)
  simp [CosetTestSpec.residuePrimeCharacter, hp, hunit]

/-- Under the good-prime matching condition, the finite centering rotation
agrees with the sum over all good primes. -/
theorem comparisonCentre_eq_tsum (B : Set Nat.Primes) (χ₁ χ₂ : ResidueSpec.ModelCharacter)
    (w₁ w₂ : ShiftSpec.Phase)
    (hmatch : ∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p =
      LocalPairsSpec.localPhasePair χ₂ w₂ p) :
    comparisonCentre B χ₁ χ₂ w₁ w₂ =
      Circle.exp (-∑' p : {p : Nat.Primes // p ∉ B},
        (ResidueSpec.principalAngle w₁ p.val - ResidueSpec.principalAngle w₂ p.val) /
          ((p.val.val : ℝ) - 1)) := by
  classical
  let primes := ((↑(χ₁.level.lcm χ₂.level) : ℕ).primeFactors.subtype Nat.Prime).filter (· ∉ B)
  change Circle.exp (-∑ p ∈ primes, _) = _
  congr 2
  rw [tsum_eq_sum (s := primes.subtype (· ∉ B))]
  · symm
    exact Finset.sum_subtype_of_mem (s := primes) (p := fun p : Nat.Primes => p ∉ B)
      (fun p : Nat.Primes =>
        (ResidueSpec.principalAngle w₁ p - ResidueSpec.principalAngle w₂ p) /
          ((p.val : ℝ) - 1))
      (fun p hp => (Finset.mem_filter (p := fun p : Nat.Primes => p ∉ B)).1 hp |>.2)
  · intro p hp
    have hout : p.val.val ∉ (↑(χ₁.level.lcm χ₂.level) : ℕ).primeFactors := by
      intro h
      exact hp (Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_subtype.mpr h, p.prop⟩))
    have hoff (χ : ResidueSpec.ModelCharacter)
        (hχ : (χ.level : ℕ) ∣ (↑(χ₁.level.lcm χ₂.level) : ℕ)) :
        p.val.val ∉ (χ.level : ℕ).primeFactors := by
      intro h
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp h
      exact hout (Nat.mem_primeFactors.mpr
        ⟨hprime, hd.trans hχ, (χ₁.level.lcm χ₂.level).ne_zero⟩)
    have hw := congrArg Prod.snd (hmatch p.val p.prop)
    change LocalPairsSpec.localPhaseMultiplier χ₁ w₁ p.val =
      LocalPairsSpec.localPhaseMultiplier χ₂ w₂ p.val at hw
    simp only [LocalPairsSpec.localPhaseMultiplier, hoff χ₁ (Nat.dvd_lcm_left ..),
      hoff χ₂ (Nat.dvd_lcm_right ..), ite_false] at hw
    simp [ResidueSpec.principalAngle, hw]

end
end ComplexShiftLimits
