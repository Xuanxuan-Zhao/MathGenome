import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

namespace ArithmeticShiftLaws

noncomputable section

abbrev characterConductor := @CharacterPhaseSpec.characterConductor
abbrev IsPrimitiveCharacter := @CharacterPhaseSpec.IsPrimitiveCharacter
abbrev characterStar := @CharacterPhaseSpec.characterStar
abbrev twist := CharacterPhaseSpec.twist
abbrev primeDistance := CharacterPhaseSpec.primeDistance
abbrev primeDistanceAt := CharacterPhaseSpec.primeDistanceAt

/-- The conductor is the least divisor through which the character on units factors. -/
theorem characterConductor_isLeast {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    IsLeast {d : ℕ | χ.FactorsThrough d} (characterConductor χ) := by
  refine ⟨χ.factorsThrough_conductor, ?_⟩
  intro d hd
  exact Nat.sInf_le (show d ∈ χ.conductorSet from hd)

theorem characterStar_apply_prime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ) (hp : p.Prime) :
    (characterStar χ p : ℂ) = if p ∣ q then 1 else χ (p : ZMod q) := by
  unfold characterStar CharacterPhaseSpec.characterStar
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
  by_cases hd : p ∣ q
  · simp [hd]
  · simp [hd, hp]

theorem characterStar_modulus_one (χ : DirichletCharacter ℂ 1) :
    characterStar χ = 1 := by
  apply ShiftLimits.Phase.ext_on_primes
  intro p hp
  rw [ShiftLimits.Phase.one_eval, ← Circle.coe_eq_one, characterStar_apply_prime χ p hp]
  rw [ite_eq_right (fun h => hp.ne_one (Nat.dvd_one.mp h)),
    Subsingleton.elim (p : ZMod 1) 1, map_one]

theorem twist_apply (t : ℝ) (n : ℕ) (_hn : 0 < n) :
    (twist t n : ℂ) = Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
  change (Circle.exp (t * Real.log (n : ℝ)) : ℂ) = _
  rw [Circle.coe_exp, Complex.ofReal_mul]
  congr 1
  ac_rfl

theorem primeDistance_eq_delta (N : ℕ) (f g : CompletePhase) :
    primeDistance N (fun n => f n) (fun n => g n) = ShiftLimits.Phase.delta N f g :=
  rfl

theorem primeDistanceAt_eq_delta (Y : ℝ) (f g : CompletePhase) :
    primeDistanceAt Y (fun n => f n) (fun n => g n) = ShiftLimits.Phase.delta ⌊Y⌋₊ f g :=
  rfl

end

end ArithmeticShiftLaws
