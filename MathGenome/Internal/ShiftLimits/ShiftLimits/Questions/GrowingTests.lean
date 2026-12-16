import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.GrowingTests

namespace ShiftLimits

noncomputable section

abbrev logSampleSize := @GrowingTestsSpec.logSampleSize
abbrev arithmeticWord := @GrowingTestsSpec.arithmeticWord
abbrev blockEntropy := @GrowingTestsSpec.blockEntropy
abbrev finiteRangeBlockEntropy := @GrowingTestsSpec.finiteRangeBlockEntropy
abbrev primeResidueValue := @GrowingTestsSpec.primeResidueValue
abbrev residueMultiplicative := @GrowingTestsSpec.residueMultiplicative
abbrev multiplicativityDefect := @GrowingTestsSpec.multiplicativityDefect
abbrev residueWord := @GrowingTestsSpec.residueWord
abbrev liouvilleBitWord := @GrowingTestsSpec.liouvilleBitWord
abbrev binaryHammingBall := @GrowingTestsSpec.binaryHammingBall
abbrev binaryHammingBallFraction := @GrowingTestsSpec.binaryHammingBallFraction

variable {G : Type*} [CommGroup G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)

@[simp]
theorem residueMultiplicative_one : residueMultiplicative q P 1 = 1 := by
  simp [GrowingTestsSpec.residueMultiplicative]

theorem residueMultiplicative_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    residueMultiplicative q P (a * b) =
      residueMultiplicative q P a * residueMultiplicative q P b := by
  unfold residueMultiplicative GrowingTestsSpec.residueMultiplicative
  rw [Nat.factorization_mul ha.ne' hb.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem residueMultiplicative_isCompletelyMultiplicative :
    residueMultiplicative q P 1 = 1 ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        residueMultiplicative q P (a * b) =
          residueMultiplicative q P a * residueMultiplicative q P b :=
  ⟨residueMultiplicative_one q P, fun _ _ => residueMultiplicative_mul q P⟩

theorem residueMultiplicative_eq_primeResidueValue {p : ℕ} (hp : p.Prime) :
    residueMultiplicative q P p = primeResidueValue q P p := by
  simp [GrowingTestsSpec.residueMultiplicative, hp.factorization]

theorem residueMultiplicative_prime {p : ℕ} (hp : p.Prime) :
    (∀ h : ¬ p ∣ (q : ℕ),
      residueMultiplicative q P p = P (ZMod.unitOfCoprime p
        ((Nat.Prime.coprime_iff_not_dvd hp).2 h))) ∧
    (p ∣ (q : ℕ) → residueMultiplicative q P p = 1) := by
  rw [residueMultiplicative_eq_primeResidueValue q P hp]
  constructor
  · intro h
    exact dite_eq_left ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  · intro h
    exact dite_eq_right fun hc => (Nat.Prime.coprime_iff_not_dvd hp).1 hc h

end

end ShiftLimits
