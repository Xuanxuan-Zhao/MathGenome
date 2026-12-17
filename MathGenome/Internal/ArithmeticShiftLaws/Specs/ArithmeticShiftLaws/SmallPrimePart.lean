import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates

open Filter MeasureTheory
open LocalUniformity (primesUpTo)

namespace ArithmeticShiftLaws.SmallPrimePartSpec

open CoreSpec PhaseClassSpec PrimePartsSpec
noncomputable section
open Classical

/-- The lower and upper cutoffs for the part supported on primes at most `y`. -/
def InPrimePartWindow (C : ℝ) (D : ℕ) (y : ℝ) (B n : ℕ) : Prop :=
  C * D ≤ (primePart (primesUpTo y) n : ℝ) ∧ primePart (primesUpTo y) n ≤ B

private theorem enlarged_pos {C : ℝ} (hC : 1 ≤ C) {N : ℕ} (hN : 0 < N) :
    0 < ⌊C * (N : ℝ)⌋₊ := by
  have h : N ≤ ⌊C * (N : ℝ)⌋₊ := Nat.le_floor
    (by simpa using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg N))
  exact hN.trans_le h

/-- A fixed window loses arbitrarily little probability on the enlarged prefix. -/
def smallPrimePartWindowStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (C : ℝ) (hC : 1 ≤ C)
    (D : ℕ) (Q : Finset ℕ), 0 < D → IsPrimeSet Q →
    ∀ ε : ℝ, 0 < ε →
      ∃ (y : ℝ) (B : ℕ), Q ⊆ primesUpTo y ∧
        ∀ᶠ j in atTop,
          (uniformPrefix ⌊C * (N j : ℝ)⌋₊ (enlarged_pos hC (hN.1 j)) : Measure ℕ)
            {n | ¬ InPrimePartWindow C D y B n} < ENNReal.ofReal ε

/-- After the window and loss parameter are fixed, a threshold works for every row
with at most `B * η * N j` exceptions inside the window. -/
def smallPrimePartTransferCountStatement : Prop :=
  ∀ {E : Type*} [Norm E] (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (F : ℕ → ℕ → E), IsTight N hN F →
    ∀ (C y : ℝ) (D B : ℕ) (d : Finset ℕ), 1 ≤ C → 0 < D →
      (∀ a ∈ d, 0 < a ∧ a ≤ D) → ∀ η : ℝ, 0 < η →
      ∃ K : ℝ, ∀ j : ℕ,
        (((Finset.Icc 1 ⌊C * (N j : ℝ)⌋₊).filter
          (fun n => InPrimePartWindow C D y B n ∧
            ∃ a ∈ d, K < ‖F j (a * primeFreePart (primesUpTo y) n)‖)).card : ℝ)
          ≤ (B : ℝ) * η * (N j : ℝ)

/-- Tightness on the original prefix controls all fixed dilates of the same
prime-free cofactor on most of the enlarged prefix. -/
def smallPrimePartTransferStatement : Prop :=
  ∀ {E : Type*} [Norm E] (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (F : ℕ → ℕ → E), IsTight N hN F →
    ∀ (C : ℝ) (hC : 1 ≤ C) (D : ℕ) (Q : Finset ℕ) (d : Finset ℕ),
      0 < D → IsPrimeSet Q → (∀ a ∈ d, 0 < a ∧ a ≤ D) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (y : ℝ) (B : ℕ) (K : ℝ), Q ⊆ primesUpTo y ∧
          ∀ᶠ j in atTop,
            (uniformPrefix ⌊C * (N j : ℝ)⌋₊ (enlarged_pos hC (hN.1 j)) : Measure ℕ)
              {n | ¬ (InPrimePartWindow C D y B n ∧
                (0 < primeFreePart (primesUpTo y) n ∧
                  D * primeFreePart (primesUpTo y) n ≤ N j) ∧
                Avoids (primeFreePart (primesUpTo y) n) Q ∧
                ∀ a ∈ d, ‖F j (a * primeFreePart (primesUpTo y) n)‖ ≤ K)}
              < ENNReal.ofReal ε

end

end ArithmeticShiftLaws.SmallPrimePartSpec
