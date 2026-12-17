import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineExtraction

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.AffineSplitSpec

open ShiftSpec ResidueSpec AffineDataSpec AffineFactorsSpec AffineExtractionSpec

noncomputable section

/-- Mean absolute error with primes through `Y` deleted. Zero deletes no primes. -/
def splitError (Y : ℕ) (H : Positive → ℂ) (w : Phase) (u r : Positive → ℂ)
    (m : Positive) : ℝ :=
  ‖restrictAffinePrimes (fun p => Y < p) H m -
    restrictAffinePrimes (fun p => Y < p) (fun n => (w n.val : ℂ) * u n) m * r m‖

/-- The distance to the trivial character at frequency zero. -/
def residualPrimeDistance (M : ℕ) (r : Positive → ℂ) : ℝ :=
  ∑ p ∈ primesThrough M, (1 - (r (affinePrimePower p 1)).re) / (p.val : ℝ)

def affineSplitStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → Positive) (H : ℕ → Fin k → Positive → ℂ)
    (h u : Fin k → Positive → ℂ) (w : Fin k → Phase) (C : ℝ),
    Tendsto (fun i => (N i : ℕ)) atTop atTop →
    (∀ i j, IsMultiplicative (H i j)) →
    (∀ i j, H i j 1 = 1) → (∀ i j n, ‖H i j n‖ ≤ 1) →
    (∀ i j, residualPrimeDistance (N i).val (H i j) ≤ C) →
    (∀ j n, Tendsto (fun i => H i j n) atTop (𝓝 (h j n))) →
    (∀ j p, w j p.val = unitDirection (h j (affinePrimePower p 1))) →
    (∀ j, IsMultiplicative (u j)) → (∀ j, u j 1 = 1) →
    (∀ j n, ‖u j n‖ ≤ 1) →
    (∀ j n, u j n = h j n * star (w j n.val : ℂ)) →
    (∀ j p, u j (affinePrimePower p 1) = (‖h j (affinePrimePower p 1)‖ : ℂ)) →
    (∀ j, Summable (fun p : Nat.Primes =>
      (1 - (h j (affinePrimePower p 1)).re) / (p.val : ℝ))) →
    (∀ j, Summable (fun p : Nat.Primes =>
      (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ))) →
    ∃ (P : ℕ → ℕ) (r : ℕ → Fin k → Positive → ℂ),
      Tendsto P atTop atTop ∧
      (∀ i j, IsCompletelyMultiplicative (r i j)) ∧
      (∀ i j, r i j 1 = 1) ∧ (∀ i j n, ‖r i j n‖ ≤ 1) ∧
      (∀ i j p, r i j (affinePrimePower p 1) =
        if p.val ≤ P i then 1
        else H i j (affinePrimePower p 1) * star (w j p.val : ℂ)) ∧
      (∀ j n, ∀ᶠ i in atTop, r i j n = 1) ∧
      (∀ (D : Positive), ∃ B : ℝ, ∀ i j, residualPrimeDistance ((D * N i).val) (r i j) ≤ B) ∧
      (∀ (D : Positive) (Y : ℕ) j,
        Tendsto (fun i =>
          (∑ m ∈ Finset.range (D * N i).val,
            splitError Y (H i j) (w j) (u j) (r i j) ⟨m + 1, Nat.succ_pos _⟩) /
          ((D * N i).val : ℝ)) atTop (𝓝 0)) ∧
      (∀ (forms : AffineForms k) (Y : ℕ) j,
        Tendsto (fun i =>
          (∑ n ∈ Finset.range (N i).val,
            if hp : 0 < affineArgument forms j ((n + 1 : ℕ) : ℤ) then
              splitError Y (H i j) (w j) (u j) (r i j)
                ⟨(affineArgument forms j ((n + 1 : ℕ) : ℤ)).toNat,
                  Int.pos_iff_toNat_pos.mp hp⟩
            else 0) / ((N i).val : ℝ)) atTop (𝓝 0))

end
end ComplexShiftLimits.AffineSplitSpec
