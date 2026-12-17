import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineFactors

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace ComplexShiftLimits.AffineExtractionSpec

open ShiftSpec ResidueSpec AffineDataSpec AffineFactorsSpec

noncomputable section

/-- Normalize a nonzero number to the circle, and use one at zero. -/
def unitDirection (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), (mem_sphere_zero_iff_norm).2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)])⟩

/-- The local upper bound for the mean deviation from one. -/
def affineRadialCost (u : Positive → ℂ) (p : Nat.Primes) : ℝ :=
  (1 - (u (affinePrimePower p 1)).re) / (p.val : ℝ) + 2 / (p.val : ℝ)^2

def affineExtractStatement : Prop :=
  ∀ {k : ℕ} {q₀ : Positive} (N : ℕ → Positive) (rows : ℕ → AffineRow k q₀)
    (K : ℕ) (C : ℝ) (χ : ℕ → Fin k → ModelCharacter) (t : ℕ → Fin k → ℝ),
    Tendsto (fun i => (N i : ℕ)) atTop atTop →
    (∀ i, AffineModelsAdmissible (rows i) (N i) K C (χ i) (t i)) →
    ∃ (φ : ℕ → ℕ) (ξ : Fin k → ModelCharacter) (ψ : ℤ → ℂ)
      (h u : Fin k → Positive → ℂ) (w : Fin k → Phase),
      StrictMono φ ∧ (∀ i, χ (φ i) = ξ) ∧
      Function.Periodic ψ ((q₀ : ℕ) : ℤ) ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      Tendsto (fun i => ⨆ r : ZMod (q₀ : ℕ), ‖(rows (φ i)).weight (r.val : ℤ) - ψ (r.val : ℤ)‖)
        atTop (𝓝 0) ∧
      ∀ j, (∀ n, Tendsto (fun i => affineUntwisted (rows (φ i)) (χ (φ i)) (t (φ i)) j n)
          atTop (𝓝 (h j n))) ∧
        IsMultiplicative (h j) ∧ h j 1 = 1 ∧ (∀ n, ‖h j n‖ ≤ 1) ∧
        (∑' p : Nat.Primes, (1 - (h j (affinePrimePower p 1)).re) / (p.val : ℝ)) ≤ C ∧
        Summable (fun p : Nat.Primes => (1 - (h j (affinePrimePower p 1)).re) / (p.val : ℝ)) ∧
        (∀ p : Nat.Primes, w j p.val = unitDirection (h j (affinePrimePower p 1))) ∧
        AdmissiblePhase (w j) ∧ IsMultiplicative (u j) ∧ u j 1 = 1 ∧
        (∀ n, ‖u j n‖ ≤ 1) ∧ (∀ n, u j n = h j n * star (w j (n : ℕ) : ℂ)) ∧
        (∀ p : Nat.Primes, u j (affinePrimePower p 1) = (‖h j (affinePrimePower p 1)‖ : ℂ)) ∧
        Summable (fun p : Nat.Primes => (1 - (u j (affinePrimePower p 1)).re) / (p.val : ℝ))

def affineRadialTailStatement : Prop :=
  ∀ (u : Positive → ℂ), u 1 = 1 → (∀ n, ‖u n‖ ≤ 1) →
    (∀ p : Nat.Primes, u (affinePrimePower p 1) = (‖u (affinePrimePower p 1)‖ : ℂ)) →
    Summable (fun p : Nat.Primes => (1 - (u (affinePrimePower p 1)).re) / (p.val : ℝ)) →
    Summable (affineRadialCost u) ∧
    (∀ᵐ z ∂residueHaar,
      Summable (fun p : Nat.Primes => ‖u (affinePrimePower p (valuation p z)) - 1‖) ∧
      Multipliable (fun p : Nat.Primes => u (affinePrimePower p (valuation p z)))) ∧
    (∀ Y : ℕ,
      (∫⁻ z, ∑' p : {p : Nat.Primes // Y < p.val},
        ENNReal.ofReal ‖u (affinePrimePower p.val (valuation p.val z)) - 1‖ ∂residueHaar) ≤
        ∑' p : {p : Nat.Primes // Y < p.val}, ENNReal.ofReal (affineRadialCost u p.val)) ∧
    (∀ (M : Positive) (Y : ℕ) (S : Finset Nat.Primes), (∀ p ∈ S, Y < p.val) →
      (∑ m ∈ Finset.range (M : ℕ), ∑ p ∈ S,
        ‖u (affinePrimePower p ((m + 1).factorization p.val)) - 1‖) / (M.val : ℝ) ≤
        ∑' p : {p : Nat.Primes // Y < p.val}, affineRadialCost u p.val)

end
end ComplexShiftLimits.AffineExtractionSpec
