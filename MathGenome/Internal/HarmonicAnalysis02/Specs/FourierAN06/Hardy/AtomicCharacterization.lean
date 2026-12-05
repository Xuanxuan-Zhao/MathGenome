import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.RealHardyDefinitions

/-! Atomic characterization of the real Hardy spaces in Theorem 14.2. -/

noncomputable section

open scoped ENNReal NNReal

namespace Specs.FourierAN06.Hardy.AtomicCharacterization

open RealHardyDefinitions

/-- Both atom exponents characterize the same Hardy space, with quantitative
bounds on the infimum of the coefficient quasi-norms. -/
def HardyAtomicEquivalence : Prop :=
  ∀ (d : ℕ) (p : ℝ) (N : ℕ), Admissible d p N →
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (r : ℝ≥0∞), r = 2 ∨ r = ⊤ → ∀ f : Tempered d,
        (IsHardy p N f ↔
          ∃ (c : ℕ → ℂ) (a : ℕ → Euclidean d → ℂ),
            IsAtomicExpansion p r (cancellationOrder d p) c a f) ∧
        hardyENorm p N f ≤ (C₁ : ℝ≥0∞) * atomicENorm p r (cancellationOrder d p) f ∧
        atomicENorm p r (cancellationOrder d p) f ≤ (C₂ : ℝ≥0∞) * hardyENorm p N f

/-- All admissible orders define the same space with equivalent grand maximal
quasi-norms. -/
def AdmissibleOrdersEquivalent : Prop :=
  ∀ (d : ℕ) (p : ℝ) (N₁ N₂ : ℕ), Admissible d p N₁ → Admissible d p N₂ →
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧ ∀ f : Tempered d,
      (IsHardy p N₁ f ↔ IsHardy p N₂ f) ∧
      hardyENorm p N₁ f ≤ (C₁ : ℝ≥0∞) * hardyENorm p N₂ f ∧
      hardyENorm p N₂ f ≤ (C₂ : ℝ≥0∞) * hardyENorm p N₁ f

end Specs.FourierAN06.Hardy.AtomicCharacterization
