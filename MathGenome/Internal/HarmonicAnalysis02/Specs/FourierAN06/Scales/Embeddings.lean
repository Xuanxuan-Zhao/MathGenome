import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms

/-! The embedding clause of AN06-D04-08, with norm bounds of constant one. -/

open Specs.AN06.Fourier
open scoped ENNReal

namespace Specs.FourierAN06.Scales

def inhomogeneousEmbeddingBoundsType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q → ∀ T : Tempered.Distribution d,
      inhomogeneousTriebelLizorkinNorm r s p q T ≤ inhomogeneousBesovNorm r s p (min p q) T ∧
      inhomogeneousBesovNorm r s p (max p q) T ≤ inhomogeneousTriebelLizorkinNorm r s p q T

def homogeneousEmbeddingBoundsType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q → ∀ T : PolynomialQuotient d,
      homogeneousTriebelLizorkinNorm r s p q T ≤ homogeneousBesovNorm r s p (min p q) T ∧
      homogeneousBesovNorm r s p (max p q) T ≤ homogeneousTriebelLizorkinNorm r s p q T

def inhomogeneousEmbeddingsType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    [hp : Fact (1 ≤ p)] [Fact (p < ∞)] [hq : Fact (1 ≤ q)],
      letI : Fact (1 ≤ min p q) := ⟨le_min hp.out hq.out⟩
      letI : Fact (1 ≤ max p q) := ⟨hp.out.trans (le_max_left _ _)⟩
      InhomogeneousBesov r s p (min p q) ⊆ InhomogeneousTriebelLizorkin r s p q ∧
      InhomogeneousTriebelLizorkin r s p q ⊆ InhomogeneousBesov r s p (max p q)

def homogeneousEmbeddingsType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    [hp : Fact (1 ≤ p)] [Fact (p < ∞)] [hq : Fact (1 ≤ q)],
      letI : Fact (1 ≤ min p q) := ⟨le_min hp.out hq.out⟩
      letI : Fact (1 ≤ max p q) := ⟨hp.out.trans (le_max_left _ _)⟩
      HomogeneousBesov r s p (min p q) ⊆ HomogeneousTriebelLizorkin r s p q ∧
      HomogeneousTriebelLizorkin r s p q ⊆ HomogeneousBesov r s p (max p q)

end Specs.FourierAN06.Scales
