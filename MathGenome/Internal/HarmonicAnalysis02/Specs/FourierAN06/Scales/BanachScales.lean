import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.CutoffEquivalence
import Mathlib.Analysis.Normed.Module.Basic

open scoped ENNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier

/-- The finite locus is a complex subspace of the original ambient vector space and
is complete for the real-valued restriction of the indicated extended norm. -/
def IsDyadicBanach {X : Type*} [AddCommGroup X] [Module ℂ X] (N : X → ℝ≥0∞) : Prop :=
  ∃ S : Submodule ℂ X, (S : Set X) = {x | N x < ∞} ∧
    letI : Norm S := ⟨fun x => (N x.1).toReal⟩
    ∃ core : NormedSpace.Core ℂ S,
      letI : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
      CompleteSpace S

def inhomogeneousBesovBanachType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (a : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    IsDyadicBanach (inhomogeneousBesovNorm a s p q) ∧
    ∀ b : InhomogeneousResolution d,
      EquivalentDyadicNorms (inhomogeneousBesovNorm a s p q) (inhomogeneousBesovNorm b s p q)

def homogeneousBesovBanachType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (a : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    IsDyadicBanach (homogeneousBesovNorm a s p q) ∧
    ∀ b : HomogeneousResolution d,
      EquivalentDyadicNorms (homogeneousBesovNorm a s p q) (homogeneousBesovNorm b s p q)

def inhomogeneousTriebelLizorkinBanachType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (a : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q →
    IsDyadicBanach (inhomogeneousTriebelLizorkinNorm a s p q) ∧
    ∀ b : InhomogeneousResolution d,
      EquivalentDyadicNorms (inhomogeneousTriebelLizorkinNorm a s p q)
        (inhomogeneousTriebelLizorkinNorm b s p q)

def homogeneousTriebelLizorkinBanachType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (a : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q →
    IsDyadicBanach (homogeneousTriebelLizorkinNorm a s p q) ∧
    ∀ b : HomogeneousResolution d,
      EquivalentDyadicNorms (homogeneousTriebelLizorkinNorm a s p q)
        (homogeneousTriebelLizorkinNorm b s p q)

end Specs.FourierAN06.Scales
