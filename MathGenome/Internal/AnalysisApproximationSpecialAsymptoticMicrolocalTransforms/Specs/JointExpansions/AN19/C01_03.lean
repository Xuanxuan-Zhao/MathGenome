import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SummationTail

open scoped ContDiff
namespace JointExpansions.AN19.Expected

def asymptoticSummation : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : ℕ → Sym n},
    (∀ j : ℕ, IsSymbol U (m - j) (a j)) →
    ∃ b : Sym n, IsSymbol U m b ∧
      (∀ N : ℕ, 0 < N → IsSymbol U (m - N) (b - ∑ j ∈ Finset.range N, a j)) ∧
      ∀ z, (∀ j, a j z = 0) → b z = 0

def asymptoticUniqueness : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : ℕ → Sym n} {b c : Sym n},
    (∀ N : ℕ, 0 < N → IsSymbol U (m - N) (b - ∑ j ∈ Finset.range N, a j)) →
    (∀ N : ℕ, 0 < N → IsSymbol U (m - N) (c - ∑ j ∈ Finset.range N, a j)) →
    Smoothing U (b - c)

def homogeneousRealization : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : ℕ → Sym n},
    IsOpen U →
    (∀ j : ℕ, HomogeneousOn U (m - j) (a j) ∧
      ContDiffOn ℝ ∞ (a j) (U ×ˢ {ξ | ξ ≠ 0})) →
    ∃ b : Sym n, (∃ χ, ClassicalExpansion U m b χ a) ∧
      (∀ χ, SymbolCutoff χ → ClassicalExpansion U m b χ a) ∧
      ∀ z, (∀ j, a j z = 0) → b z = 0

end JointExpansions.AN19.Expected
