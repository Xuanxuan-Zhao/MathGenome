import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box
import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Expect

open scoped BigOperators Finset

namespace LocalUniformity.ConcatenationSpec

noncomputable section

/-- The difference multiset has one occurrence for every ordered pair of occurrences. -/
def multisetDifference {G : Type*} [Sub G] (S T : Multiset G) : Multiset G :=
  (S.product T).map fun z => z.1 - z.2

/-- The power bound for one duplication, including an empty list of other directions. -/
def duplicationStatement : Prop :=
  ∀ {G I : Type*} [Fintype G] [AddCommGroup G] [Fintype I] [Nonempty I]
    {a : ℕ} (K : I → Fin a → Multiset G) (H : I → Multiset G) (f : G → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ i j, K i j ≠ 0) → (∀ i, H i ≠ 0) →
    ∀ η : ℝ, 0 ≤ η →
    η ≤ 𝔼 i, (CubeSpec.groupBox (Fin.snoc (K i) (H i)) f).re →
    η ^ (2 ^ (2 * a + 1) : ℕ) ≤
      𝔼 p : I × I, (CubeSpec.groupBox
        (Fin.snoc (Fin.append (K p.1) (K p.2))
          (multisetDifference (H p.2) (H p.1))) f).re

/-- The direction labels and the pairs of copy indices are chosen outside the expectation.
A single dimension-dependent bound suffices for both list length and number of copies. -/
def concatenationStatement : Prop :=
  ∀ d : ℕ, 0 < d →
    ∃ bound power : ℕ, 0 < power ∧
      ∀ C : ℝ, 0 ≤ C → ∃ c : ℝ, 0 < c ∧
        ∀ {I : Type*} [Fintype I] [Nonempty I] (N : ℕ)
          (H : Fin d → I → Multiset ℤ) (f : ℤ →₀ ℂ),
          OneBoundedOnIntegers f → f.support ⊆ Finset.Icc (1 : ℤ) (N : ℤ) →
          (∀ j i, H j i ≠ 0) → (∀ j i x, x ∈ H j i → (|x| : ℝ) ≤ C * N) →
          ∀ δ : ℝ, 0 ≤ δ →
          δ * N ≤ 𝔼 i, (CubeSpec.integerBox (fun j => H j i) f).re →
          ∃ (k m : ℕ) (_ : 0 < k) (_ : k ≤ bound) (_ : m ≤ bound)
            (j : Fin k → Fin d) (α β : Fin k → Fin m),
            (∀ t, α t ≠ β t) ∧
            c * δ ^ power * N ≤ 𝔼 i : Fin m → I, (CubeSpec.integerBox
              (fun t => multisetDifference (H (j t) (i (α t))) (H (j t) (i (β t)))) f).re

end

end LocalUniformity.ConcatenationSpec
