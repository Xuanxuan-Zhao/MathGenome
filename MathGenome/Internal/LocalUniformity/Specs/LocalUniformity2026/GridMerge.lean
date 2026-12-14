import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LocalUniformity.GridMergeSpec

universe u v

/-- The logarithmic coefficients in the normalized variable, including degree zero. -/
def ErrorBound {N : NilpotentLieGroup.{u,v}} (k : ℕ) {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (I : ShortInterval) (B : ℝ)
    (E : ℝ → N.G) : Prop :=
  ∃ a : Fin (k + 1) → N.Algebra,
    (∀ j i, |b.repr (a j) i| ≤ B) ∧
    ∀ t : ℝ, N.log (E (I.v + I.length * t)) =
      ∑ j : Fin (k + 1), t ^ (j : ℕ) • a j

def mergeStatement : Prop :=
  ∀ k d : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ C : ℝ, C₀ ≤ C →
    ∀ {N : NilpotentLieGroup.{u,v}} (X : FilteredNilmanifold N k)
      (Λ : Subgroup N.G) (b : Module.Basis (Fin d) ℝ N.Algebra)
      (H B T : ℝ) (I : ShortInterval) (S : Finset ℕ)
      (f g : ℝ → N.G) (E γ : ℕ → ℝ → N.G),
      GridDSpec.ControlledModel X Λ b H → 0 ≤ B → 0 < T → 0 < I.length →
      X.IsAdapted f → X.IsAdapted g →
      (∀ s ∈ S, GridDSpec.PrimeInBand T s ∧ X.IsAdapted (E s) ∧
        ErrorBound k b I B (E s) ∧ X.OnGrid (s : ℝ) Λ (γ s) ∧
        ∀ t, f t = E s t * g t * γ s t) →
      let R := H * max 1 B
      ((R ^ C < (S.card : ℝ) ∧ R ^ C * T ^ 2 ≤ I.length) ∨
        (B = 0 ∧ 2 ≤ S.card)) →
      ∃ s ∈ S, X.OnGrid 1 Λ (γ s)

end LocalUniformity.GridMergeSpec
