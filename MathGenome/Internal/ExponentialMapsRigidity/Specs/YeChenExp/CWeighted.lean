import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHeightDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace Specs.YeChenExp.CWeighted

open CPuzzleDef CHeightDef

/-- Separated returns, Lemma 8.1. The last bound holds for every upper
bound on the heights at most one, in particular for their maximum. -/
def separated_returns_type : Prop :=
  ∀ p : ℝ, 1 < p → p < 2 →
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m a b : ℕ},
        PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
        a ≤ b → b ≤ q →
        (∀ i ∈ Finset.Icc a b, lagPoint c x q i ≠ 0) →
        (∀ i ∈ Finset.Icc a b, ∀ j ∈ Finset.Icc a b, i < j →
          PuzzleActive c Γ x q m i → PuzzleActive c Γ x q m j →
          (Geometry.green (lagPiece c Γ x q m i) 0 (Exp.a c (j - i))).toReal ≤ ε) →
        let u := fun i => (lagHeight c Γ x q m i).toReal
        (∑ i ∈ Finset.Icc a b, min (u i ^ p) 1) ≤ C ∧
        (∀ M : ℝ, (∀ i ∈ Finset.Icc a b, u i ≤ M) →
          (∑ i ∈ Finset.Icc a b, u i ^ p) ≤ C * max 1 (M ^ p)) ∧
        (∀ δ : ℝ, δ ≤ 1 → (∀ i ∈ Finset.Icc a b, u i ≤ δ) →
          (∑ i ∈ Finset.Icc a b, u i ^ 2) ≤ C * δ ^ (2 - p))

end Specs.YeChenExp.CWeighted
