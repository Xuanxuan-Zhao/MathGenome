import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs

namespace OrdinaryV89.SexticSparse.Spec

/-- Appendix B's direct sparse-list estimate, uniform in both endpoint choices. -/
def sparseMeanSquare : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ 2 ≤ P₀ ∧
    ∀ (P : ℝ), P₀ ≤ P →
      ∀ {q J : ℕ} [NeZero q] (V : ℝ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ),
        TwistList V χ t → SparseTwistList P q J V →
        ∀ (left right : Bool) (c : ℕ → ℂ),
          (∀ p ∈ primeBand P left right, ‖c p‖ ≤ 1) →
          (∑ j, ‖bandAverage P left right c (χ j) (t j)‖ ^ 2) ≤
            C * Real.sqrt (Real.log P)

end OrdinaryV89.SexticSparse.Spec
