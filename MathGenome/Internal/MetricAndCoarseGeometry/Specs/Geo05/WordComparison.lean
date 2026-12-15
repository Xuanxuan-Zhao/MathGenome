import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Words

namespace Specs.Geo05

/-- The identity compares the two word metrics with one uniform bilipschitz constant. -/
def WordDistComparison : Prop :=
  ∀ {G : Type*} [Group G] {S T : Set G},
    S.Finite → T.Finite →
    ∀ (hS : Subgroup.closure S = ⊤) (hT : Subgroup.closure T = ⊤),
      ∃ C : ℝ, 1 ≤ C ∧ ∀ g k : G,
        wordDist hS g k / C ≤ wordDist hT g k ∧
        wordDist hT g k ≤ C * wordDist hS g k

end Specs.Geo05
