import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_05

open ExpandedFA.Unbounded ExpandedFA.Semigroups

namespace FourVolumeAnalysis.AN09.RelativePerturbationSpec

/-- Proposition 4.8. Both conditions on B are tested only on the domain of A.
The source uses the first-linear inner product convention. -/
def generation : Prop :=
  ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (A B : Operator 𝕜 H H),
    (∃ T : C0Semigroup 𝕜 H, C0SemigroupSpec.generatorValue T = A ∧
      ∀ t, ‖T.operators t‖ ≤ 1) →
    ∀ (hAB : A.domain ≤ B.domain) (a c : ℝ), 0 ≤ a → a < 1 → 0 ≤ c →
    (∀ x : A.domain, RCLike.re (inner 𝕜 (x : H) (B ⟨x, hAB x.2⟩)) ≤ 0) →
    (∀ x : A.domain, ‖B ⟨x, hAB x.2⟩‖ ≤ a * ‖A x‖ + c * ‖(x : H)‖) →
    (A + B).domain = A.domain ∧
      ∃ S : C0Semigroup 𝕜 H, C0SemigroupSpec.generatorValue S = A + B ∧
        ∀ t, ‖S.operators t‖ ≤ 1

end FourVolumeAnalysis.AN09.RelativePerturbationSpec
