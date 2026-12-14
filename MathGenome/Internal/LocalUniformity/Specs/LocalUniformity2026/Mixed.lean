import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMixedData

namespace LocalUniformity.MixedSpec

open InvSizeSpec InvRankDataSpec InvMixedDataSpec

/-- The mixed product of the same test as in the post-reduction correlation
has a large unweighted mean, with the empty difference at degree one. -/
def mixedProductStatement.{u,v} : Prop :=
  ∀ t C : ℕ, 1 ≤ t → ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A L N →
    ∀ (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} t),
      OneBoundedOnSegment N f → H ⊆ initialSegment N → Dense A C H.card N →
      φ.IsControlled A C →
      (∀ h ∈ H, ∃ B : Nilsequence.{u,v} (t - 1), B.IsControlled A C ∧
        LargeMean A C (finiteAverage (initialSegment N) fun n =>
          derivative N f h n * φ.eval h n * B.eval n)) →
      HasLargeMixedMean t φ.test A D N

end LocalUniformity.MixedSpec
