import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations

namespace YeChenII.LatIndependentSpec

open DiskSpec (S)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient)
open LimitSpec (FreeUltrafilter freeFilter)
open RtTranslationsSpec (TwoTranslationLimits TranslationDirectionsIndependent)

/-- Proposition 9.1 in the standing free-ultrafilter convention of §2.1.
The two limiting translation vectors in a single family of charts are
linearly dependent over the reals. -/
def limitingTranslationsDependent_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient Set.univ}
    (U : FreeUltrafilter) {R : ℕ → ℝ} {Y : ℕ → ℂ → S} {p u : ℕ → ℕ}
    {A B ν : ℂ},
    TwoTranslationLimits (freeFilter U) hd f μ R Y p u A B ν →
    ¬ TranslationDirectionsIndependent A B

end YeChenII.LatIndependentSpec
