import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations

open Set

namespace YeChenII.LatTimeSpec

open DiskSpec (S)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient)
open LimitSpec (FreeUltrafilter freeFilter)
open RtTranslationsSpec (TwoTranslationLimits TranslationDirectionsIndependent ShortTranslationData)

/-- Lemma 9.3 in the paper's free-ultrafilter convention. The output uses
a single phase and a single family of charts and reduced times. -/
def shortTranslationTimes_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
    (U : FreeUltrafilter) {R : ℕ → ℝ} {Y : ℕ → ℂ → S} {p u : ℕ → ℕ}
    {A B ν : ℂ},
    TwoTranslationLimits (freeFilter U) hd f μ R Y p u A B ν →
    TranslationDirectionsIndependent A B →
    ShortTranslationData (freeFilter U) f μ

end YeChenII.LatTimeSpec
