import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOnCircle

open D12Complex (SphereCoordinate)

namespace YeChenII.HiDoubleSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec
open LimitSpec MarkSpec HiTestsSpec

/-- The two retained-radius tests exclude bad active critical labels on the
common ultrafilter. The chart choices, test sizes, and visit depths are shared
by both tests. -/
def firstEntryNoBad_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient Set.univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (σ aStar R : ℝ)
    (kStar : SphereCoordinate) (vStar : ℂ) (a δ : ℝ) (t : S → ℝ) (D : ℕ → ℕ),
    IsFirstEntrySetup f xStar H b σ aStar R →
    NormalizedJuliaField hd f μ → xStar ∈ juliaSet f →
    (∀ j, ratIterate f j xStar ∉ criticalSet Set.univ f.val) →
    coefficientLebesgueValue kStar μ xStar vStar → ‖vStar‖ = 1 →
    IsFirstEntryTestSizes f xStar H u b μ k phase aStar t →
    IsFirstEntrySlack f xStar aStar a δ t →
    (∀ n, IsFirstEntryDepth f xStar H u b a n (D n)) →
    firstEntryBad f xStar H u b = ∅

end YeChenII.HiDoubleSpec
