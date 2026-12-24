import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTestChoices

open Filter
open scoped ENNReal Topology
open D12Complex (SphereCoordinate)

namespace YeChenII.HiFirstVisitSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec
open LimitSpec MarkSpec HiActiveDefsSpec HiTwoDefsSpec HiTestsSpec

/-- The first visit to a good label precedes the first bad visit. Along the
common ultrafilter its label and the landing label of its critical orbit can
both be fixed. The critical orbit lands in the closed test disk and its
earlier positive iterates have clearance in the ordinary active units. -/
def firstEntryFirstVisit_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient Set.univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (σ aStar R : ℝ)
    (kStar : SphereCoordinate) (vStar : ℂ) (a δ lam : ℝ) (t : S → ℝ) (D : ℕ → ℕ),
    IsFirstEntrySetup f xStar H b σ aStar R →
    NormalizedJuliaField hd f μ → xStar ∈ juliaSet f →
    (∀ j, ratIterate f j xStar ∉ criticalSet Set.univ f.val) →
    coefficientLebesgueValue kStar μ xStar vStar → ‖vStar‖ = 1 →
    (firstEntryBad f xStar H u b).Nonempty →
    IsFirstEntryTestSizes f xStar H u b μ k phase aStar t →
    IsRetainedFirstEntryTest f xStar H u b μ k phase aStar t lam →
    IsFirstEntrySlack f xStar aStar a δ t →
    (∀ n, IsFirstEntryDepth f xStar H u b a n (D n)) →
    ∃ (p q : S) (L : ℕ → ℕ) (z : ℕ → ℂ) (ϖ : ℂ) (γ : ℝ),
      p ∈ firstEntryGood f xStar H u b ∧ q ∈ activeCriticalSet f xStar ∧
      Tendsto z (freeFilter u) (𝓝 ϖ) ∧ ‖ϖ‖ ≤ lam * t q ∧ 0 < γ ∧
      ∀ᶠ n in freeFilter u,
        let M := firstEntryCutoff f xStar H u b n (D n) lam t p
        1 ≤ L n ∧ (L n : WithTop ℕ) < badFirstVisit f xStar H u b a n ∧
        criticalCoordinateDistance p (ratIterate f (L n) xStar) ≤
          ENNReal.ofReal (δ * firstEntryUnit f xStar H u b n (D n) lam t R p) ∧
        (∀ j < L n, ∀ c ∈ firstEntryGood f xStar H u b,
          ENNReal.ofReal (δ * firstEntryUnit f xStar H u b n (D n) lam t R c) <
            criticalCoordinateDistance c (ratIterate f j xStar)) ∧
        1 ≤ M ∧ M < D n ∧
        firstEntryHit f xStar H (b n) lam t p = (M : WithTop ℕ) ∧
        A (k q) (phase q) q (maxLevelRadius f H (b n) q) (z n) = ratIterate f M p ∧
        ‖z n‖ ≤ lam * t q ∧
        ∀ j, 1 ≤ j → j < M → ∀ c ∈ activeCriticalSet f xStar,
          γ * maxLevelRadius f H (b n) c ≤ sphericalDist (ratIterate f j p) c

end YeChenII.HiFirstVisitSpec
