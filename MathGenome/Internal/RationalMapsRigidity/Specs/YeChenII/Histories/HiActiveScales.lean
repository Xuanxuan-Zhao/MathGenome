import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndAll
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrGlue

open Filter
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.HiActiveScalesSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec MarkSpec
open HiActiveDefsSpec HiTwoDefsSpec TrDefWitnessSpec LimitSpec

/-- At active critical points, one weak-witness bound works at all sufficiently
small positive scales. Each such point has degree two, and every shrinking
sequence has a locally (L^1) constant unit limit along the chosen free ultrafilter. -/
def hi_active_scales_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient Set.univ)
    (xStar : S) (kStar : SphereCoordinate) (vStar : ℂ) (H : Fin 2 → Set S),
    NormalizedJuliaField hd f μ → μ ≠ 0 →
    (¬ ∃ (U : Set S) (ν : SphereCoefficient U), U.Nonempty ∧
      SphereCoefficientRegular ν ∧
      (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)) →
    xStar ∈ juliaSet f →
    coefficientLebesgueValue kStar μ xStar vStar → ‖vStar‖ = 1 →
    (∀ j, ratIterate f j xStar ∉ criticalSet Set.univ f.val ∧
      ¬ IsPeriodic f (ratIterate f j xStar)) →
    IsTwoLevelSystem f xStar H →
    (∃ B ε : ℝ, 8 ≤ B ∧ 0 < ε ∧
      ∀ p ∈ activeCriticalSet f xStar, ∀ s : ℝ, 0 < s → s < ε →
        ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p s B L I) ∧
    ∀ p ∈ activeCriticalSet f xStar, localDegree f.val p = 2 ∧
      ∀ (u : FreeUltrafilter) (k : SphereCoordinate) (v : UnitPhase) (s : ℕ → ℝ),
        p ∈ (sphereCoordinate k).source →
        (∀ᶠ n in freeFilter u, 0 < s n) →
        Tendsto s (freeFilter u) (𝓝 0) →
        ∃ ω : UnitPhase,
          CoefficientTendstoLocallyL1 (freeFilter u) (fun _ => Set.univ)
            (fun n => planeSphereBeltramiPull (A k v p (s n)) μ) Set.univ
            (fun _ => (ω : ℂ))

end YeChenII.HiActiveScalesSpec
