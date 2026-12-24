import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiActiveScales
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndAccess
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrAngular

open Set Filter MeasureTheory
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.HiActiveReturnSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec
open MarkSpec HiTwoDefsSpec HiActiveDefsSpec LimitSpec AngularSpec IndAccessSpec

/-- At the image of each active critical point there are angular limits at every
shrinking scale, and hence ordinary subsequences giving regular patches in
every disk about zero. The closure of the positive orbit meets the active set. -/
def hi_active_return_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ)
    (xStar : S) (kStar : SphereCoordinate) (vStar : ℂ) (H : Fin 2 → Set S),
    NormalizedJuliaField hd f μ → μ ≠ 0 →
    (¬ ∃ (U : Set S) (ν : SphereCoefficient U), U.Nonempty ∧
      SphereCoefficientRegular ν ∧
      (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)) →
    xStar ∈ juliaSet f →
    coefficientLebesgueValue kStar μ xStar vStar → ‖vStar‖ = 1 →
    (∀ j, ratIterate f j xStar ∉ criticalSet univ f.val ∧
      ¬ IsPeriodic f (ratIterate f j xStar)) →
    IsTwoLevelSystem f xStar H →
    ∀ p ∈ activeCriticalSet f xStar,
      (∀ (L : FreeUltrafilter) (k : SphereCoordinate) (u : UnitPhase) (t : ℕ → ℝ),
        f.val p ∈ (sphereCoordinate k).source →
        (∀ᶠ n in freeFilter L, 0 < t n) → Tendsto t (freeFilter L) (𝓝 0) →
        AngularSingularity (freeFilter L) (fun _ => univ)
          (fun n => planeSphereBeltramiPull (A k u (f.val p) (t n)) μ) 0) ∧
      HasPatchesAtEveryScale μ (f.val p) ∧
      ∃ q ∈ activeCriticalSet f xStar, q ∈ closure (range (fun n => ratIterate f (n + 1) p))

end YeChenII.HiActiveReturnSpec
