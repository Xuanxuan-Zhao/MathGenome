import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Angular

open Filter Set
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.TrWitnessSpec

open DiskSpec DegreeDefsSpec RatdefsSpec FieldsSpec LimitSpec
open MarkSpec AngularSpec TrDefWitnessSpec

/-- A common weak-witness constant gives a regular patch of uniform radius
and forces the critical center to have local degree two. -/
def weakWitnessRegularLimit_type : Prop :=
  ∀ B : ℝ, 8 ≤ B → ∃ θ : ℝ, 0 < θ ∧
    ∀ {d : ℕ} {hd : 2 ≤ d} (f : Rat d) (μ : CoefficientSpec.SphereCoefficient univ),
      NormalizedJuliaField hd f μ →
      ∀ (u : FreeUltrafilter) (xStar p : S) (s : ℕ → ℝ)
        (cStar c : SphereCoordinate) (v : UnitPhase) (a : ℂ),
        coefficientLebesgueValue cStar μ xStar a → ‖a‖ = 1 →
        p ∈ (sphereCoordinate c).source →
        Tendsto s (freeFilter u) (nhds 0) →
        (∀ᶠ n in freeFilter u, ∃ (L : ℕ) (I : S → S), WeakWitness f xStar p (s n) B L I) →
        localDegree f.val p = 2 ∧
          NormalizedRegularLimit (freeFilter u) c v p s μ θ

end YeChenII.TrWitnessSpec
