import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiOrbitAvoid
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Mark

open Set MeasureTheory
open D12Complex (SphereCoordinate)

namespace YeChenII.ActiveSpec

open DiskSpec (S sphericalDist sphericalArea)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet IsPeriodic)
open DegreeDefsSpec (criticalSet)
open CoefficientSpec (SphereCoefficient SphereCoefficientRegular)
open FieldsSpec (NormalizedJuliaField)
open MarkSpec (coefficientLebesgueValue)
open HiActiveDefsSpec (activeCriticalSet inactiveCriticalSet)

/-- The active critical set at a unit Lebesgue mark is nonempty, and one positive
distance bound separates the inactive critical points from the marked orbit and
from every orbit of an active critical point. -/
def activeCriticalOrbit_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (μ : SphereCoefficient univ),
    NormalizedJuliaField hd f μ → μ ≠ 0 →
    (¬ ∃ (U : Set S) (ν : SphereCoefficient U),
      U.Nonempty ∧ SphereCoefficientRegular ν ∧
        (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)) →
    ∀ (x : S), x ∈ juliaSet f →
      (∀ n : ℕ, ratIterate f n x ∉ criticalSet univ f.val ∧
        ¬ IsPeriodic f (ratIterate f n x)) →
      ∀ (c : SphereCoordinate) (a : ℂ), coefficientLebesgueValue c μ x a → ‖a‖ = 1 →
      (activeCriticalSet f x).Nonempty ∧
        ∃ δ : ℝ, 0 < δ ∧
          (∀ n q, q ∈ inactiveCriticalSet f x → δ ≤ sphericalDist (ratIterate f n x) q) ∧
          (∀ p ∈ activeCriticalSet f x, ∀ n q, q ∈ inactiveCriticalSet f x →
            δ ≤ sphericalDist (ratIterate f n p) q)

end YeChenII.ActiveSpec
