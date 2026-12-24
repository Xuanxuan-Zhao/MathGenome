import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

open Set MeasureTheory

namespace YeChenII.IndRegularSpec

open DiskSpec (S sphericalArea)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient SphereCoefficientRegular)
open FieldsSpec (NormalizedJuliaField)

/-- A nonzero normalized invariant Julia field has a regular representative
on a nonempty open subset of the physical sphere. -/
def regularJuliaField_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ),
    NormalizedJuliaField hd f μ → μ ≠ 0 →
    ∃ (U : Set S) (ν : SphereCoefficient U),
      U.Nonempty ∧ SphereCoefficientRegular ν ∧
        (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)

end YeChenII.IndRegularSpec
