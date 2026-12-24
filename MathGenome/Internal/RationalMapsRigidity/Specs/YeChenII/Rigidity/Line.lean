import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattes

open Set MeasureTheory Filter

noncomputable section

namespace YeChenII.LineSpec

open ClLattesSpec (FlexibleLattes)
open CoefficientSpec (SphereCoefficient sphereBeltramiPull)
open DiskSpec (S sphericalArea)
open DynSpec (juliaSet)
open FieldsSpec (JuliaField)
open RatdefsSpec (Rat)

/-- A measurable direction modulo π on a positive-area subset of the Julia set.
The coefficient is expressed in the shared finite chart, extended by zero, and
satisfies the Beltrami pullback equation almost everywhere. -/
def HasInvariantJuliaLineField {d : ℕ} (f : Rat d) : Prop :=
  ∃ (A : Set S) (θ : S → ℝ), MeasurableSet A ∧ Measurable θ ∧
    A ⊆ juliaSet f ∧ 0 < sphericalArea A ∧
    let μ := A.indicator (fun z => (Circle.exp (2 * θ z) : ℂ))
    sphereBeltramiPull f.val μ =ᵐ[sphericalArea] μ

def hasInvariantJuliaLineField_iff_nonzero_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d),
    HasInvariantJuliaLineField f ↔
      ∃ v : SphereCoefficient univ, JuliaField hd f v ∧ v ≠ 0

def hasInvariantJuliaLineField_iff_flexibleLattes_type : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f : Rat d),
    HasInvariantJuliaLineField f ↔ FlexibleLattes f

end YeChenII.LineSpec
