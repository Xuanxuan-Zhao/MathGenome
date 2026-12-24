import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coefficient
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

open MeasureTheory Filter

noncomputable section

namespace YeChenII.FieldsSpec

open DiskSpec (sphericalArea)
open CoefficientSpec (SphereCoefficient sphereCoefficientInvariant CoefficientNormalized)
open RatdefsSpec (Rat)
open DynSpec (fatouSet)

/-- The domain of a Julia field is the whole sphere. -/
abbrev JuliaField_type := ∀ {d : ℕ}, 2 ≤ d → Rat d → SphereCoefficient Set.univ → Prop

/-- An essentially bounded invariant Beltrami class vanishing almost everywhere on
the Fatou set. Nonzero fields are classes unequal to zero in `SphereCoefficient`. -/
def JuliaField : JuliaField_type := fun _ f ν =>
  (∃ M : ℝ, ∀ᵐ z ∂sphericalArea, ‖ν z‖ ≤ M) ∧
    sphereCoefficientInvariant f.val ν ∧
    (∀ᵐ z ∂sphericalArea.restrict (fatouSet f), ν z = 0)

/-- A Julia field whose modulus is zero or one almost everywhere. -/
def NormalizedJuliaField : JuliaField_type := fun hd f ν =>
  JuliaField hd f ν ∧ CoefficientNormalized ν

def juliaField_zero_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d), JuliaField hd f 0

def normalizedJuliaField_zero_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d), NormalizedJuliaField hd f 0

/-- The normalization condition supplies the essential bound one. -/
def normalizedJuliaField_iff_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (ν : SphereCoefficient Set.univ),
    NormalizedJuliaField hd f ν ↔
      CoefficientNormalized ν ∧ sphereCoefficientInvariant f.val ν ∧
        (∀ᵐ z ∂sphericalArea.restrict (fatouSet f), ν z = 0)

end YeChenII.FieldsSpec
