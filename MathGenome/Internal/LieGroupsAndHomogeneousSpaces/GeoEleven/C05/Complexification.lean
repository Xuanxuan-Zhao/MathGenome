import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.Complexification
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RealFormsConjugations

open scoped TensorProduct

universe u

namespace GeoEleven

/-- The complexification carries the canonical scalar-extension Lie bracket. -/
abbrev Complexification (L : Type u) [AddCommMonoid L] [Module ℝ L] : Type u :=
  Specs.GeoEleven.C05.Complexification.space L

namespace Complexification

open LieAlgebrasAndRepresentations.RealForms

variable (L : Type u) [LieRing L] [LieAlgebra ℝ L]

/-- The natural real Lie homomorphism sending `x` to `1 ⊗ₜ x`. -/
def ofReal : L →ₗ⁅ℝ⁆ Complexification L :=
  Specs.GeoEleven.C05.Complexification.ofReal L

/-- Coefficient conjugation as a real Lie homomorphism. -/
def conjugation : Complexification L →ₗ⁅ℝ⁆ Complexification L :=
  coefficientConjugationMap L

@[simp] theorem bracket_tmul (z w : ℂ) (x y : L) :
    ⁅z ⊗ₜ[ℝ] x, w ⊗ₜ[ℝ] y⁆ = (z * w) ⊗ₜ[ℝ] ⁅x, y⁆ :=
  LieAlgebra.ExtendScalars.bracket_tmul ℝ ℂ L L z w x y

@[simp] theorem ofReal_apply (x : L) : ofReal L x = (1 : ℂ) ⊗ₜ[ℝ] x :=
  rfl

@[simp] theorem conjugation_tmul (z : ℂ) (x : L) :
    conjugation L (z ⊗ₜ[ℝ] x) = (starRingEnd ℂ z) ⊗ₜ[ℝ] x :=
  coefficientConjugationMap_tmul L z x

theorem conjugation_smul (z : ℂ) (v : Complexification L) :
    conjugation L (z • v) = (starRingEnd ℂ z) • conjugation L v :=
  coefficient_antilinear L z v

theorem conjugation_involutive : Function.Involutive (conjugation L) :=
  coefficient_involutive L

end Complexification
end GeoEleven
