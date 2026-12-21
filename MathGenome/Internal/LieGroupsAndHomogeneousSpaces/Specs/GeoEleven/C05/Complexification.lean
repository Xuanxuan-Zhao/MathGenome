import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.RealFormsConjugations

/-! The tensor-product complexification used in GEO-11, C05.05 and C05.06. -/

open scoped TensorProduct

universe u

namespace Specs.GeoEleven.C05.Complexification

def space_type := ∀ (L : Type u) [AddCommMonoid L] [Module ℝ L], Type u

/-- Extension of scalars from the reals to the complex numbers. -/
abbrev space (L : Type u) [AddCommMonoid L] [Module ℝ L] : Type u := ℂ ⊗[ℝ] L

def ofReal_type := ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], L →ₗ⁅ℝ⁆ space L

def conjugation_type :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L], space L →ₗ⁅ℝ⁆ space L

/-- The real Lie homomorphism into the complexification. -/
def ofReal (L : Type u) [LieRing L] [LieAlgebra ℝ L] : L →ₗ⁅ℝ⁆ space L where
  toLinearMap := TensorProduct.mk ℝ ℂ L 1
  map_lie' := by
    intro x y
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]

/-- Conjugation acts on the complex coefficient of the tensor product. -/
def conjugation (L : Type u) [LieRing L] [LieAlgebra ℝ L] : space L →ₗ⁅ℝ⁆ space L :=
  LieAlgebrasAndRepresentations.RealForms.coefficientConjugationMap L

def bracket_tmul_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L],
    ∀ (z w : ℂ) (x y : L), ⁅z ⊗ₜ[ℝ] x, w ⊗ₜ[ℝ] y⁆ = (z * w) ⊗ₜ[ℝ] ⁅x, y⁆

def ofReal_apply_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L],
    ∀ x : L, ofReal L x = (1 : ℂ) ⊗ₜ[ℝ] x

def conjugation_tmul_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L],
    ∀ (z : ℂ) (x : L), conjugation L (z ⊗ₜ[ℝ] x) = (starRingEnd ℂ z) ⊗ₜ[ℝ] x

def conjugation_smul_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L],
    ∀ (z : ℂ) (v : space L), conjugation L (z • v) = (starRingEnd ℂ z) • conjugation L v

def conjugation_involutive_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L],
    Function.Involutive (conjugation L)

end Specs.GeoEleven.C05.Complexification
