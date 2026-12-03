import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra

/-! The homogeneous ideal and quotient grading in the Milnor algebra. -/

namespace Specs.KTheoryFoundations.Milnor.Grading

open DirectSum
open scoped DirectSum

universe u

variable (F : Type u) [Field F]

/-- Tensor-algebra grading on the fixed homogeneous submodules. -/
abbrev tensorGrading : GradedAlgebra (tensorComponent F) :=
  TensorAlgebra.gradedAlgebra

/-- Projection to a homogeneous degree, viewed in the ambient tensor algebra. -/
abbrev tensorProjection (n : ℕ) : Tensor F →ₗ[ℤ] Tensor F :=
  letI := tensorGrading F
  GradedAlgebra.proj (tensorComponent F) n

/-- Products with a Steinberg relation in the middle and total degree (n). -/
def steinbergMultiples (n : ℕ) : Set (Tensor F) :=
  {x | ∃ (r s : ℕ) (a : SteinbergIndex F) (l t : Tensor F),
    r + 2 + s = n ∧ l ∈ tensorComponent F r ∧ t ∈ tensorComponent F s ∧
      x = l * steinbergGenerator a * t}

def steinbergMultiplesType := ∀ (F : Type u) [Field F], ℕ → Set (Tensor F)

def steinbergIdealHomogeneous : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (x : Tensor F),
    x ∈ steinbergIdeal F → tensorProjection F n x ∈ steinbergIdeal F

def memSteinbergDegreeIff : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (x : Tensor F),
    (x ∈ steinbergIdeal F ∧ x ∈ tensorComponent F n) ↔
      x ∈ AddSubgroup.closure (steinbergMultiples F n)

def steinbergIdealLowDegree : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ), n < 2 → ∀ (x : Tensor F),
    x ∈ steinbergIdeal F → x ∈ tensorComponent F n → x = 0

def componentIsInternal : Prop :=
  ∀ (F : Type u) [Field F], DirectSum.IsInternal (component F)

def existsGradingWithProjection : Prop :=
  ∀ (F : Type u) [Field F], ∃ g : GradedAlgebra (component F),
    letI := g
    ∀ (n : ℕ) (x : Tensor F),
      GradedAlgebra.proj (component F) n (quotient F x) =
        quotient F (tensorProjection F n x)

def mulQuotientDegree : Prop :=
  ∀ (F : Type u) [Field F] {r s : ℕ} (x : tensorComponent F r) (y : tensorComponent F s),
    (mul F r s (quotientDegree F r x) (quotientDegree F s y) : algebra F) =
      quotient F ((x : Tensor F) * (y : Tensor F))

end Specs.KTheoryFoundations.Milnor.Grading
