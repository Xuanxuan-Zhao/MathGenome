import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Basic.Real.Basic

noncomputable section
open Module
namespace IndexGeometry.TOP08
universe u v

/-- Positive inertia minus negative inertia of the diagonal quadratic form. -/
def signature {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) : ℤ :=
  (sigPos B.toQuadraticMap : ℤ) - sigNeg B.toQuadraticMap

def integralSignature {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) : ℤ :=
  signature (B.baseChange ℝ)

def rationalSignature {L : Type*} [AddCommGroup L] [Module ℚ L] (B : LinearMap.BilinForm ℚ L) : ℤ :=
  signature (B.baseChange ℝ)

def orthogonalSum {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm ℝ (V × W) :=
  B.compl₁₂ (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) + C.compl₁₂ (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)

namespace Expected
def signature_congr : Prop :=
  ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W) (e : V ≃ₗ[ℝ] W),
    (∀ x y, C (e x) (e y) = B x y) → signature B = signature C

def signature_orthogonalSum : Prop :=
  ∀ {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ W),
    signature (orthogonalSum B C) = signature B + signature C

def signature_neg : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V),
    signature (-B) = -signature B

def signature_lagrangian : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V), B.IsSymm → ∀ L : Submodule ℝ V,
    B.orthogonal L = L → signature B = 0

def signature_rank_zero : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V),
    finrank ℝ V = 0 → signature B = 0

end Expected
end IndexGeometry.TOP08
