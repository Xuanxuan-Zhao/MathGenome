import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map

noncomputable section
namespace IndexGeometry.GEO12.BottChiralBlock
open scoped TensorProduct
open LinearMap

namespace Spec

variable {E E' F F' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']

/-- Even to odd part of the graded sum, with odd summands ordered -+, +-. -/
private def referenceChiral (A : E →ₗ[ℂ] E') (P : E' →ₗ[ℂ] E) (B : F →ₗ[ℂ] F') (Q : F' →ₗ[ℂ] F) :
    ((E ⊗[ℂ] F) × (E' ⊗[ℂ] F')) →ₗ[ℂ] ((E' ⊗[ℂ] F) × (E ⊗[ℂ] F')) :=
  ((TensorProduct.map A (LinearMap.id : F →ₗ[ℂ] F)).coprod (-(TensorProduct.map (LinearMap.id : E' →ₗ[ℂ] E') Q))).prod
    ((TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) B).coprod (TensorProduct.map P (LinearMap.id : F' →ₗ[ℂ] F')))

def chiralType := ∀ {E E' F F' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F'],
  (E →ₗ[ℂ] E') → (E' →ₗ[ℂ] E) → (F →ₗ[ℂ] F') → (F' →ₗ[ℂ] F) →
  (((E ⊗[ℂ] F) × (E' ⊗[ℂ] F')) →ₗ[ℂ] ((E' ⊗[ℂ] F) × (E ⊗[ℂ] F')))
def chiralValue : chiralType := @referenceChiral

/-- Core uses the conjugate-linear first slot convention. For a metric linear
in its first slot one takes the form with arguments reversed. -/
def chiral_bijective : Prop :=
  ∀ {E E' F F' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
    (h : InnerProductSpace.Core ℂ E) (k : InnerProductSpace.Core ℂ E')
    (s : InnerProductSpace.Core ℂ F) (t : InnerProductSpace.Core ℂ F')
    (A : E →ₗ[ℂ] E') (P : E' →ₗ[ℂ] E) (B : F →ₗ[ℂ] F') (Q : F' →ₗ[ℂ] F),
    (∀ x y, k.inner (A x) y = h.inner x (P y)) →
    (∀ x y, t.inner (B x) y = s.inner x (Q y)) →
    (Function.Bijective A ∨ Function.Bijective B) →
    Function.Bijective (referenceChiral A P B Q)
end Spec
end IndexGeometry.GEO12.BottChiralBlock
