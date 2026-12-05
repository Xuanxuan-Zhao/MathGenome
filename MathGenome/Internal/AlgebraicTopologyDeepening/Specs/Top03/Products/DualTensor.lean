import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open TensorProduct

namespace Top03Specs.Products

/-- The canonical linear map from the tensor of the full duals is an isomorphism
when either factor is finite-dimensional. -/
def dualDistribBijective : Prop :=
  ∀ (k : Type*) [Field k]
    (E F : Type*) [AddCommGroup E] [AddCommGroup F] [Module k E] [Module k F],
    (FiniteDimensional k E ∨ FiniteDimensional k F) →
      Function.Bijective (TensorProduct.dualDistrib k E F)

/-- Evaluation of the canonical map on elementary tensors. -/
def dualDistribTmul : Prop :=
  ∀ (k : Type*) [Field k]
    (E F : Type*) [AddCommGroup E] [AddCommGroup F] [Module k E] [Module k F]
    (φ : Module.Dual k E) (μ : Module.Dual k F) (e : E) (f : F),
    TensorProduct.dualDistrib k E F (φ ⊗ₜ[k] μ) (e ⊗ₜ[k] f) = φ e * μ f

/-- The comparison commutes with precomposition along linear maps in both factors. -/
def dualDistribNatural : Prop :=
  ∀ (k : Type*) [Field k]
    (E F : Type*) [AddCommGroup E] [AddCommGroup F] [Module k E] [Module k F]
    (E' F' : Type*) [AddCommGroup E'] [AddCommGroup F'] [Module k E'] [Module k F']
    (a : E →ₗ[k] E') (b : F →ₗ[k] F'),
    (TensorProduct.map a b).dualMap.comp (TensorProduct.dualDistrib k E' F') =
      (TensorProduct.dualDistrib k E F).comp (TensorProduct.map a.dualMap b.dualMap)

end Top03Specs.Products
