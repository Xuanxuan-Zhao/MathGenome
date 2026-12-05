import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open Module TensorProduct

namespace Top03.Products

variable (k : Type*) [Field k]
variable (E F : Type*) [AddCommGroup E] [AddCommGroup F] [Module k E] [Module k F]

private theorem dualDistrib_bijective_left [FiniteDimensional k E] :
    Function.Bijective (TensorProduct.dualDistrib k E F) := by
  let equiv := (dualTensorHomEquiv k E (Dual k F)).trans
    (TensorProduct.lift.equiv (RingHom.id k) E F k)
  have h : equiv.toLinearMap = TensorProduct.dualDistrib k E F := by
    apply TensorProduct.ext'
    intro φ ψ
    apply TensorProduct.ext'
    intro x y
    change TensorProduct.lift.equiv (RingHom.id k) E F k
        (dualTensorHomEquiv k E (Dual k F) (φ ⊗ₜ[k] ψ)) (x ⊗ₜ[k] y) = _
    simp
  rw [← h]
  exact equiv.bijective

/-- Tensoring full duals gives the dual of the tensor product when either factor
is finite-dimensional. -/
theorem dualDistrib_bijective (h : FiniteDimensional k E ∨ FiniteDimensional k F) :
    Function.Bijective (TensorProduct.dualDistrib k E F) := by
  rcases h with hE | hF
  · let _ : FiniteDimensional k E := hE
    exact dualDistrib_bijective_left k E F
  · let _ : FiniteDimensional k F := hF
    let swap := TensorProduct.comm k (Dual k E) (Dual k F)
    let swappedEquiv := LinearEquiv.ofBijective (TensorProduct.dualDistrib k F E)
      (dualDistrib_bijective_left k F E)
    let equiv := swap.trans (swappedEquiv.trans (TensorProduct.comm k E F).dualMap)
    have h : equiv.toLinearMap = TensorProduct.dualDistrib k E F := by
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro z
      change TensorProduct.dualDistrib k F E (swap φ) (TensorProduct.comm k E F z) = _
      simpa only [swap, TensorProduct.comm_comm] using
        (TensorProduct.dualDistrib_apply_comm (R := k) (M := E) (N := F) (swap φ) z)
    rw [← h]
    exact equiv.bijective

/-- Evaluation of the comparison on elementary tensors. -/
theorem dualDistrib_tmul (φ : Dual k E) (ψ : Dual k F) (x : E) (y : F) :
    TensorProduct.dualDistrib k E F (φ ⊗ₜ[k] ψ) (x ⊗ₜ[k] y) = φ x * ψ y :=
  TensorProduct.dualDistrib_apply φ ψ x y

variable (E' F' : Type*) [AddCommGroup E'] [AddCommGroup F'] [Module k E'] [Module k F']

/-- The comparison is contravariantly natural in both factors. -/
theorem dualDistrib_natural (a : E →ₗ[k] E') (b : F →ₗ[k] F') :
    (TensorProduct.map a b).dualMap.comp (TensorProduct.dualDistrib k E' F') =
      (TensorProduct.dualDistrib k E F).comp (TensorProduct.map a.dualMap b.dualMap) := by
  apply TensorProduct.ext'
  intro φ ψ
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, TensorProduct.map_tmul,
    TensorProduct.dualDistrib_apply]

end Top03.Products
