import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.CompactInner
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveExistence
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven

open Specs.GeoEleven.ReductiveExistence

/-- A compact subgroup has an adjoint-invariant complement to its Lie algebra. -/
theorem compactSubgroup_reductivePresentation : compactSubgroup_reductivePresentationType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hCompact
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  let : CompactSpace H := isCompact_iff_compactSpace.mp hCompact
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  have hClosed : IsClosed (H : Set G) := hCompact.isClosed
  -- Work in the same fixed identity-tangent coordinates as the adjoint homomorphism.
  let ρ : H →* (E ≃ₗ[ℝ] E) :=
    ContinuousLinearEquiv.toLinearEquivMonoidHom.comp
      ((ContinuousLinearEquiv.unitsEquiv ℝ E).toMonoidHom.comp
        ((adjoint (E := E)).comp H.subtype))
  have ρ_apply (h : H) (x : E) : ρ h x = adjointLinear (E := E) (h : G) x := rfl
  have hAction : Continuous (fun p : H × E => ρ p.1 p.2) := by
    simp only [ρ_apply]
    exact (contMDiff_adjointLinear (E := E) (G := G)).continuous.comp
      (continuous_subtype_val.comp continuous_fst) |>.clm_apply continuous_snd
  let coord := (Module.finBasis ℝ E).equivFun
  let b : LinearMap.BilinForm ℝ E :=
    (dotProductBilin ℝ ℝ).compl₁₂ coord.toLinearMap coord.toLinearMap
  have hbSymm : b.IsSymm := ⟨fun x y => dotProduct_comm (coord x) (coord y)⟩
  have hbPos (x : E) (hx : x ≠ 0) : 0 < b x x := by
    change 0 < dotProduct (coord x) (coord x)
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (coord x i)
    · exact fun h =>
        hx (coord.injective ((dotProduct_self_eq_zero.mp h.symm).trans (map_zero coord).symm))
  obtain ⟨B, _, hSymm, hPos, hInv⟩ :=
    C06.CompactInner.exists_invariant_inner_product ρ hAction b hbSymm hbPos
  let L : Submodule ℝ E := subgroupLieSubmodule (E := E) H
  have hCompl : IsCompl L (B.orthogonal L) := by
    apply (B.isCompl_orthogonal_iff_disjoint hSymm.isRefl).mpr
    apply Submodule.disjoint_def.mpr
    intro x hx hOrth
    by_contra hne
    exact (hPos x hne).ne' ((LinearMap.BilinForm.mem_orthogonal_iff.mp hOrth) x hx)
  refine ⟨⟨hClosed, B.orthogonal L, hCompl, ?_⟩⟩
  intro h x hx
  change ρ h (show E from x) ∈ B.orthogonal L
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  have hyInv : ρ h⁻¹ y ∈ L := by
    exact subgroupLieSubmodule_adjoint_mem (E := E) H hClosed h⁻¹ y hy
  have hyBack : ρ h (ρ h⁻¹ y) = y := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    B y (ρ h x) = B (ρ h (ρ h⁻¹ y)) (ρ h x) := by rw [hyBack]
    _ = B (ρ h⁻¹ y) x := hInv h _ x
    _ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff (B := B) (N := L) |>.mp hx) _ hyInv

end GeoEleven
