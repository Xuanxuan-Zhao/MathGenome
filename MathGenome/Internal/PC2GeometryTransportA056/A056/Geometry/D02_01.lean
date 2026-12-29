import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBanMazur
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Pointwise
universe u
namespace A056.Geometry

abbrev D02_01.affineBodyDistance {n : ℕ} (K L : Set (E n)) :=
  A056.Geometry.affineBodyDistance K L

open private transport from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBanMazur

variable {n : ℕ}

private theorem mapCenter (A : E n ≃ᵃ[ℝ] E n) {K : Set (E n)} {x : E n}
    (hx : x ∈ interior K) : A x ∈ interior (A '' K) := by
  have sub : A.symm ⁻¹' interior K ⊆ A '' K :=
    fun z hz => ⟨A.symm z, interior_subset hz, A.apply_symm_apply z⟩
  apply interior_maximal sub (isOpen_interior.preimage A.symm.continuous_of_finiteDimensional)
  simpa using hx

private theorem centered_image (K : Set (E n)) (x : E n) (A : E n ≃ᵃ[ℝ] E n) :
    centeredSet (A '' K) (A x) = A.linear '' centeredSet K x := by
  have h (z : E n) : A.linear (z - x) = A z - A x :=
    A.toAffineMap.linear_apply_vsub z x
  simp only [centeredSet, Set.image_image, h]

private theorem mapFactors (K L : Set (E n)) (A B : E n ≃ᵃ[ℝ] E n) :
    affineFactors K L ⊆ affineFactors (A '' K) (B '' L) := by
  rintro a ⟨ha, x, hx, y, hy, h⟩
  refine ⟨ha, A x, mapCenter A hx, B y, mapCenter B hy, ?_⟩
  rw [centered_image, centered_image]
  exact transport _ _ A.linear B.linear a h

theorem affineBodyDistance_coordinates : D02_01Spec.coordinates := by
  intro n K L A B
  apply congrArg sInf
  refine Set.Subset.antisymm ?_ (mapFactors K L A B)
  simpa [Set.image_image] using mapFactors (A '' K) (B '' L) A.symm B.symm

theorem D02_01 : D02_01Spec.result.{u} :=
  ⟨gauge_body, gauge_norm_iff, gauge_dual, realize_norm, linearBodyDistance_eq,
    linearBodyDistance_coordinates, affineBodyDistance_coordinates, linearBodyDistance_comm,
    linearBodyDistance_attained, linearBodyDistance_triangle⟩

end A056.Geometry

