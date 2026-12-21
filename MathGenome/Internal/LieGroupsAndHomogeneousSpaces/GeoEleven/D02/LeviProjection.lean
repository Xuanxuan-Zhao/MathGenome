import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviProjection
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.LeviDecomposition
import Mathlib.LinearAlgebra.Projection

universe u

namespace GeoEleven.D02.LeviProjection

open LieAlgebrasAndRepresentations

theorem exists_levi_subalgebra :
    Specs.GeoEleven.D02.LeviProjection.exists_levi_subalgebra_type.{u} := by
  intro L _ _ _
  have h : Specs.LieAlgebrasAndRepresentations.LeviDecomposition.leviDecompositionType.{0,u} :=
    LieAlgebrasAndRepresentations.LeviDecomposition.leviDecomposition
  obtain ⟨S, _, _, e, he⟩ := h ℝ L
  exact ⟨S, e, he⟩

theorem levi_projection :
    Specs.GeoEleven.D02.LeviProjection.levi_projection_type.{u} := by
  intro L _ _ _ S e he
  obtain ⟨q, hq, _, hqker⟩ := quotient_projection (LieAlgebra.radical ℝ L)
  let p : L →ₗ⁅ℝ⁆ S := e.symm.toLieHom.comp q
  have hp (x : S) : p (x : L) = x := by
    change e.symm (q (x : L)) = x
    rw [hq, ← he, LieEquiv.symm_apply_apply]
  have hk : p.ker = LieAlgebra.radical ℝ L := by
    rw [← hqker]
    ext x
    change e.symm (q x) = 0 ↔ q x = 0
    rw [← map_zero e.symm]
    exact (show Function.Injective (fun y => e.symm y) from e.symm.injective).eq_iff
  have hc := LinearMap.isCompl_of_proj (f := p.toLinearMap) hp
  change IsCompl S.toSubmodule p.ker.toSubmodule at hc
  rw [hk] at hc
  refine ⟨LieAlgebrasAndRepresentations.LeviDecomposition.semisimple_of_equiv e
    (quotient_semisimple ℝ L), hc, p, LieHom.ext hp, hk, ?_⟩
  intro x
  change e (e.symm (q x)) = _
  rw [LieEquiv.apply_symm_apply, hq]

end GeoEleven.D02.LeviProjection
