import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRoots
import Mathlib.Algebra.Module.Submodule.Union
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRegular

/-! Regular elements for the restricted root decomposition. -/

namespace GeoEleven.D01.RestrictedRegular

open CartanData RestrictedRootDefs RestrictedRoots
open Specs.GeoEleven.D01.RestrictedRegular

universe u

theorem exists_regular : ExistsRegular.{u} := by
  intro L _ _ _ d a ha
  let : Finite (restrictedRoots L a) := (finite_restrictedRoots L d a ha).to_subtype
  obtain ⟨H, hH⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun χ : restrictedRoots L a => LinearMap.ker χ.val)
    (fun χ => LinearMap.ker_eq_top.not.mpr χ.property.1)
  exact ⟨H, fun χ hχ => hH ⟨χ, hχ⟩⟩

private theorem ker_ad_eq_zero_rootSpace {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (d : Data L) (a : Submodule ℝ L)
    (ha : isMaximalAbelian L d a) (H : a) (hH : isRegular L a H) :
    LinearMap.ker (LieAlgebra.ad ℝ L (H : L)) = rootSpace L a 0 := by
  classical
  let weightSpace := rootSpace L a
  let assemble := DirectSum.coeLinearMap weightSpace
  let T := LieAlgebra.ad ℝ L (H : L)
  let diagonal := DirectSum.lmap fun χ : a →ₗ[ℝ] ℝ =>
    χ H • (LinearMap.id : weightSpace χ →ₗ[ℝ] weightSpace χ)
  have assembled_diagonal : assemble.comp diagonal = T.comp assemble := by
    apply DirectSum.linearMap_ext
    intro χ
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, diagonal, assemble, DirectSum.lmap_lof,
      DirectSum.coeLinearMap_lof, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      Submodule.coe_smul]
    exact (mem_rootSpace.mp z.property H).symm
  have hAssemble : Function.Bijective assemble := rootSpace_directSum L d a ha
  apply le_antisymm
  · intro z hz
    obtain ⟨v, rfl⟩ := hAssemble.2 z
    have hDiag : diagonal v = 0 := by
      apply hAssemble.1
      simpa only [LinearMap.comp_apply, map_zero] using
        (LinearMap.congr_fun assembled_diagonal v).trans (LinearMap.mem_ker.mp hz)
    have hComponents (χ : a →ₗ[ℝ] ℝ) (hχ : χ ≠ 0) : v χ = 0 := by
      by_contra hv
      have hRoot : χ ∈ restrictedRoots L a := by
        refine ⟨hχ, ?_⟩
        intro hBot
        apply hv
        apply Subtype.ext
        exact (Submodule.mem_bot (R := ℝ)).mp (hBot ▸ (v χ).property)
      have hχv : χ H • v χ = 0 := by
        simpa only [diagonal, DirectSum.lmap_apply, LinearMap.smul_apply, LinearMap.id_coe,
          id_eq, DirectSum.zero_apply] using congrArg (fun w => w χ) hDiag
      exact hv ((smul_eq_zero.mp hχv).resolve_left (hH χ hRoot))
    have hSingle : v = DirectSum.of (fun χ => ↥(weightSpace χ)) 0 (v 0) := by
      apply DirectSum.ext
      intro χ
      by_cases hχ : χ = 0
      · subst χ
        exact (DirectSum.of_eq_same (β := fun ψ => ↥(weightSpace ψ)) 0 (v 0)).symm
      · rw [hComponents χ hχ, DirectSum.of_eq_of_ne _ _ _ hχ]
    change DirectSum.coeLinearMap weightSpace v ∈ rootSpace L a 0
    rw [hSingle, DirectSum.coeLinearMap_of]
    exact (v 0).property
  · intro z hz
    exact LinearMap.mem_ker.mpr (by simpa using mem_rootSpace.mp hz H)

theorem regular_centralizer : RegularCentralizer.{u} := by
  intro L _ _ _ d a ha H hH
  dsimp only
  rw [ker_ad_eq_zero_rootSpace d a ha H hH]
  exact ⟨rfl, zero_rootSpace L d a ha⟩

end GeoEleven.D01.RestrictedRegular
