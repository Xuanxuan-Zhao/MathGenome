import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.RealAdo
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.AdoComplexReal
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace GeoEleven.D02.RealAdo

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Real Ado in matrix coordinates, with positive matrix size even for the zero algebra. -/
theorem realAdo : Specs.GeoEleven.D02.RealAdo.realAdoType.{u} := by
  intro L _ _ _
  obtain ⟨V, hVadd, hVmod, hVfin, ρ, hρ⟩ :=
    LieAlgebrasAndRepresentations.AdoComplexReal.realAdo L
  let _ := hVadd
  let _ := hVmod
  let _ := hVfin
  rcases subsingleton_or_nontrivial V with hV | hV
  · let _ : Subsingleton V := hV
    let _ : Subsingleton L := hρ.subsingleton
    refine ⟨1, Nat.zero_lt_succ 0, 0, ?_⟩
    intro x y _
    exact Subsingleton.elim x y
  · let _ : Nontrivial V := hV
    let e := (LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ V)).toLieEquiv
    exact ⟨Module.finrank ℝ V, Module.finrank_pos, e.toLieHom.comp ρ, e.injective.comp hρ⟩

end GeoEleven.D02.RealAdo
