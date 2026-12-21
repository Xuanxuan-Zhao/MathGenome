import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AdjointTheorem

namespace GeoEleven

open Specs.GeoEleven.AdjointTheorem

/-- Homomorphism uniqueness and the connected adjoint kernel (C02.03). -/
theorem adjointTheorem.{u, v, w, z} : adjointTheoremType.{u, v, w, z} := by
  refine ⟨adjoint_exp, hom_eq_of_differential_eq, ?_⟩
  intro E G _ _ _ _ _ _ _ _ _ _ _ g
  rw [← AdKernel.adjoint_ker (E := E) (G := G), MonoidHom.mem_ker]
  constructor
  · intro hg
    exact Units.ext hg
  · intro hg
    exact congrArg Units.val hg

end GeoEleven
