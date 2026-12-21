import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CentralJointKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.QuotientLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.IrrepSeparates

open scoped ContDiff Manifold

namespace GeoEleven.D02

open AN06.Groups
open Specs.GeoEleven.D02.CentralJointKernel

/-- The joint kernel in the source of a compact connected central quotient
is exactly the subgroup by which we quotient. -/
theorem centralJointKernel : centralJointKernelProp := by
  intro E G _ _ _ _ _ _ _ _ _ _ hG A hClosed hCentral
  let := Subgroup.normal_of_le_center hCentral
  let : IsManifold 𝓘(ℝ, E) ∞ G := hG.1
  let : LieGroup 𝓘(ℝ, E) ∞ G := hG.2
  obtain ⟨hT2, hSecondCountable, _, B, _, _, _, cQ, _, mQ, _, lQ, _, _, _⟩ :=
    GeoEleven.exists_quotientLieExactSequence (E := E) A hClosed
  let := hT2
  let := hSecondCountable
  let := cQ
  let : CompactSpace (G ⧸ A) := inferInstance
  let : ConnectedSpace (G ⧸ A) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  have hQ : Specs.GeoEleven.LieGroups.RealLieGroupValue B (G ⧸ A) := ⟨mQ, lQ⟩
  ext g
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, MonoidHom.comp_apply]
  have hg : QuotientGroup.mk' A g = 1 ↔ g ∈ A := QuotientGroup.eq_one_iff g
  constructor
  · intro h
    by_contra hnot
    obtain ⟨d, ρ, hρ, hne⟩ := GeoEleven.D03.irrepSeparates hQ (mt hg.mp hnot)
    exact hne ((h d ⟨ρ, hρ⟩).trans ρ.toMonoidHom.map_one.symm)
  · intro h d ρ
    rw [hg.mpr h, map_one]

end GeoEleven.D02
