import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UnitaryRepresentationData
import Mathlib.Topology.Algebra.Group.Quotient

namespace Specs.GeoEleven.D02.CentralJointKernel

open AN06.Groups

/-- The kernels of the irreducible unitary representations of the quotient,
written in orthonormal coordinates and pulled back to the original group,
intersect in the closed central subgroup. -/
def centralJointKernelProp : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G] [ConnectedSpace G],
    LieGroups.RealLieGroupValue E G →
    ∀ (A : Subgroup G), IsClosed (A : Set G) →
      ∀ hA : A ≤ Subgroup.center G,
        letI := Subgroup.normal_of_le_center hA
        (⨅ (d : ℕ) (ρ : {ρ : UnitaryRepresentation (G ⧸ A) (RepresentationSpace d) //
            ρ.IsIrreducible}), (ρ.val.toMonoidHom.comp (QuotientGroup.mk' A)).ker) = A

end Specs.GeoEleven.D02.CentralJointKernel
