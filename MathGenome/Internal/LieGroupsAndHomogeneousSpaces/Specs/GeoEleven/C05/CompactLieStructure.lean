import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.BiInvariantMetric

open scoped ContDiff Manifold

namespace Specs.GeoEleven.C05.CompactLieStructure

open _root_.GeoEleven (RiemannianMetricData)
open LieAlgebra

/-- The Lie algebra of a compact connected Lie group splits orthogonally into
its center and its derived ideal for a bi-invariant metric. The intrinsic
Killing form of the derived ideal is negative definite, and the derived ideal
is semisimple both over the reals and after complexification. -/
def exists_biInvariantMetric_with_derived_split_type : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let D := derivedSeries ℝ L 1
    let Z := center ℝ L
    ∃ m : RiemannianMetricData (M := G) 𝓘(ℝ, E),
      C06.BiInvariantMetric.LeftInvariant m ∧ C06.BiInvariantMetric.RightInvariant m ∧
      (m.inner 1).toBilinForm.orthogonal D.toSubmodule = Z.toSubmodule ∧
      IsCompl Z D ∧
      (∀ x : D, x ≠ 0 → killingForm ℝ D x x < 0) ∧
      radical ℝ D = ⊥ ∧
      radical ℂ (Complexification.space D) = ⊥

end Specs.GeoEleven.C05.CompactLieStructure
