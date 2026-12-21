import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs
import Mathlib.Topology.Algebra.Group.Subgroup

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.CompactCenterImage

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The identity component of the center, viewed as a subgroup of the ambient group. -/
abbrev centerComponent {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    Subgroup G :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  (Subgroup.connectedComponentOfOne (Subgroup.center G)).map (Subgroup.center G).subtype

/-- The exponential directions of the closed center, hence its embedded Lie algebra,
are the kernel of the infinitesimal adjoint action and the center of the Lie algebra. -/
def centerDirectionsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    (InfinitesimalAdjoint.adValue (E := E) (G := G)).ker = LieAlgebra.center ℝ L ∧
    ClosedDirections.directionsValue (E := E) (Subgroup.center G) =
      (LieAlgebra.center ℝ L : Set L)

/-- For the product cover with the marked differential of D02.07, the image of
the additive central factor is the identity component of the center and is a torus. -/
def centralFactorImageType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
    let Z := LieAlgebra.center ℝ L
    let S := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ Z := @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _
      Z.incl.toLinearMap Subtype.val_injective finiteL
    letI : FiniteDimensional ℝ S := @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _
      S.incl.toLinearMap Subtype.val_injective finiteL
    ∀ {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] [Group K] [TopologicalSpace K]
      [T2Space K] [SecondCountableTopology K] [ChartedSpace F K]
      [IsManifold 𝓘(ℝ, F) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ K]
      (m : MarkedIntegration.LieGroupMarkingValue F K S),
      letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
      letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
      letI : TopologicalSpace Z := normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let A := Multiplicative Z
      letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
      letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
      ∀ p : (A × K) →* G,
        IsLocalDiffeomorph 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ (p : A × K → G) →
        (∀ v : GroupLieAlgebra 𝓘(ℝ, Z × F) (A × K),
          LieGroups.groupHomDifferentialValue p v =
            (VectorGroup.tangentCoordinatesValue (1 : A)
              (LieGroups.groupHomDifferentialValue (MonoidHom.fst A K) v) : Z).val +
            (m (LieGroups.groupHomDifferentialValue (MonoidHom.snd A K) v)).val) →
        (p.comp (MonoidHom.inl A K)).range = centerComponent (E := E) ∧
          TorusDefs.IsTorusValue (p.comp (MonoidHom.inl A K)).range

end Specs.GeoEleven.D02.CompactCenterImage
