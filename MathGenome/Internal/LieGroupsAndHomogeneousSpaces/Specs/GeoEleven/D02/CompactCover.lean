import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactLieStructure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedIntegration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.UniversalCover

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.CompactCover

/-- The universal covering homomorphism of a compact connected real Lie group has
domain the additive center of its Lie algebra times a compact simply connected
integration of its derived ideal. Its identity differential is addition of the
two summand inclusions in the product's tangent coordinates. -/
def exists_compactUniversalCoverType : Prop :=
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
    letI : FiniteDimensional ℝ Z := @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap Subtype.val_injective finiteL
    letI : FiniteDimensional ℝ S := @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ S.incl.toLinearMap Subtype.val_injective finiteL
    IsCompl Z S ∧ LieAlgebra.radical ℝ S = ⊥ ∧
    ∃ (F K : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (_ : Group K) (_ : TopologicalSpace K)
      (_ : T2Space K) (_ : SecondCountableTopology K) (_ : CompactSpace K)
      (_ : ChartedSpace F K) (_ : IsManifold 𝓘(ℝ, F) ∞ K) (_ : LieGroup 𝓘(ℝ, F) ∞ K)
      (m : MarkedIntegration.LieGroupMarkingValue F K S),
      SimplyConnectedSpace K ∧
      (letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
       letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
       letI : TopologicalSpace Z := normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
       let A := Multiplicative Z
       letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
       letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
       ∃ p : (A × K) →* G,
         GeoElevenSpecs.D02.BasedUniversalCover (p : A × K → G) 1 1 ∧
         IsLocalDiffeomorph 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ (p : A × K → G) ∧
         DiscreteTopology p.ker ∧ p.ker ≤ Subgroup.center (A × K) ∧
         ∀ v : GroupLieAlgebra 𝓘(ℝ, Z × F) (A × K),
           LieGroups.groupHomDifferentialValue p v =
             (VectorGroup.tangentCoordinatesValue (1 : A)
               (LieGroups.groupHomDifferentialValue (MonoidHom.fst A K) v) : Z).val +
             (m (LieGroups.groupHomDifferentialValue (MonoidHom.snd A K) v)).val)

end Specs.GeoEleven.D02.CompactCover
