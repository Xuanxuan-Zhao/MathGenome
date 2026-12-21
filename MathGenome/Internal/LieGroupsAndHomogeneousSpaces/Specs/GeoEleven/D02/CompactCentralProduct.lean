import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDerived
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCenterImage

open scoped ContDiff Manifold
open _root_.GeoEleven (SmoothEmbedding)

namespace Specs.GeoEleven.D02.CompactCentralProduct

/-- The compact central product theorem. The same marked cover realizes both
subgroups, and the two embedded tangent algebras are the complementary ideals
of the ambient Lie algebra. -/
def compactCentralProductType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let Z := LieAlgebra.center ℝ L
    let S := LieAlgebra.derivedSeries ℝ L 1
    letI finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
    letI : FiniteDimensional ℝ Z := @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _
      Z.incl.toLinearMap Subtype.val_injective finiteL
    letI : FiniteDimensional ℝ S := @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _
      S.incl.toLinearMap Subtype.val_injective finiteL
    let T := CompactCenterImage.centerComponent (E := E) (G := G)
    let H := commutator G
    IsCompl Z S ∧ LieAlgebra.radical ℝ S = ⊥ ∧
    ∃ (F K : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (_ : Group K) (_ : TopologicalSpace K)
      (_ : T2Space K) (_ : SecondCountableTopology K) (_ : CompactSpace K)
      (_ : ChartedSpace F K) (_ : IsManifold 𝓘(ℝ, F) ∞ K) (_ : LieGroup 𝓘(ℝ, F) ∞ K)
      (m : MarkedIntegration.LieGroupMarkingValue F K S),
      SimplyConnectedSpace K ∧
      (letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
       letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
       letI : TopologicalSpace Z :=
         normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
       let A := Multiplicative Z
       letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
       letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
       ∃ p : (A × K) →* G,
         GeoElevenSpecs.D02.BasedUniversalCover (p : A × K → G) 1 1 ∧
         IsLocalDiffeomorph 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ (p : A × K → G) ∧
         DiscreteTopology p.ker ∧ p.ker ≤ Subgroup.center (A × K) ∧
         (∀ v : GroupLieAlgebra 𝓘(ℝ, Z × F) (A × K),
           LieGroups.groupHomDifferentialValue p v =
             (VectorGroup.tangentCoordinatesValue (1 : A)
               (LieGroups.groupHomDifferentialValue (MonoidHom.fst A K) v) : Z).val +
             (m (LieGroups.groupHomDifferentialValue (MonoidHom.snd A K) v)).val) ∧
         (p.comp (MonoidHom.inl A K)).range = T ∧
         (p.comp (MonoidHom.inr A K)).range = H ∧
         TorusDefs.IsTorusValue T ∧ IsClosed (H : Set G) ∧ ConnectedSpace H ∧
         ∃ (B C : Submodule ℝ E) (cT : ChartedSpace B T) (cH : ChartedSpace C H),
           letI := cT
           letI := cH
           letI : ChartedSpace (B × C) (T × H) := prodChartedSpace B T C H
           ∃ (mT : IsManifold 𝓘(ℝ, B) ∞ T) (lT : LieGroup 𝓘(ℝ, B) ∞ T)
             (mH : IsManifold 𝓘(ℝ, C) ∞ H) (lH : LieGroup 𝓘(ℝ, C) ∞ H),
             letI := mT
             letI := lT
             letI := mH
             letI := lH
             letI := TangentLie.tangentLieRingValue (E := B) (G := T)
             letI := TangentLie.tangentLieAlgebraValue (E := B) (G := T)
             letI := TangentLie.tangentLieRingValue (E := C) (G := H)
             letI := TangentLie.tangentLieAlgebraValue (E := C) (G := H)
             SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, E) (T.subtype : T → G) ∧
             SmoothEmbedding 𝓘(ℝ, C) 𝓘(ℝ, E) (H.subtype : H → G) ∧
             LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, C) H) = ⊥ ∧
             ∃ (dT : GroupLieAlgebra 𝓘(ℝ, B) T ≃ₗ⁅ℝ⁆ Z)
               (dH : GroupLieAlgebra 𝓘(ℝ, C) H ≃ₗ⁅ℝ⁆ S),
               (∀ v, (dT v : L) = LieGroups.groupHomDifferentialValue T.subtype v) ∧
               (∀ v, (dH v : L) = LieGroups.groupHomDifferentialValue H.subtype v) ∧
               ∃ μ : (T × H) →* G,
                 (∀ x, μ x = (x.1 : G) * (x.2 : G)) ∧
                 ContMDiff 𝓘(ℝ, B × C) 𝓘(ℝ, E) ∞ μ ∧
                 Function.Surjective μ ∧
                 Function.Bijective (LieGroups.groupHomDifferentialValue
                   (E := B × C) (F := E) μ) ∧
                 (∀ v : GroupLieAlgebra 𝓘(ℝ, B × C) (T × H),
                   LieGroups.groupHomDifferentialValue μ v =
                     (dT (LieGroups.groupHomDifferentialValue (MonoidHom.fst T H) v) : L) +
                     (dH (LieGroups.groupHomDifferentialValue (MonoidHom.snd T H) v) : L)) ∧
                 Finite μ.ker ∧ μ.ker ≤ Subgroup.center (T × H))

end Specs.GeoEleven.D02.CompactCentralProduct
