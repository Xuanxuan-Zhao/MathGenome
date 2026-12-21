import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.TorusCoverLie

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D03.ConnectedTorusLift


/-- For a connected smooth cover of a compact connected Lie group, the whole
inverse image of a maximal torus is its connected lift. It is the image of the
central vector factor times the lifted maximal torus of the compact derived
factor in the universal cover. The identity differential identifies their
Lie algebras as exponential directions in the two ambient groups. -/
def connectedTorusLiftType.{u, v, e, d} : Prop :=
  ∀ {E : Type u} {G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {V : Type e} {D : Type d}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group D] [TopologicalSpace D] [T2Space D] [SecondCountableTopology D]
    [ConnectedSpace D] [ChartedSpace V D]
    [IsManifold 𝓘(ℝ, V) ∞ D] [LieGroup 𝓘(ℝ, V) ∞ D]
    (r : D →* G), GeoElevenSpecs.D02.BasedCover r 1 1 →
    IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (r : D → G) →
    ∀ T : Subgroup G, TorusDefs.IsMaximalTorusValue T →
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
    let Z := LieAlgebra.center ℝ L
    let S := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ Z :=
      @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap
        Subtype.val_injective finiteL
    letI : FiniteDimensional ℝ S :=
      @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ S.incl.toLinearMap
        Subtype.val_injective finiteL
    letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
    letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
    letI : TopologicalSpace Z :=
      normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let A := Multiplicative Z
    letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
    ∃ (F K : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (_ : Group K) (_ : TopologicalSpace K)
      (_ : T2Space K) (_ : SecondCountableTopology K) (_ : CompactSpace K)
      (_ : ChartedSpace F K) (_ : IsManifold 𝓘(ℝ, F) ∞ K) (_ : LieGroup 𝓘(ℝ, F) ∞ K)
      (m : MarkedIntegration.LieGroupMarkingValue F K S),
      SimplyConnectedSpace K ∧
      (letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
       ∃ (p : (A × K) →* G) (q : (A × K) →* D) (TK : Subgroup K)
         (t : LieSubalgebra ℝ L),
         let U := (⊤ : Subgroup A).prod TK
         let T' := T.comap r
         GeoElevenSpecs.D02.BasedUniversalCover p 1 1 ∧
         IsLocalDiffeomorph 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ (p : A × K → G) ∧
         Continuous (q : A × K → D) ∧ Function.Surjective q ∧ r.comp q = p ∧
         TorusDefs.IsMaximalTorusValue TK ∧
         (t : Set L) = ClosedDirections.directionsValue T ∧
         ClosedDirections.directionsValue (E := F) TK = {v | m v ∈ t.comap S.incl} ∧
         T.comap p = U ∧ T' = U.map q ∧
         IsClosed (T' : Set D) ∧ IsConnected (T' : Set D) ∧
         connectedComponent (1 : T') = Set.univ ∧
         T'.map r = T ∧ r.ker ≤ T' ∧ r.ker ≤ Subgroup.center D ∧
         Set.BijOn (LieGroups.groupHomDifferentialValue (E := V) (F := E) r)
           (ClosedDirections.directionsValue (E := V) T') (t : Set L))

end Specs.GeoEleven.D03.ConnectedTorusLift
