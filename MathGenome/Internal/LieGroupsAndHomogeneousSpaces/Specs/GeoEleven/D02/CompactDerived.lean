import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedSubgroup
import Mathlib.GroupTheory.Commutator.Basic

open Function Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.CompactDerived

open _root_.GeoEleven

/-- For a compact central covering with the specified tangent marking, the
derived group is the image of the simply connected semisimple factor. The
quotient identification is induced by the original covering homomorphism. -/
def compactDerivedType : Prop :=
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
    letI : FiniteDimensional ℝ Z :=
      @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap Subtype.val_injective finiteL
    letI : FiniteDimensional ℝ S :=
      @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ S.incl.toLinearMap Subtype.val_injective finiteL
    LieAlgebra.radical ℝ S = ⊥ →
    ∀ {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
      [CompactSpace K] [SimplyConnectedSpace K] [ChartedSpace F K]
      [IsManifold 𝓘(ℝ, F) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ K]
      (m : MarkedIntegration.LieGroupMarkingValue F K S),
      letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
      letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
      letI : TopologicalSpace Z :=
        normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let A := Multiplicative Z
      letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
      letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
      ∀ p : (A × K) →* G,
        GeoElevenSpecs.D02.BasedUniversalCover (p : A × K → G) 1 1 →
        IsLocalDiffeomorph 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ (p : A × K → G) →
        DiscreteTopology p.ker → p.ker ≤ Subgroup.center (A × K) →
        (∀ v : GroupLieAlgebra 𝓘(ℝ, Z × F) (A × K),
           LieGroups.groupHomDifferentialValue p v =
             (VectorGroup.tangentCoordinatesValue (1 : A)
               (LieGroups.groupHomDifferentialValue (MonoidHom.fst A K) v) : Z).val +
             (m (LieGroups.groupHomDifferentialValue (MonoidHom.snd A K) v)).val) →
        let f := p.comp (MonoidHom.inr A K)
        let H := commutator G
        let ΓK := f.ker
        H = f.range ∧ IsClosed (H : Set G) ∧ ConnectedSpace H ∧
        ∃ (B : Submodule ℝ E) (cH : ChartedSpace B H),
          letI := cH
          ∃ (mH : IsManifold 𝓘(ℝ, B) ∞ H) (lH : LieGroup 𝓘(ℝ, B) ∞ H),
            letI := mH
            letI := lH
            letI := TangentLie.tangentLieRingValue (E := B) (G := H)
            letI := TangentLie.tangentLieAlgebraValue (E := B) (G := H)
            SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, E) (H.subtype : H → G) ∧
            LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, B) H) = ⊥ ∧
            (∃ d : GroupLieAlgebra 𝓘(ℝ, B) H ≃ₗ⁅ℝ⁆ S,
              ∀ v, (d v : L) = LieGroups.groupHomDifferentialValue H.subtype v) ∧
            ∃ (nΓ : ΓK.Normal),
              letI := nΓ
              let Q := K ⧸ ΓK
              ∃ (C : Submodule ℝ F) (cQ : ChartedSpace C Q),
                letI := cQ
                ∃ (mQ : IsManifold 𝓘(ℝ, C) ∞ Q) (lQ : LieGroup 𝓘(ℝ, C) ∞ Q),
                  letI := mQ
                  letI := lQ
                  IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, C) ∞ (QuotientGroup.mk' ΓK : K → Q) ∧
                  ∃ iso : LieGroups.SmoothGroupIsoValue (E := C) (F := B) Q H,
                    ∀ k : K, (iso.val (QuotientGroup.mk' ΓK k) : G) = f k

end Specs.GeoEleven.D02.CompactDerived
