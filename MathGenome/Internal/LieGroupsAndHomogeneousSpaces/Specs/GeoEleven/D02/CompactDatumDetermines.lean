import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactAlgebraReconstruction

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.CompactDatumDetermines

open CompactAlgebraReconstruction (TorusModel PeriodDatum)
open LieGroups (SmoothGroupIsoValue groupHomDifferentialValue)

/-- A specified isomorphism of the integral root data of two maximal tori is
induced by a smooth group isomorphism carrying the first torus onto the second.
The lattice equality is in the ambient tangent spaces via the differentials
of the two torus inclusions. In period coordinates this is the cocharacter map,
which determines the map on the dual character lattice and on the paired roots
and coroots. -/
def compactDatumDeterminesType : Prop :=
  ∀ {V G V' G' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [Group G'] [TopologicalSpace G'] [T2Space G'] [SecondCountableTopology G']
    [ChartedSpace V' G'] [IsManifold 𝓘(ℝ, V') ∞ G'] [LieGroup 𝓘(ℝ, V') ∞ G']
    [CompactSpace G'] [ConnectedSpace G'],
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    letI := TangentLie.tangentLieRingValue (E := V') (G := G')
    letI := TangentLie.tangentLieAlgebraValue (E := V') (G := G')
    ∀ (T : Subgroup G) (T' : Subgroup G'),
      ∀ (hT : TorusDefs.IsMaximalTorusValue T) (hT' : TorusDefs.IsMaximalTorusValue T')
        (m : TorusModel (V := V) T) (m' : TorusModel (V := V') T') (a : PeriodDatum m hT) (a' : PeriodDatum m' hT')
        (σ : _root_.GeoEleven.D02.IntegralRootDatum.Iso a.datum a'.datum),
        ∃ f : SmoothGroupIsoValue (E := V) (F := V') G G',
          T.map f.val.toMonoidHom = T' ∧
          ∀ x : m.lattice hT,
            groupHomDifferentialValue (E := V) (F := V') f.val.toMonoidHom
                (m.differential x.val : GroupLieAlgebra 𝓘(ℝ, V) G) =
              (m'.differential (σ.latticeEquiv x).val : GroupLieAlgebra 𝓘(ℝ, V') G')

end Specs.GeoEleven.D02.CompactDatumDetermines
