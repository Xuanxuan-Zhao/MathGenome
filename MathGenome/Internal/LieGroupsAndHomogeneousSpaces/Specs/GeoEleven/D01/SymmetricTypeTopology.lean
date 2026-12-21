import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricTypeSigns
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HadamardBasic

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.SymmetricTypeTopology

open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
  Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.LeviCivitaBasic
  Specs.GeoEleven.LengthDistance Specs.GeoEleven.NormalCoordinates Specs.GeoEleven.GeodesicDefs
open _root_.GeoEleven (RiemannianMetricData)

/-- For a complete, simply connected, irreducible nonflat factor of parallel
curvature, the positive Ricci scalar gives compactness and the negative Ricci
scalar makes every tangent exponential a global diffeomorphism. -/
def topologyType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [SimplyConnectedSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E))
    (hC : IsLeviCivitaValue g C),
    RepresentsAffineCurvatureValue C R → HasParallelCurvatureValue C R → ¬ IsFlatValue R →
    completeDef g → ∀ p : M, HolonomyIrreducibleAtValue g C hC p →
      2 ≤ Module.finrank ℝ E ∧
      ∃ c : ℝ, c ≠ 0 ∧
        (∀ (q : M) (X Y : TangentSpace 𝓘(ℝ, E) q),
          ricciValue R q X Y = c * g.inner q X Y) ∧
        (0 < c → CompactSpace M) ∧
        (c < 0 → ∀ q : M,
          geodesicExpDomainValue C q = Set.univ ∧
          letI fiberNorm := Specs.GeoEleven.Manifolds.tangentNormedAddCommGroupValue 𝓘(ℝ, E) q
          letI := Specs.GeoEleven.Manifolds.tangentNormedSpaceValue 𝓘(ℝ, E) q
          letI := fiberNorm.toMetricSpace.toUniformSpace.toTopologicalSpace
          letI := chartedSpaceSelf (TangentSpace 𝓘(ℝ, E) q)
          ∃ D : TangentSpace 𝓘(ℝ, E) q ≃ₘ⟮𝓘(ℝ, TangentSpace 𝓘(ℝ, E) q), 𝓘(ℝ, E)⟯ M,
            ∀ v : TangentSpace 𝓘(ℝ, E) q, D v = expAt C q v)

end Specs.GeoEleven.D01.SymmetricTypeTopology
