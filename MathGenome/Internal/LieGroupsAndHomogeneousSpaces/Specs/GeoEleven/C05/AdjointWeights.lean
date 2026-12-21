import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusWeightDecomposition
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactLieStructure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusLieCentralizer
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.MaximalTori
import Mathlib.Algebra.Lie.CartanSubalgebra

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.C05.AdjointWeights

open Complexification (space ofReal)
open ComplexLieBaseChange (map)
open Specs.LieAlgebrasAndRepresentations.MaximalTori
open CharacterDefs
open Classical
open D03.ComplexActions (unitaryToRepresentation)

local notation "𝔤[" E "," G "]" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- The embedded complexification of a real Lie subalgebra. -/
def complexSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A : LieSubalgebra ℝ L) : LieSubalgebra ℂ (space L) :=
  (map A.incl).range

/-- The complexified adjoint action of a maximal torus, with its embedded
smooth structure and the Hermitian extension of the invariant pairing. -/
def adjointWeightsType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := 𝔤[E,G]
    letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    let Z := LieAlgebra.center ℝ L
    letI : LieRing (space L) := LieAlgebra.ExtendScalars.instLieRing ℝ ℂ L
    let bracket : space L → space L → space L := fun x y => ⁅x, y⁆
    ∀ T : Subgroup G, TorusDefs.IsMaximalTorusValue T →
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        Z.toLieSubalgebra ≤ A ∧
        Disjoint Z.toLieSubalgebra (A ⊓ D.toLieSubalgebra) ∧
          (Z.toLieSubalgebra ⊔ (A ⊓ D.toLieSubalgebra) = A) ∧
        let H := complexSubalgebra (A.comap D.incl)
        toralCentralizer_value H = H ∧ IsMaximalToral_value H ∧ H.IsCartanSubalgebra ∧
        let F : Submodule ℝ E := A.toSubmodule
        ∃ atlas : ChartedSpace F T,
          letI := atlas
          ∃ (_ : LieGroup 𝓘(ℝ, F) ∞ T),
            GeoEleven.SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G) ∧
            ∃ e : TangentSpace 𝓘(ℝ, F) (1 : T) ≃ₗ[ℝ] A,
              (∀ X, (e X : L) = LieGroups.groupHomDifferentialValue T.subtype X) ∧
            ∃ metric : GeoEleven.RiemannianMetricData (M := G) 𝓘(ℝ, E),
              C06.BiInvariantMetric.LeftInvariant metric ∧
              C06.BiInvariantMetric.RightInvariant metric ∧
            ∃ core : InnerProductSpace.Core ℂ (space L),
              (∀ (z w : ℂ) (x y : L),
                core.inner (z ⊗ₜ[ℝ] x) (w ⊗ₜ[ℝ] y) =
                  star z * w * (metric.inner 1 x y : ℂ)) ∧
              letI := core.toNormedAddCommGroup
              letI := InnerProductSpace.ofCore core.toCore
              ∃ ρ : AN06.Groups.UnitaryRepresentation T (space L),
                (∀ (t : T) (z : ℂ) (x : L),
                  ρ t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := E) (t : G) x) ∧
                (∀ v, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, space L) ∞ (fun t => ρ t v)) ∧
                (∀ v X, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, space L)
                    (fun t => ρ t v) (1 : T) X = bracket (ofReal L (e X : L)) v) ∧
                let W := characterWeightSpaceValue (E := F) (unitaryToRepresentation ρ)
                (∀ v, v ∈ W 0 ↔ v ∈ complexSubalgebra A) ∧
                Set.Finite {χ | W χ ≠ ⊥} ∧
                OrthogonalFamily ℂ (fun χ => W χ) (fun χ => (W χ).subtypeₗᵢ) ∧
                DirectSum.IsInternal W

end Specs.GeoEleven.C05.AdjointWeights
