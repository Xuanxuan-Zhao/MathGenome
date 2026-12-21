import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactTorusClosure

open scoped ContDiff Manifold

namespace Specs.GeoEleven.C05.WeylRegularStabilizer

open Complexification (space ofReal)

section
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The complement of the differential root hyperplanes in the full real torus
algebra. The roots here are the nonzero joint weights of its adjoint action
on the complexification, expressed as complex-valued real-linear forms. -/
def IsRootRegularValue (A : LieSubalgebra ℝ L) (Y : A) : Prop :=
  ∀ α : A →ₗ[ℝ] ℂ, α ≠ 0 →
    (∃ v : space L, v ≠ 0 ∧ ∀ X : A, ⁅ofReal L (X : L), v⁆ = α X • v) →
    α Y ≠ 0

def IsRootRegularType := type_of% @IsRootRegularValue

end

/-- The adjoint stabilizer of a Lie algebra vector centralizes the closure
of the associated one-parameter subgroup. -/
def adjointStabilizer_eq_centralizerType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ Y : GroupLieAlgebra 𝓘(ℝ, E) G,
      {g : G | Adjoint.adjointLinearValue (E := E) g Y = Y} =
        (Subgroup.centralizer (closure (Set.range
          (fun t : ℝ => Exponential.expValue (E := E) (t • Y)))) : Set G)

/-- At every vector off all differential root hyperplanes, the Lie centralizer
is the torus algebra and the full adjoint stabilizer is the maximal torus. -/
def regularStabilizerType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (T : Subgroup G), TorusDefs.IsMaximalTorusValue T →
    ∀ A : LieSubalgebra ℝ L, (A : Set L) = ClosedDirections.directionsValue T →
    ∀ Y : A, IsRootRegularValue A Y →
      (∀ X : L, ⁅X, (Y : L)⁆ = 0 ↔ X ∈ A) ∧
      {g : G | Adjoint.adjointLinearValue (E := E) g (show E from (Y : L)) = (show E from (Y : L))} = (T : Set G)

end Specs.GeoEleven.C05.WeylRegularStabilizer
