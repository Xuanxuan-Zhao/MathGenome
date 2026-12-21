import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions

open scoped ContDiff Manifold
open MulOpposite

namespace Specs.GeoEleven.FundamentalFields

open Fields SmoothActions

section



/-- The positive exponential convention gives an antihomomorphism for a left action. -/
def leftFundamentalField_bracketType : Prop :=
  ∀ {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [MulAction G M], SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
      fieldBracketValue 𝓘(ℝ, F) (leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) X) (leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) Y) =
        -leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) ⁅X, Y⁆

/-- Negating the fundamental fields of a left action gives a real-linear,
bracket-preserving map into the smooth vector fields. -/
def negLeftFundamentalField_homType : Prop :=
  ∀ {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [MulAction G M], SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    let ρ : GroupLieAlgebra 𝓘(ℝ, E) G → (x : M) → TangentSpace 𝓘(ℝ, F) x := fun X => -leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) X
    (∀ X, SmoothFieldValue 𝓘(ℝ, F) (ρ X)) ∧
      (∀ X Y, ρ (X + Y) = ρ X + ρ Y) ∧
      (∀ (r : ℝ) X, ρ (r • X) = r • ρ X) ∧
      (∀ X Y, ρ ⁅X, Y⁆ = fieldBracketValue 𝓘(ℝ, F) (ρ X) (ρ Y))

/-- The positive exponential convention gives a homomorphism for a right action. -/
def rightFundamentalField_bracketType : Prop :=
  ∀ {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [MulAction Gᵐᵒᵖ M], SmoothRightActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
      fieldBracketValue 𝓘(ℝ, F) (rightFundamentalFieldValue (M := M) 𝓘(ℝ, F) X) (rightFundamentalFieldValue (M := M) 𝓘(ℝ, F) Y) =
        rightFundamentalFieldValue (M := M) 𝓘(ℝ, F) ⁅X, Y⁆

end

end Specs.GeoEleven.FundamentalFields
