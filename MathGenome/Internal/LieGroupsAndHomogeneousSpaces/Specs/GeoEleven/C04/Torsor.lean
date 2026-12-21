import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import Mathlib.Geometry.Manifold.Algebra.LieGroup

open MulOpposite
open scoped ContDiff Manifold

namespace Specs.GeoEleven.Torsor

open Specs.GeoEleven.SmoothActions

/-- A smooth free transitive right action identifies the group with the
manifold at each base point. These identifications are right equivariant
and changing the base point by `a` precomposes with left multiplication by `a`. -/
def rightTorsorType : Prop :=
  ∀ {E H F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [Nonempty P]
    [MulAction Hᵐᵒᵖ P] [MulAction.IsPretransitive Hᵐᵒᵖ P],
    SmoothRightActionValue (E := E) (G := H) (M := P) 𝓘(ℝ, F) →
    (∀ (p : P) (h : H), op h • p = p → h = 1) →
    ∃ d : P → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) H P ∞,
      (∀ (p : P) (h : H), d p h = rightOrbitMapValue p h) ∧
      (∀ (p : P) (h k : H), d p (h * k) = op k • d p h) ∧
      ∀ (p : P) (a h : H), d (op a • p) h = d p (a * h)

end Specs.GeoEleven.Torsor
