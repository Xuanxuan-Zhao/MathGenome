import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylConjugacy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ConjugacyQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylFaithful
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold

namespace GeoEleven.C05

open Specs.GeoEleven.WeylConjugacy
open private weylTorusAction_smooth_of_embedding from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylFaithful

/-- The Weyl group and conjugacy classes of a compact connected Lie group. -/
theorem weylConjugacy : weylConjugacyType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  refine ⟨weylGroup_finite (E := E) hT, weylTorusAction_injective (E := E) hT,
    conjugacyQuotient_homeomorph (E := E) hT, ?_⟩
  let : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue
  let : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue
  obtain ⟨L, _, c, m, l, hEmb, _, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) T hT.1.1.isClosed
  let F : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace F T := c
  let : IsManifold 𝓘(ℝ, F) ∞ T := m
  let : LieGroup 𝓘(ℝ, F) ∞ T := l
  exact ⟨F, c, m, l, hEmb,
    weylTorusAction_smooth_of_embedding (E := E) (F := F) hEmb hT.1,
    weylLieDifferential_injective (E := E) (F := F) hEmb hT,
    weylLieDifferential_action_of_embedding (E := E) (F := F) hEmb hT.1⟩

end GeoEleven.C05
