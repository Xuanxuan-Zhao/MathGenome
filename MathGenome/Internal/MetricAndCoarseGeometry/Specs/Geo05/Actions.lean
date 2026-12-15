import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Spaces

open scoped NNReal

namespace Specs.Geo05

universe u v

-- The type aliases retain independent universes for the group and space.
set_option linter.checkUnivs false

abbrev IsProperActionType :=
  ∀ (G : Type u) (X : Type v) [Group G] [MetricSpace X] [MulAction G X], Prop

abbrev IsProperAction : IsProperActionType.{u, v} :=
  @LinearAlgebraicGroups.Geometry.IsProperAction

abbrev IsCocompactActionType := IsProperActionType.{u, v}

/-- Cocompactness is compactness of the orbit quotient with its quotient topology. -/
def IsCocompactAction : IsCocompactActionType.{u, v} :=
  fun G X => CompactSpace (Quotient (MulAction.orbitRel G X))

abbrev IsGeometricActionType :=
  ∀ (G : Type u) (X : Type v) [Group G] [MetricSpace X] [MulAction G X]
    [IsIsometricSMul G X], Prop

/-- A geometric isometric action is proper and cocompact. -/
def IsGeometricAction : IsGeometricActionType.{u, v} :=
  fun G X => IsProperAction G X ∧ IsCocompactAction G X

abbrev displacementSetType :=
  ∀ (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X],
    X → ℝ≥0 → Set G

/-- Group elements moving the basepoint by at most the given radius. -/
def displacementSet : displacementSetType.{u, v} :=
  fun G {X} [Group G] [MetricSpace X] [MulAction G X] o R => {g : G | dist o (g • o) ≤ (R : ℝ)}

abbrev IsOrbitNetType :=
  ∀ (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X],
    X → ℝ≥0 → Prop

/-- The orbit of the basepoint is a closed-radius net in the whole space. -/
def IsOrbitNet : IsOrbitNetType.{u, v} :=
  fun G {X} [Group G] [MetricSpace X] [MulAction G X] o R => IsNet R Set.univ (MulAction.orbit G o)

abbrev HasFiniteDisplacementsType :=
  ∀ (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X], X → Prop

/-- Every bounded displacement set at the basepoint is finite. -/
def HasFiniteDisplacements : HasFiniteDisplacementsType.{u, v} :=
  fun G {X} [Group G] [MetricSpace X] [MulAction G X] o => ∀ R : ℝ≥0, (displacementSet G o R).Finite

abbrev HasOrbitHypothesesType := HasFiniteDisplacementsType.{u, v}

/-- The basepoint has finite bounded displacement sets and a net orbit. -/
def HasOrbitHypotheses : HasOrbitHypothesesType.{u, v} :=
  fun G {X} [Group G] [MetricSpace X] [MulAction G X] o => HasFiniteDisplacements G o ∧ ∃ R : ℝ≥0, IsOrbitNet G o R

end Specs.Geo05
