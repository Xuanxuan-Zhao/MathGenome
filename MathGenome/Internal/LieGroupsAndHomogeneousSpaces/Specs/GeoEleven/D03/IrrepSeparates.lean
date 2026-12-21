import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions

namespace Specs.GeoEleven.D03.IrrepSeparates

open AN06.Groups

/-- A finite-dimensional irreducible unitary matrix model distinguishes any two
distinct points of a compact Hausdorff group. -/
def irreducibleMatrixSeparatesPointsProp : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {x y : G}, x ≠ y →
    ∃ π : IrreducibleMatrixModel G, π.representation x ≠ π.representation y

/-- Distinct points of a compact real Lie group have different operators in some
finite-dimensional, continuous, irreducible unitary representation. -/
def irrepSeparatesProp : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G], LieGroups.RealLieGroupValue E G →
    ∀ {x y : G}, x ≠ y →
      ∃ (d : ℕ) (ρ : UnitaryRepresentation G (RepresentationSpace d)),
        ρ.IsIrreducible ∧ ρ x ≠ ρ y

end Specs.GeoEleven.D03.IrrepSeparates
