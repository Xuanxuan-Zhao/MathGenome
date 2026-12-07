import Mathlib.AlgebraicGeometry.ValuativeCriterion

open AlgebraicGeometry CategoryTheory

namespace SchemeFoundations

universe u

/-- A quasi-compact morphism is universally closed if and only if every
valuative square has a lift. -/
theorem universallyClosed_iff_valuativeExistence {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] : UniversallyClosed f ↔ ValuativeCriterion.Existence f := by
  rw [UniversallyClosed.eq_valuativeCriterion]
  change (ValuativeCriterion.Existence f ∧ QuasiCompact f) ↔ ValuativeCriterion.Existence f
  exact ⟨And.left, fun h => ⟨h, inferInstance⟩⟩

/-- A quasi-separated morphism is separated if and only if every valuative
square has at most one lift. -/
theorem isSeparated_iff_valuativeUniqueness {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiSeparated f] : IsSeparated f ↔ ValuativeCriterion.Uniqueness f := by
  rw [IsSeparated.eq_valuativeCriterion]
  change (ValuativeCriterion.Uniqueness f ∧ QuasiSeparated f) ↔ ValuativeCriterion.Uniqueness f
  exact ⟨And.left, fun h => ⟨h, inferInstance⟩⟩

/-- The valuative criterion for properness (LOC08). A finite type quasi-separated
morphism is proper if and only if every valuative square has a unique lift. -/
theorem isProper_iff_valuativeCriterion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f] :
    IsProper f ↔ ValuativeCriterion f := by
  rw [IsProper.eq_valuativeCriterion]
  change (((ValuativeCriterion f ∧ QuasiCompact f) ∧ QuasiSeparated f) ∧
    LocallyOfFiniteType f) ↔ ValuativeCriterion f
  exact ⟨fun h => h.1.1.1, fun h => ⟨⟨⟨h, inferInstance⟩, inferInstance⟩, inferInstance⟩⟩

end SchemeFoundations
