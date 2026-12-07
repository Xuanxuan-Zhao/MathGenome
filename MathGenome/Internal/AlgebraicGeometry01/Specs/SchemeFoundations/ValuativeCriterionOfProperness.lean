import Mathlib.AlgebraicGeometry.ValuativeCriterion

open AlgebraicGeometry CategoryTheory

namespace Specs.SchemeFoundations

universe u

/-- The existence criterion for a quasi-compact morphism. -/
def universallyClosed_iff_valuativeExistence : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f],
    UniversallyClosed f ↔ ∀ S : ValuativeCommSq f, S.commSq.HasLift

/-- The uniqueness criterion for a quasi-separated morphism. -/
def isSeparated_iff_valuativeUniqueness : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiSeparated f],
    IsSeparated f ↔ ∀ S : ValuativeCommSq f, Subsingleton S.commSq.LiftStruct

/-- LOC08. For a finite type quasi-separated morphism, properness is equivalent to
having exactly one lift in every valuation-ring square. -/
def isProper_iff_valuativeCriterion : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [QuasiSeparated f],
    IsProper f ↔ ∀ S : ValuativeCommSq f, Nonempty (Unique S.commSq.LiftStruct)

end Specs.SchemeFoundations
