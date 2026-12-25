import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones

namespace Specs.JointGeometry.GEO13

/-- Every proper preordering is contained in an inclusion-maximal proper preordering. -/
def exists_maximal_properPreordering : Prop :=
  ∀ {A : Type*} [CommRing A] {T : Set A}, IsProperPreordering T →
    ∃ P : Set A, T ⊆ P ∧ Maximal IsProperPreordering P

/-- Every maximal proper preordering is total. -/
def maximal_properPreordering_total : Prop :=
  ∀ {A : Type*} [CommRing A] {P : Set A}, Maximal IsProperPreordering P →
    ∀ a : A, a ∈ P ∨ -a ∈ P

/-- On a field a maximal proper preordering is the nonnegative cone of a field order. -/
def maximal_properPreordering_fieldOrder : Prop :=
  ∀ {F : Type*} [Field F] {P : Set F}, Maximal IsProperPreordering P →
    ∃ order : LinearOrder F, letI : LinearOrder F := order
      IsStrictOrderedRing F ∧ ∀ x : F, 0 ≤ x ↔ x ∈ P

end Specs.JointGeometry.GEO13
