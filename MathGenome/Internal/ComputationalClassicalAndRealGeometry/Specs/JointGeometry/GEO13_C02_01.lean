import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ResidueOrders

namespace Specs.JointGeometry.GEO13

universe u

/-- Pulling back nonnegative elements identifies ordered residue fields with prime cones. -/
def primeCones_residueOrder_bijOn : Prop :=
  ∀ {A : Type u} [CommRing A],
    Set.BijOn (residuePullback (A := A)) Set.univ {P | IsPrimeCone P}

/-- A proper preordering extends to a prime cone. -/
def exists_primeCone_of_properPreordering : Prop :=
  ∀ {A : Type u} [CommRing A] {T : Set A}, IsProperPreordering T →
    ∃ P : Set A, IsPrimeCone P ∧ T ⊆ P

/-- Properness of a preordering is equivalent to nonnegativity under some unital
ring homomorphism into an ordered field. -/
def properPreordering_iff_exists_orderedField_evaluation : Prop :=
  ∀ {A : Type u} [CommRing A] {T : Set A}, IsPreordering T →
    (IsProperPreordering T ↔
      ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
        (f : A →+* K), ∀ a ∈ T, 0 ≤ f a)

end Specs.JointGeometry.GEO13
