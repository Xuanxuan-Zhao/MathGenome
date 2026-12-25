import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_01

namespace Specs.JointGeometry.GEO13

/-- An inclusion-maximal proper preordering of a commutative ring is a prime cone. -/
def maximal_properPreordering_isPrimeCone : Prop :=
  ∀ {A : Type*} [CommRing A] {P : Set A},
    Maximal IsProperPreordering P → IsPrimeCone P

end Specs.JointGeometry.GEO13
