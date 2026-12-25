import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF

namespace Specs.JointGeometry.GEO13

universe u

/-- Every ordered field embeds, with its given order, into an algebraic
real closed ordered extension. -/
def exists_realClosure : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    ∃ (R : Type u) (field : Field R) (order : LinearOrder R),
      letI : Field R := field
      letI : LinearOrder R := order
      ∃ (_ : IsStrictOrderedRing R) (_ : Algebra F R),
        GEO13_RCF.IsRealClosure F R

end Specs.JointGeometry.GEO13
