import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BinaryModel

namespace Specs.JointGeometry.BinaryModel

/-- Commutative word replacement is hard for deterministic exponential space
under polynomial-time many-one reductions. -/
def ReplacementHardness : Prop :=
  ExpSpaceHard replacementLanguage

/-- Hardness holds with rule sides of length at most five and with each
query word of length one. -/
def BoundedReplacementHardness : Prop :=
  ExpSpaceHard (boundedReplacementLanguage 5)

end Specs.JointGeometry.BinaryModel
