import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_06_Reduction

namespace Specs.JointGeometry.ReplacementReduction

open BinaryModel

/-- Intermediate code with an explicit unary prefix for the compact alphabet size. -/
def withUnaryArity (b : ReplacementInput) : Bits :=
  List.replicate b.arity true ++ [false] ++ encodeReplacement b

/-- Keep exactly complete canonical encodings with bounded sides and unit queries. -/
def checkReplacement (d : ℕ) (x : Bits) : Bits :=
  match readReplacement x with
  | some (a, []) => if encodeReplacement a = x ∧ bounded d a then x else []
  | _ => []

def WithUnaryArityType := ReplacementInput → Bits
def CheckReplacementType := ℕ → Bits → Bits
def CheckReplacementTime : Prop := ∀ d, PolyTimeComputable (checkReplacement d)

end Specs.JointGeometry.ReplacementReduction
