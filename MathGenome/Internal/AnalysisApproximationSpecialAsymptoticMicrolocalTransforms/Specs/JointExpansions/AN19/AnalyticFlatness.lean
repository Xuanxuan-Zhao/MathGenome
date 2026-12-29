import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AlgebraicData
import Mathlib.RingTheory.RingHom.Flat

namespace JointExpansions.AN19.FlatnessSpec
open AlgebraicSpec

/-- Extension from the algebraic local ring to holomorphic germs at a smooth point. -/
def analyticFlatness : Prop :=
  ∀ {n : ℕ} (p : affinePoint n), smoothAt p → RingHom.Flat (R := algebraicLocal p) (S := analyticLocal p) (localComparison p)

end JointExpansions.AN19.FlatnessSpec
