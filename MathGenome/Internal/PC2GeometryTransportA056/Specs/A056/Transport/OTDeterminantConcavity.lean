import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace A056.OTDeterminantConcavitySpec

def concaveOn_detRoot : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ConcaveOn ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.PosDef}
      (fun M => M.det ^ (1 / (d : ℝ)))

end A056.OTDeterminantConcavitySpec
