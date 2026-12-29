import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_05

open scoped ContDiff
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_08

def Expected.transport : Prop :=
  ∀ {d : ℕ} (p : Phase d → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
  ∀ Φ, IsCompactHamiltonFlow p Φ → ∀ (t : ℝ) (u : SemiParam → L2 d),
    HasPolynomialL2Growth u →
    HasPolynomialL2Growth (fun h => D02_07.U p h t (u h)) ∧
    semiWavefront (fun h => D02_07.U p h t (u h)) =
      extendPhaseMap (Φ t) '' semiWavefront u

end JointExpansions.AN19.D02_08
