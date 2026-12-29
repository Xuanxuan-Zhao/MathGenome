import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TorusEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PoissonScale

noncomputable section
namespace JointExpansions.AN19.Circle
open Spectral Spectral.TorusEmbedding

/-- Time is the one-dimensional Euclidean space with coordinate t 0.
The modes are indexed by the unique coordinate of an integer vector. -/
def sample (L : ℝ) (j : ℤ) : E 1 := WithLp.toLp 2 (fun _ => L * (j : ℝ))

def term (L : ℝ) (φ : TestSpace (n := 1) ⊤) (k : Fin 1 → ℤ) : ℂ :=
  ∫ t : E 1, (Real.cos (t 0 * Real.sqrt (squareFreq L k)) : ℂ) * φ t

/-- Distributional spectral trace on the periodic cell, h = 1 and V = 0. -/
def Expected.waveTrace : Prop :=
  ∀ (L : ℝ) (hL : 0 < L),
    let P := torus (n := 1) le_rfl L 1 hL one_pos (fun _ => 0) continuous_const
      (fun _ _ => rfl)
    (∃ b : Basis P, FourierGraph P L b ∧
      ∀ k, operatorGraph P (b k) ((squareFreq L k : ℂ) • b k)) ∧
    ∃ T : DistributionSpace (n := 1) ⊤, ∀ φ,
      Summable (fun k => ‖term L φ k‖) ∧
      Summable (fun j => ‖φ (sample L j)‖) ∧
      T φ = ∑' k, term L φ k ∧
      T φ = (L : ℂ) * ∑' j, φ (sample L j)

end JointExpansions.AN19.Circle
