import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatJets

open P102.U4 P102.Trace
namespace JointAnalysis.AN11.Expected

/-- AN11-C05-06, endpoint lift of the highest jet alone.
The boundary dimension is n and the Sobolev order is k+1. -/
def LastJetLift : Prop :=
  ∀ n k : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (T : HalfSobolev n 𝕜 1 →L[𝕜] BoundaryLp n 𝕜 1)
      (hT : IsFlatTrace T) (g : BoundaryLp n 𝕜 1),
      ∃ u : Sobolev 𝕜 (halfSpace n) (k+1) 1, ‖u‖ ≤ C * ‖g‖ ∧
        flatJetValue ENNReal.one_ne_top T hT (Fin.last k) u = g ∧
        ∀ j : Fin (k+1), j.val < k → flatJetValue ENNReal.one_ne_top T hT j u = 0

end JointAnalysis.AN11.Expected
