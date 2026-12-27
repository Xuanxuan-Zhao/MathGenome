import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_16
import Mathlib.Analysis.Normed.Group.Quotient

namespace Specs.JointAnalysis.AN08.D02_08

def badQuotient.{u} (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∃ S : Submodule 𝕜 (lp (fun _ : ℕ => 𝕜) 1), ∃ h : IsClosed (S : Set (lp (fun _ : ℕ => 𝕜) 1)),
    letI : IsClosed (S : Set (lp (fun _ : ℕ => 𝕜) 1)) := h
    letI : NormedSpace ℝ (lp (fun _ : ℕ => 𝕜) 1 ⧸ S) := NormedSpace.restrictScalars ℝ 𝕜 (lp (fun _ : ℕ => 𝕜) 1 ⧸ S)
    ¬ AN03.C03_12.RNPValue.{0,u} (lp (fun _ : ℕ => 𝕜) 1 ⧸ S)

def quotientFailure.{u} : Prop :=
  (AN03.C03_12.RNPValue.{0,u} (lp (fun _ : ℕ => ℝ) 1) ∧ badQuotient.{u} ℝ) ∧
  (AN03.C03_12.RNPValue.{0,u} (lp (fun _ : ℕ => ℂ) 1) ∧ badQuotient.{u} ℂ)

end Specs.JointAnalysis.AN08.D02_08
