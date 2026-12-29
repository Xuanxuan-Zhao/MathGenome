import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightedAmplitude
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_04

noncomputable section
open JointExpansions.AN19
namespace JointExpansions.AN16.WeightedHyperplanes
open WeightedAmplitude

def coefficient {n : ℕ} (w : RadonWeight n) (x ξ : E n) (h : ξ ≠ 0) : ℝ :=
  let sq := fun v : Direction n => ‖w.val v (dot x v.val) x‖ ^ 2
  (2 * Real.pi) ^ (n-1) * ‖ξ‖ ^ (1 - (n : ℝ)) *
    (sq (unitDir ξ h) + sq (unitDir (-ξ) (neg_ne_zero.mpr h)))

def Expected.inversion : Prop :=
  ∀ {n : ℕ} (w : RadonWeight n),
    ∃ (T : WeightedAdjoint.Obj n →L[ℂ] WeightedAdjoint.Data n) (K : Kernel (whole n)),
      WeightedAdjoint.realizes w T ∧ WeightedAdjoint.normal w T ∧
      (∀ φ, K φ = normalPair w φ) ∧
      IsProperPsi (1 - (n : ℝ)) K ∧ IsClassicalPsi (1 - (n : ℝ)) K ∧
      ∀ x ξ (h : ξ ≠ 0),
        Change.PrincipalAt K (1 - (n : ℝ)) x ξ (coefficient w x ξ h) ∧
        (0 < coefficient w x ξ h → Incidence.Parametrix K (x,ξ))

end JointExpansions.AN16.WeightedHyperplanes
