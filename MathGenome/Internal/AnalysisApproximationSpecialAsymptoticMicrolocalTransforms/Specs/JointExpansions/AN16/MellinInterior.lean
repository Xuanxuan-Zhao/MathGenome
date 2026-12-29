import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01

open MeasureTheory Set
noncomputable section
namespace JointExpansions.AN16

def mellinExponents (f : ℝ → ℂ) : Set ℝ := {c | MellinMem c 1 f}

namespace Expected
def mellinExponentsType := (ℝ → ℂ) → Set ℝ

def mellinInterior : Prop := ∀ f : ℝ → ℂ,
  OrdConnected (mellinExponents f) ∧
  DifferentiableOn ℂ (mellinTransform f) {s : ℂ | s.re ∈ interior (mellinExponents f)} ∧
  ∀ s : ℂ, s.re ∈ interior (mellinExponents f) → ∀ k : ℕ,
    Integrable (fun x => (Real.log x : ℂ) ^ k * mellinKernel f s x) logMeasure ∧
    iteratedDeriv k (mellinTransform f) s =
      ∫ x, (Real.log x : ℂ) ^ k * mellinKernel f s x ∂logMeasure
end Expected
end JointExpansions.AN16
