import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_SCALE
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open scoped Topology ENNReal

namespace JointExpansions.AN15.RichardsonSpec
open JointExpansions.AN15.ScaleSpec
universe u v

def dataError : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ℓ : ℝ} (_ : 0 < α) (_ : 1 < ℓ)
    (x y x' y' : E) (δf δc : ℝ),
    ‖x' - x‖ ≤ δf → ‖y' - y‖ ≤ δc →
    ‖(ℓ ^ α - 1)⁻¹ • (ℓ ^ α • x' - y') -
      (ℓ ^ α - 1)⁻¹ • (ℓ ^ α • x - y)‖ ≤ (ℓ ^ α * δf + δc) / (ℓ ^ α - 1)

def remainder : Prop :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → P → E) (A₀ a : P → E) {α β ℓ C : ℝ}
    (_ : 0 < α) (_ : 0 < β) (_ : 1 < ℓ) (_ : 0 ≤ C),
    (∀ᶠ h in 𝓝[>] (0 : ℝ), uniformNorm (fun p => A h p - (A₀ p + h ^ α • a p)) ≤
      ENNReal.ofReal (C * h ^ (α + β))) →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), uniformNorm
      (fun p => (ℓ ^ α - 1)⁻¹ • (ℓ ^ α • A (h / ℓ) p - A h p) - A₀ p) ≤
      ENNReal.ofReal (C * (1 + ℓ ^ (-β)) / (ℓ ^ α - 1) * h ^ (α + β))

def cancellation : Prop :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → P → E) (A₀ a : P → E) {α β ℓ : ℝ}
    (_ : 0 < α) (_ : 0 < β) (_ : 1 < ℓ),
    UniformBigO (fun h p => A h p - (A₀ p + h ^ α • a p)) (fun h => h ^ (α + β)) →
    UniformBigO (fun h p => (ℓ ^ α - 1)⁻¹ • (ℓ ^ α • A (h / ℓ) p - A h p) - A₀ p)
      (fun h => h ^ (α + β))

end JointExpansions.AN15.RichardsonSpec
