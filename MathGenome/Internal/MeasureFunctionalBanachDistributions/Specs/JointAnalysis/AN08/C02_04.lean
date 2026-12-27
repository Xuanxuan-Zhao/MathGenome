import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.DualFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace JointAnalysis.AN08.Moduli.Spec
open ExpandedFA.P1
universe u v

def dualSmoothPower : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (p q c : ℝ), 1 < p → q = p / (p - 1) → 0 < c →
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 → c * ε ^ p ≤ RotundDefinitions.Spec.ModulusValue 𝕜 E ε) →
    ∀ t : ℝ, 0 ≤ t → SmoothnessDefinitions.Spec.ModulusValue 𝕜 (E →L[𝕜] 𝕜) t ≤
      (p - 1) * c * (t / (2 * c * p)) ^ q

def convexPower : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (p q C : ℝ), 1 < p → q = p / (p - 1) → 0 < C →
    (∀ t : ℝ, 0 ≤ t → SmoothnessDefinitions.Spec.ModulusValue 𝕜 (E →L[𝕜] 𝕜) t ≤ C * t ^ q) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 →
      (q - 1) * C * (ε / (2 * C * q)) ^ p ≤ RotundDefinitions.Spec.ModulusValue 𝕜 E ε

def supportPower : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (s M t₀ : ℝ), 1 < s → 0 < t₀ →
    (∀ t : ℝ, 0 ≤ t → t ≤ t₀ → SmoothnessDefinitions.Spec.ModulusValue 𝕜 E t ≤ M * t ^ s) →
    SmoothnessDefinitions.Spec.UniformlySmoothValue 𝕜 E ∧
    ∀ (x y : E) (f g : E →L[𝕜] 𝕜), ‖x‖ = 1 → ‖y‖ = 1 →
      ‖f‖ = 1 → ‖g‖ = 1 → f x = 1 → g y = 1 →
      0 < ‖x - y‖ → ‖x - y‖ ≤ t₀ / 2 →
      ‖f - g‖ ≤ (2 : ℝ) ^ (s + 1) * M * ‖x - y‖ ^ (s - 1)

end JointAnalysis.AN08.Moduli.Spec
