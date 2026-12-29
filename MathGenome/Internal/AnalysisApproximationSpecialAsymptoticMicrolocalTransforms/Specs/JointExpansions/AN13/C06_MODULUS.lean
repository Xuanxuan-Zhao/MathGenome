import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicError
import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped ENNReal
namespace Specs.JointExpansions.AN13.Periodic

def norm_translateSup : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (h : ℝ) (f : XSup 𝕂), ‖translateSup h f‖ = ‖f‖

def modulusSup_bounds : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (r : ℕ), 1 ≤ r → ∀ (f : XSup 𝕂) (u t : ℝ),
    0 ≤ u → 0 < t →
    modulusSup r f u ≤ (1 + u / t) ^ r * modulusSup r f t ∧
    modulusSup r f t ≤ 2 ^ r * ‖f‖

def modulusSup_deriv : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (r : ℕ), 1 ≤ r → ∀ (F : ℕ → XSup 𝕂),
    (∀ j < r, ∀ x : ℝ, HasDerivAt (fun y : ℝ => F j (y : Circle))
      (F (j+1) (x : Circle)) x) →
    ∀ t : ℝ, 0 < t → modulusSup r (F 0) t ≤ t ^ r * ‖(F r)‖

def norm_translateLp : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (h : ℝ) (f : XLp 𝕂 p), ‖translateLp p h f‖ = ‖f‖

def modulusLp_bounds : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (r : ℕ), 1 ≤ r → ∀ (f : XLp 𝕂 p) (u t : ℝ),
    0 ≤ u → 0 < t →
    modulusLp p r f u ≤ (1 + u / t) ^ r * modulusLp p r f t ∧
    modulusLp p r f t ≤ 2 ^ r * ‖f‖

def modulusLp_deriv : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (r : ℕ), 1 ≤ r → ∀ (F : ℕ → XSup 𝕂),
    (∀ j < r, ∀ x : ℝ, HasDerivAt (fun y : ℝ => F j (y : Circle))
      (F (j+1) (x : Circle)) x) →
    ∀ t : ℝ, 0 < t → modulusLp p r (ContinuousMap.toLp p haar 𝕂 (F 0)) t ≤ t ^ r * ‖(ContinuousMap.toLp p haar 𝕂 (F r))‖

end Specs.JointExpansions.AN13.Periodic
