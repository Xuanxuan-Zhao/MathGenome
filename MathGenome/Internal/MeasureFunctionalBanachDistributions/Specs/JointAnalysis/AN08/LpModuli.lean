import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_01
import Mathlib.MeasureTheory.Function.LpSpace.Basic

namespace JointAnalysis.AN08.Moduli.Spec
open MeasureTheory
universe u

/-- AN08-C02-03, scalar Lp for an arbitrary positive measure. -/
def lp_moduli : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] {X : Type u} [MeasurableSpace X]
    (μ : Measure X) (p : ℝ) (hp : 1 < p),
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    let E := Lp 𝕜 (ENNReal.ofReal p) μ
    UniformlyConvexValue 𝕜 E ∧ UniformlySmoothValue 𝕜 E ∧
      (Nontrivial E → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 →
        let r := max p (p / (p - 1))
        1 - (1 - (ε / 2) ^ r) ^ (1 / r) ≤ deltaValue 𝕜 E ε)

end JointAnalysis.AN08.Moduli.Spec
