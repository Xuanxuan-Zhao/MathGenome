import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHopfLax
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory
open scoped NNReal RealInnerProductSpace ContDiff

namespace A056.OTHamiltonJacobiSpec

/-- Product Lebesgue coordinates. The weak derivative identity holds even
across time zero for the prescribed constant extension. -/
def weak : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}, BddBelow (Set.range f) → LipschitzWith L f →
    let Q := fun p : ℝ × E n => hopfLax p.1 f p.2
    LocallyIntegrable Q volume ∧
    ∀ v : ℝ × E n, LocallyIntegrable (fun p => fderiv ℝ Q p v) volume ∧
      ∀ φ : ℝ × E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ p, fderiv ℝ Q p v * φ p) = -(∫ p, Q p * fderiv ℝ φ p v)

def equation : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}, BddBelow (Set.range f) → LipschitzWith L f →
    let Q := fun p : ℝ × E n => hopfLax p.1 f p.2
    ∀ᵐ p : ℝ × E n, 0 < p.1 →
      let t := deriv (fun r => hopfLax r f p.2) p.1
      let g := gradient (hopfLax p.1 f) p.2
      DifferentiableAt ℝ Q p ∧
      fderiv ℝ Q p (1, 0) = t ∧
      (∀ v : E n, fderiv ℝ Q p (0, v) = ⟪g, v⟫) ∧
      t + ‖g‖ ^ 2 / 2 = 0

end A056.OTHamiltonJacobiSpec
