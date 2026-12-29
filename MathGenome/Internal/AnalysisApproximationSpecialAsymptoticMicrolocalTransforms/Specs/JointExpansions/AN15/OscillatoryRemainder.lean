import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter Set Asymptotics
open scoped Topology ContDiff

def Specs.JointExpansions.AN15.oscillatoryRemainder : Prop :=
  ∀ (α : ℝ) (k : ℕ) (r : ℝ → ℂ), 0 < α → α < k →
    ContDiffOn ℝ ∞ r (Ioi 0) → (∀ᶠ t in atTop, r t = 0) →
    (∀ j : ℕ, j ≤ k → iteratedDeriv j r =O[𝓝[>] 0] (fun t : ℝ => t ^ (α - 1 - j))) →
    ∀ s : ℝ, |s| = 1 →
      (fun L : ℝ => ∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (s : ℂ) * L * t) * r t) =O[atTop]
          (fun L : ℝ => L ^ (-α))
