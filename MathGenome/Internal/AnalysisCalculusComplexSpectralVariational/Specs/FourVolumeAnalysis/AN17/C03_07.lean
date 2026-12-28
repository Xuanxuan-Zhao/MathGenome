import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FourVolumeAnalysis.AN17.C03_07

noncomputable def dual (q : ℝ) : EReal :=
  ⨅ x : ℝ, ((q * x ^ 2 - x : ℝ) : EReal)

def finiteOptimumSpec : Prop :=
  (∀ x : ℝ, x ^ 2 ≤ 0 ↔ x = 0) ∧
  IsLeast ((fun x : ℝ => -x) '' {x : ℝ | x ^ 2 ≤ 0}) 0 ∧
  (∀ q : ℝ, 0 < q → dual q = ((-1 / (4 * q) : ℝ) : EReal)) ∧
  dual 0 = ⊥ ∧
  (⨆ q : ℝ, ⨆ _ : 0 ≤ q, dual q) = 0 ∧
  (∀ q : ℝ, 0 ≤ q → dual q < 0) ∧
  HasDerivAt (fun x : ℝ => -x) (-1) 0 ∧
  HasDerivAt (fun x : ℝ => x ^ 2) 0 0 ∧
  ¬ ∃ q : ℝ, 0 ≤ q ∧
    deriv (fun x : ℝ => -x) 0 + q * deriv (fun x : ℝ => x ^ 2) 0 = 0

end FourVolumeAnalysis.AN17.C03_07
