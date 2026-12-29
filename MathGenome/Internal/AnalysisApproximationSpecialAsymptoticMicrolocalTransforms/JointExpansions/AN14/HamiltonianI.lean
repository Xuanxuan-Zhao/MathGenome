import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HamiltonianI
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

namespace JointExpansions.AN14

/-- The Hamiltonian for the first Painlevé equation. -/
noncomputable def hamiltonianI (t q p : ℂ) : ℂ :=
  Specs.JointExpansions.AN14.hamiltonianI t q p

/-- At each regular point of a solution, the total derivative of H is −q. -/
theorem hasDerivAt_hamiltonianI {q p : ℂ → ℂ} {t : ℂ}
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (6 * q t ^ 2 + t) t) :
    HasDerivAt (fun s => hamiltonianI s (q s) (p s)) (-q t) t := by
  have h := (((hp.pow 2).div_const 2).sub ((hq.pow 3).const_mul 2)).sub
    ((hasDerivAt_id' t).mul hq)
  convert h using 1
  · rfl
  · norm_num
    <;> ring

end JointExpansions.AN14
