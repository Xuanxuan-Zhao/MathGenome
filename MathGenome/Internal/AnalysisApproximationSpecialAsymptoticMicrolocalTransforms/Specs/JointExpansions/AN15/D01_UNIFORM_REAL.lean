import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_STATIONARY
open JointExpansions.AN15
open Set MeasureTheory Complex
open scoped ContDiff
open JointExpansions.AN15.Airy
noncomputable section
namespace Specs.JointExpansions.AN15
open Division

def cubicLeading (z L x : ℝ) (v : ℂ) : ℂ :=
  let H : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 2*x
  (↑((2 * Real.pi / L) ^ ((1 : ℝ) / 2) : ℝ) *
    exp (I * L * ↑(realCubicPhase z x) + I * Real.pi * ↑(hessianSignature H) / 4) /
    ↑(Real.sqrt |2*x|)) * v

def uniformRealSpec : Prop :=
  ∀ (R η r Z : ℝ) (a : ℂ × ℂ → ℂ) (χ : ℝ → ℂ),
  0 < r → r < R → 0 ≤ Z → Z < η → Z < r^2 →
  AnalyticOnNhd ℂ a (domain R η) → ContDiff ℝ ∞ χ →
  tsupport χ ⊆ Ioo (-R) R → (∀ t, |t| ≤ r → χ t = 1) →
  ∃ d : ℝ, Z < d ∧ d < η ∧ d < R^2 ∧
  ∃ (f : ℕ → ℂ × ℂ → ℂ) (A B : ℕ → ℂ → ℂ) (H : ℕ → ℂ × ℂ → ℂ),
    f 0 = a ∧ (∀ j : ℕ, AnalyticOnNhd ℂ (f j) (domain R d) ∧
      step R d (f j) (A j) (B j) (H j) ∧
      ∀ p : ℂ × ℂ, f (j+1) p = deriv (fun t => H j (t,p.2)) p.1) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ z L : ℝ, |z| ≤ Z → 1 ≤ L →
      ‖(∫ t : ℝ, exp (I * L * realCubicPhase z t) * (χ t * a (t,z))) -
        ∑ j ∈ Finset.range N, (I / L)^j * airyPair (A j z) (B j z) z L‖ ≤
          C / L^N * L ^ (-1 / 3 : ℝ)) ∧
    ∀ z : ℝ, |z| ≤ Z →
      (0 < z → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
        ‖airyPair (A 0 z) (B 0 z) z L -
          (cubicLeading z L (Real.sqrt z) (a (Real.sqrt z,z)) +
           cubicLeading z L (-Real.sqrt z) (a (↑(-Real.sqrt z),z)))‖ ≤
             C * L ^ (-(1 : ℝ)/2 - 1)) ∧
      (z < 0 → ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
        ‖∫ t : ℝ, exp (I * L * realCubicPhase z t) * (χ t * a (t,z))‖ ≤
          C * L ^ (-(1 : ℝ)/2 - ↑(n+1 : ℕ)))
end Specs.JointExpansions.AN15
