import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PeetreIntegral

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered)
namespace Specs.JointAnalysis.AN11.Peetre
open Diagonal ScaledKernels

/-- The local inequality raised to p and cleared of the weight denominator. -/
def localType : Prop := ∀ {d : ℕ} {a : Axis d} {w : Euclidean d → ℝ} {p r : ℝ},
  0 < r → r < p → Ah a (p/r) w →
  ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ x s, 0 < s →
    let B := box a x s
    0 < weighted w B ∧ weighted w B < ∞ ∧
    (∀ g : Euclidean d → ℂ, AEMeasurable g volume →
      (∫⁻ u, ENNReal.ofReal (‖g u‖ ^ r) ∂cond volume B) ^ (p/r) * weighted w B ≤
        K * (∫⁻ u in B, ‖g u‖ₑ ^ p ∂weighted w)) ∧
    ∀ E, MeasurableSet E → E ⊆ B →
      (volume E / volume B) ^ (p/r) * weighted w B ≤ K * weighted w E

def growthType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {w : Euclidean d → ℝ} {p r : ℝ}, 0 < r → r < 1 → r < p → Ah a (p/r) w →
  ∀ C₀ b : ℝ, Q a / r < b →
  ∃ C D : ℝ≥0∞, C < ∞ ∧ D < ∞ ∧ ∀ (j : ℕ) (u : WeakTempered d),
    Supported u {ξ | rho a ξ ≤ C₀ * 2^j} →
    ∀ g, Represents u g → MemLp g (ENNReal.ofReal p) (weighted w) →
    ∀ x, maximalRatio a j b g x < ∞ ∧
      ‖g x‖ₑ ≤ C * ((weighted w (box a x (1 / 2^j))) ^ (1/p))⁻¹ *
        eLpNorm g (ENNReal.ofReal p) (weighted w) ∧
      ‖g x‖ₑ ≤ D * ENNReal.ofReal (((2 : ℝ)^j)^(Q a/r) * (2 + rho a x)^(Q a/r)) *
        eLpNorm g (ENNReal.ofReal p) (weighted w)
end Specs.JointAnalysis.AN11.Peetre
