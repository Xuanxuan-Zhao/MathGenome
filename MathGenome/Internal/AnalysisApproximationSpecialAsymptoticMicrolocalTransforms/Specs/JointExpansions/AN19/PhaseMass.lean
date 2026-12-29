import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiPairing
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace JointExpansions.AN19.PhaseMass
variable {d : ℕ}

/-- The amplitude a is already localized (χ f). -/
def wave (a : E d → ℂ) (φ : E d → ℝ) (h : SemiParam) (x : E d) :=
  a x * Complex.exp (Complex.I * (φ x / h.val : ℝ))

def separated (a : E d → ℂ) (φ : E d → ℝ) (c : ℝ) (ξ : E d) :=
  ∀ x ∈ tsupport a, c * rho ξ ≤ ‖gradient φ x - ξ‖

def Expected.localization : Prop :=
  ∀ {d : ℕ} (a : E d → ℂ) (φ : E d → ℝ),
  ContDiff ℝ ∞ a → HasCompactSupport a →
  (∀ x ∈ tsupport a, ContDiffAt ℝ ∞ φ x) →
  (∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ h : SemiParam, ∀ ξ : E d, separated a φ c ξ →
      ‖semiFourier h (wave a φ h) ξ‖ ≤
        C * h.val ^ ((N : ℝ) - d / 2) / rho ξ ^ N) ∧
  (∀ ψ : E d → ℂ, Measurable ψ → (∃ B : ℝ, ∀ ξ, ‖ψ ξ‖ ≤ B) →
    (∃ c : ℝ, 0 < c ∧ ∀ ξ, ψ ξ ≠ 0 → separated a φ c ξ) →
    ∀ K : ℕ, ∃ C : ℝ, ∀ h : SemiParam,
      eLpNorm (fun ξ => ψ ξ * semiFourier h (wave a φ h) ξ) 2 volume ≤
        ENNReal.ofReal (C * h.val ^ K)) ∧
  (a ≠ 0 → ∀ ψ : E d → ℂ, Measurable ψ → (∃ B : ℝ, ∀ ξ, ‖ψ ξ‖ ≤ B) →
    (∀ x ∈ tsupport a, ∀ᶠ ξ in 𝓝 (gradient φ x), ψ ξ = 1) →
    ∃ m δ : ℝ, 0 < m ∧ 0 < δ ∧ ∀ h : SemiParam, h.val < δ →
      ENNReal.ofReal m ≤ eLpNorm (fun ξ => ψ ξ * semiFourier h (wave a φ h) ξ) 2 volume)
end JointExpansions.AN19.PhaseMass
