import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_CUBIC_DIVISION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RayEstimate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RayMoments
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch04.HomotopyIntegrals

noncomputable section
open MeasureTheory Complex Set Metric D12Complex
open Specs.JointExpansions.AN15 (rayIntegral cubicPhase)
open Specs.JointExpansions.AN15.Division
namespace JointExpansions.AN15.Contour
open Airy Rays

abbrev Amp := ℂ × ℂ → ℂ
abbrev Coeff := ℕ → ℂ → ℂ

def localInt (a : Amp) (ρ L z : ℝ) :=
  rayIntegral ρ (fun t => factor L z t * a (t,z))

def term (A B : Coeff) (j : ℕ) (L z : ℝ) : ℂ :=
  let w : ℂ := ↑(L ^ (2/3 : ℝ) * z)
  A j z * (2 * Real.pi * I * ↑(L ^ (-1/3 : ℝ)) * Ai w) +
  B j z * (-2 * Real.pi * I * ↑(L ^ (-2/3 : ℝ)) * deriv Ai w)

def series (A B : Coeff) (N : ℕ) (L z : ℝ) :=
  ∑ j ∈ Finset.range N, (-(L : ℂ)⁻¹)^j * term A B j L z

def scale (N : ℕ) (L z : ℝ) := weight L z * L ^ (-(N : ℝ) - 1/3)

def Expansion : Prop :=
  ∀ (a : Amp) (R η ρ δ : ℝ), AnalyticOnNhd ℂ a (domain R η) →
  0 < ρ → ρ < R → 0 < δ → δ < min η (ρ^2/100) →
  ∃ (d : ℝ) (f : ℕ → Amp) (A B : Coeff) (H : ℕ → Amp),
    δ < d ∧ d ≤ η ∧ d < R^2 ∧ f 0 = a ∧
    (∀ j, AnalyticOnNhd ℂ (f j) (domain R d) ∧
      step R d (f j) (A j) (B j) (H j) ∧
      ∀ p, f (j+1) p = deriv (fun t => H j (t,p.2)) p.1) ∧
    ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 < C ∧ ∀ L z : ℝ, 1 ≤ L → |z| ≤ δ →
      ‖localInt a ρ L z - series A B N L z‖ ≤ C * scale N L z

open scoped unitInterval in
def Deforms (Ω : Set ℂ) (γ τ : PiecewiseC1Path) : Prop :=
  γ.trace ⊆ Ω ∧ τ.trace ⊆ Ω ∧ ∃ H : C(I × I, ℂ), (∀ p, H p ∈ Ω) ∧
    (∀ t : I, H (0,t) = γ (γ.path.a + (γ.path.b - γ.path.a) * (t : ℝ))) ∧
    (∀ t : I, H (1,t) = τ (τ.path.a + (τ.path.b - τ.path.a) * (t : ℝ))) ∧
    (∀ s : I, H (s,0) = γ.path.source) ∧ (∀ s : I, H (s,1) = γ.path.target)

def OnRays (ρ : ℝ) (t : ℂ) : Prop :=
  ∃ r ∈ Icc 0 ρ, t = (r:ℂ)*uPlus ∨ t = (r:ℂ)*uMinus

def Transfer : Prop :=
  ∀ (a : Amp) (ρ L z : ℝ) (D : ℂ) (Ω : Set ℂ) (φ b X : ℂ → ℂ)
    (γ τ : PiecewiseC1Path), 0 < ρ → HolomorphicOn Ω φ → HolomorphicOn Ω b →
    Deforms Ω γ τ → τ.path.a = -ρ → τ.path.b = ρ →
    (∀ r ∈ Icc 0 ρ, τ r = X (r * uPlus) ∧ τ (-r) = X (r * uMinus)) →
    (∀ t : ℂ, OnRays ρ t → AnalyticAt ℂ X t ∧ φ (X t) = D + cubicPhase z t ∧
      a (t,z) = b (X t) * deriv X t) →
    let J := γ.integral (fun x => exp (L * φ x) * b x)
    J = exp (L * D) * localInt a ρ L z ∧
    ∀ (S : ℂ) (E : ℝ), ‖localInt a ρ L z - S‖ ≤ E →
      ‖J - exp (L * D) * S‖ ≤ Real.exp (L * D.re) * E

/-- On a parameter space for the exterior, v is the complex velocity.
The bound integrates the absolute amplitude against arc length. -/
def Exterior : Prop :=
  ∀ (T : Type) (_ : MeasurableSpace T) (μ : Measure T) (φ b v : T → ℂ)
    (L z M g : ℝ) (D : ℂ), 1 ≤ L → 0 < g →
  Integrable (fun x => ‖b x‖ * ‖v x‖) μ → (∫ x, ‖b x‖ * ‖v x‖ ∂μ) ≤ M →
  (∀ᵐ x ∂μ, (φ x).re ≤ D.re - 2 * max z 0 ^ (3/2 : ℝ) / 3 - g) →
    ‖∫ x, exp (L * φ x) * b x * v x ∂μ‖ ≤
      M * Real.exp (L * D.re) * weight L z * Real.exp (-g * L)

end JointExpansions.AN15.Contour
