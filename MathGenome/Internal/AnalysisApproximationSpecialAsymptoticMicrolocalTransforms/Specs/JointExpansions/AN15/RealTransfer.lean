import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_NONSTATIONARY
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set MeasureTheory Complex
open scoped ContDiff
noncomputable section
namespace Specs.JointExpansions.AN15.Transfer
open Division

abbrev Family := ℝ → ℝ → ℂ
abbrev Hol := ℂ × ℂ → ℂ
def Xr (X : Hol) (z t : ℝ) := (X (t,z)).re
def jac (X : Hol) (p : ℂ × ℂ) := fderiv ℂ X p (1,0)
def amplitude (X b : Hol) (σ : ℝ) : Hol :=
  fun p => b (X p,p.2) * (σ * jac X p)
def wave (z L t : ℝ) := exp (I * L * realCubicPhase z t)
def rapid (Z : ℝ) (F : Family) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z L : ℝ, |z| ≤ Z → 1 ≤ L → ‖F z L‖ ≤ C / L^n

/-- Bounds in the integration variable only, on the support of the piece. -/
def boundedJets (Z : ℝ) (a f : Family) : Prop :=
  ∀ n : ℕ, ∃ B : ℝ, ∀ z : ℝ, |z| ≤ Z → ∀ x ∈ tsupport (a z),
    ‖iteratedDeriv n (f z) x‖ ≤ B

def diffAmp (X b : Hol) (χ : ℝ → ℂ) (ψ : Family) : Family :=
  fun z t => (ψ z t - χ t) * (b (X (t,z),z) * (|deriv (Xr X z) t| : ℝ))

def exterior (φ a : Family) : Family :=
  fun z L => ∫ x, exp (I * L * φ z x) * a z x

/-- All families are written in the local parameter z = ζ(s).
The original local cutoff κ pulls back to ψ. -/
def localPart (R : ℝ) (X b : Hol) (φ κ : Family) : Family :=
  fun z L => ∫ x in Xr X z '' Ioo (-R) R,
    exp (I * L * φ z x) * (κ z x * b (x,z))

def transfer : Prop :=
  ∀ (R η r r₀ Z : ℝ) (X b : Hol) (A : ℝ → ℝ) (φ κ ψ a : Family) (χ : ℝ → ℂ),
  0 < r → r < R → 0 < r₀ → 0 ≤ Z → Z < η → Z < r^2 → Z < r₀^2 →
  AnalyticOnNhd ℂ X (domain R η) →
  (∀ p ∈ domain R η, AnalyticAt ℂ b (X p,p.2)) →
  (∀ z t : ℝ, |z| < η → |t| < R → X (t,z) = (Xr X z t : ℂ) ∧
    deriv (Xr X z) t ≠ 0) →
  (∀ z : ℝ, |z| ≤ Z → InjOn (Xr X z) (Ioo (-R) R) ∧
    ∀ t : ℝ, |t| < R → φ z (Xr X z t) = (A z + realCubicPhase z t : ℝ) ∧
      κ z (Xr X z t) = ψ z t) →
  ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (-R) R → (∀ t, |t| ≤ r → χ t = 1) →
  (∀ z : ℝ, |z| ≤ Z → ContDiff ℝ ∞ (ψ z) ∧ tsupport (ψ z) ⊆ Ioo (-R) R ∧
    ∀ t, |t| ≤ r₀ → ψ z t = χ t) →
  boundedJets Z (diffAmp X b χ ψ) (diffAmp X b χ ψ) →
  (∃ K : Set ℝ, IsCompact K ∧ ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, |z| ≤ Z →
    ContDiff ℝ ∞ (a z) ∧ tsupport (a z) ⊆ K ∧ ∀ x ∈ tsupport (a z),
      (∀ᶠ y in nhds x, ContDiffAt ℝ ∞ (φ z) y) ∧ (φ z x).im = 0 ∧ c ≤ ‖deriv (φ z) x‖) →
  boundedJets Z a a → boundedJets Z a (fun z => deriv (φ z)) →
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    (∀ z t : ℝ, |z| < η → |t| < R → σ * jac X (t,z) = (|deriv (Xr X z) t| : ℝ)) ∧
    AnalyticOnNhd ℂ (amplitude X b σ) (domain R η) ∧
    (∀ z : ℝ, |z| ≤ Z → ∀ t ∈ tsupport (diffAmp X b χ ψ z),
       r₀^2 - Z ≤ |t^2 - z|) ∧
    rapid Z (fun z L => ∫ t, wave z L t * diffAmp X b χ ψ z t) ∧
    rapid Z (exterior φ a) ∧
    ∃ d : ℝ, Z < d ∧ d < η ∧ d < R^2 ∧
    ∃ (f : ℕ → Hol) (α β : ℕ → ℂ → ℂ) (H : ℕ → Hol),
      f 0 = amplitude X b σ ∧ (∀ j : ℕ, AnalyticOnNhd ℂ (f j) (domain R d) ∧
        step R d (f j) (α j) (β j) (H j) ∧
        ∀ p : ℂ × ℂ, f (j+1) p = deriv (fun t => H j (t,p.2)) p.1) ∧
      ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ z L : ℝ, |z| ≤ Z → 1 ≤ L →
        ‖localPart R X b φ κ z L + exterior φ a z L -
          exp (I * L * A z) * ∑ j ∈ Finset.range N,
            (I / L)^j * airyPair (α j z) (β j z) z L‖ ≤ C / L^N * L ^ (-1 / 3 : ℝ)
end Specs.JointExpansions.AN15.Transfer
