import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LaplacianKernel
import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
open MeasureTheory FourierTransform
open scoped ContDiff
namespace A056.HessianMultiplier
open LaplacianKernel

abbrev L₂ (m : ℕ) := Lp ℂ 2 (volume : Measure (E m))
variable {m : ℕ}

def partialC (i : Fin m) (g : E m → ℂ) (x : E m) := fderiv ℝ g x (axis i)

def potential (g : E m → ℂ) (x : E m) := ∫ y, Γ m y • g (x - y)

def w (j k : Fin m) (g : E m → ℂ) := partialC j (partialC k (potential g))

def symbol (j k : Fin m) (ξ : E m) : ℂ := ↑(ξ j * ξ k / ‖ξ‖ ^ 2 : ℝ)

def testFacts : Prop := ∀ {m : ℕ} (j k : Fin m) (g : E m → ℂ),
  ContDiff ℝ ∞ g → HasCompactSupport g →
  ContDiff ℝ ∞ (w j k g) ∧ MemLp (w j k g) 2 volume ∧
  (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x : E m, R < ‖x‖ →
    ‖w j k g x‖ ≤ C / ‖x‖ ^ m) ∧
  ∀ x, (∑ i : Fin m, partialC i (partialC i (w j k g)) x) = partialC j (partialC k g) x

def multiplier : Prop := ∀ {m : ℕ} (j k : Fin m),
  ∃ T : L₂ m →L[ℂ] L₂ m, ‖T‖ ≤ 1 ∧
    (∀ f : L₂ m, ∀ᵐ ξ ∂volume, 𝓕 (T f) ξ = symbol j k ξ * 𝓕 f ξ) ∧
    (∀ (g : E m → ℂ) (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g)
      (hg : MemLp g 2 volume), ⇑(T (hg.toLp g)) =ᵐ[volume] w j k g) ∧
    (m = 1 → ∀ f, T f = f)
end A056.HessianMultiplier
