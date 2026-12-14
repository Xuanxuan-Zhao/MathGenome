import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ginv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.ZGammaSpec

noncomputable section

def gammaProductLimitStatement : Prop :=
  ∀ z : ℂ, 0 < z.re →
    Tendsto (fun n : ℕ => (n : ℂ) ^ z * (n.factorial : ℂ) /
      ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) atTop (𝓝 (Complex.Gamma z))

def reciprocalGammaEntireStatement : Prop :=
  Differentiable ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) ∧
    ∀ z : ℂ, (Complex.Gamma z)⁻¹ = 0 ↔ ∃ n : ℕ, z = -(n : ℂ)

def reciprocalGammaGrowthStatement : Prop :=
  ∀ a b : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (C * (1 + |z.im| * Real.log (2 + |z.im|)))

def gammaRatioStatement : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 1 ≤ C ∧
    ∀ a b t : ℝ, |a| ≤ R → |b| ≤ R → 1 ≤ |t| →
      C⁻¹ * (1 + |t|) ^ (a - b) ≤
          ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) /
            Complex.Gamma ((b : ℂ) + (t : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) /
        Complex.Gamma ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (1 + |t|) ^ (a - b)

/-- The factor (G_0(1/2+s)/G_0(1/2-s)), with reciprocals continued across their zeros. -/
def reflectionFactor (s : ℂ) : ℂ :=
  Complex.Gamma (5 / 6 + s) * Complex.Gamma (7 / 6 + s) *
    (Complex.Gamma (5 / 6 - s))⁻¹ * (Complex.Gamma (7 / 6 - s))⁻¹

def reflectionFactorType := ℂ → ℂ

/-- Integrand for the positively oriented vertical integral, before the factor (1/(2π)). -/
def sharpIntegrand (V : ℝ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  reflectionFactor s * GinvSpec.mellinTransform V (-s) * (x : ℂ) ^ (-s)

/-- The reflected test on the vertical line (Re s=1). -/
def sharp (V : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, sharpIntegrand V x (1 + (t : ℂ) * Complex.I)

def sharpType := (ℝ → ℂ) → ℝ → ℂ

def sharpConvergentStatement : Prop :=
  ∀ V : ℝ → ℂ, GinvSpec.IsMellinTest V → ∀ x : ℝ, 0 < x →
    Complex.VerticalIntegrable (sharpIntegrand V x) 1

/-- The equivalent C^40 bound with a common bound K for the derivatives of orders 0 through 40. -/
def sharpEstimateStatement : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, 0 < C ∧
    ∀ V : ℝ → ℂ, GinvSpec.IsMellinTest V → tsupport V ⊆ Icc a b →
      ∀ K : ℝ, 0 ≤ K → (∀ j : ℕ, j ≤ 40 → ∀ x : ℝ, ‖iteratedDeriv j V x‖ ≤ K) →
        ContDiffOn ℝ 6 (sharp V) (Ioi 0) ∧
        ∀ i : ℕ, i ≤ 6 → ∀ x : ℝ, 0 < x →
          ‖(fun f : ℝ → ℂ => fun y : ℝ => y • deriv f y)^[i] (sharp V) x‖ ≤
            C * K / (1 + x) ^ 6

end

end LocalUniformity.ZGammaSpec
