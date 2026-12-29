import Mathlib.Basic.Real.Sign
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.FixedStep
open Set FourVolumes.EQ02
open scoped Matrix.Norms.Operator
namespace Specs.FourVolumes.EQ02.C05_11

def linear : Prop := FixedStep.stability_iff

def perturbation : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) 𝕂)
    (U : Set (ℝ × EuclideanSpace 𝕂 (Fin n)))
    (g : ℝ → EuclideanSpace 𝕂 (Fin n) → EuclideanSpace 𝕂 (Fin n))
    (C α b R : ℝ), ContinuousOn A (Ici 0) →
    RelativelyOpenDomain (Ici 0) U → ContinuousOn (Function.uncurry g) U →
    0 < C → 0 < α → 0 < R → C * b < α →
    (∀ s ≥ 0, ∀ t ≥ s, euclideanOperatorNorm (evolution FixedStep.future A t s) ≤
      C * Real.exp (-α * (t - s))) →
    (∀ t ≥ 0, ∀ x, ‖x‖ < R → (t,x) ∈ U ∧ ‖g t x‖ ≤ b * ‖x‖) →
    ∃ r : ℝ, 0 < r ∧ ∀ s ≥ 0, ExponentialEstimateAt U
      (fun t x => Matrix.toEuclideanLin (A t) x + g t x) s r C (α - C * b)

def conjugacy : Prop :=
  ∃ h : (Ioo (-1 : ℝ) 1) ≃ₜ ℝ,
    (∀ x, h x = Real.sign x.val / Real.sqrt (-Real.log |x.val|)) ∧
    h ⟨0, by norm_num⟩ = 0 ∧
    (∀ x t : ℝ, HasDerivAt (fun u => Real.exp (-u) * x) (-(Real.exp (-t) * x)) t ∧
      |Real.exp (-t) * x| = Real.exp (-t) * |x|) ∧
    ∃ F : ℝ → ℝ → ℝ, (∀ y, F y 0 = y) ∧
      (∀ y t, 0 ≤ t → HasDerivAt (F y) (-(F y t)^3 / 2) t) ∧
      (∀ x : Ioo (-1 : ℝ) 1, ∀ t ≥ (0 : ℝ),
        ∃ z : Ioo (-1 : ℝ) 1, z.val = Real.exp (-t) * x.val ∧ h z = F (h x) t) ∧
      ∀ r C α : ℝ, 0 < r → 0 < C → 0 < α →
        ∃ y t : ℝ, |y| < r ∧ 0 ≤ t ∧ C * Real.exp (-α*t) * |y| < |F y t|
end Specs.FourVolumes.EQ02.C05_11
