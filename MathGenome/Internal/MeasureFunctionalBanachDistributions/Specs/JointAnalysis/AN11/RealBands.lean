import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RealCouple
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Arrays

noncomputable section
open MeasureTheory JointAnalysis.AN11
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
namespace Specs.JointAnalysis.AN11.RealBands

def grid (D : ℝ) (k : ℤ) := (2 : ℝ) ^ (-(k : ℝ) * D)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def comparisonType : Prop :=
  ∀ (D θ : ℝ) (q : ℝ≥0∞), 0 < D → 0 < θ → θ < 1 → 1 ≤ q →
  ∃ a b : ℝ≥0∞, 0 < a ∧ a < ∞ ∧ 0 < b ∧ b < ∞ ∧
    ∀ {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
      [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      (C : RealCouple ℂ V X Y) (f : V),
      let N := eLpNorm (fun k : ℤ => C.profile θ f (grid D k)) q Measure.count
      a * N ≤ C.size θ q f ∧ C.size θ q f ≤ b * N

def endpoint {d : ℕ} (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞)
    (i : X →ₗ[ℂ] Tempered.Distribution d) : Prop :=
  (∀ x, inhomogeneousBesovNorm r s p q (i x) = ‖x‖ₑ) ∨
  (p < ∞ ∧ ∀ x, inhomogeneousTriebelLizorkinNorm r s p q (i x) = ‖x‖ₑ)

def lowerType : Prop :=
  ∀ {d : ℕ} (r : InhomogeneousResolution d) (s₀ s₁ θ : ℝ) (p q₀ q₁ q : ℝ≥0∞),
  s₀ < s₁ → 0 < θ → θ < 1 → 1 ≤ p → 1 ≤ q₀ → 1 ≤ q₁ → 1 ≤ q →
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : RealCouple ℂ (Tempered.Distribution d) X Y),
  endpoint r s₀ p q₀ C.left → endpoint r s₁ p q₁ C.right →
  ∀ f, let s := (1-θ)*s₀ + θ*s₁
       let u := fun k : ℤ => C.profile θ f (grid (s₁-s₀) k)
       (∀ j : ℕ, dyadicWeight s j * eLpNorm (inhomogeneousBlockFun r j f) p volume ≤ u j) ∧
       inhomogeneousBesovNorm r s p q f ≤ eLpNorm u q Measure.count
end Specs.JointAnalysis.AN11.RealBands
