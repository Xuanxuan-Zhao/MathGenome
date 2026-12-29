import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FirstDerivative
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.Sublevel

open Set
namespace Specs.JointExpansions.AN15

def vanDerCorput : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧
  ∀ {A B σ L : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℂ},
    A ≤ B → 0 < σ → 0 < L →
    ContDiffOn ℝ m φ (Icc A B) → ContDiffOn ℝ 1 a (Icc A B) →
    (∀ x ∈ Icc A B, σ ≤ |iteratedDerivWithin m φ (Icc A B) x|) →
    ‖∫ x in A..B, Complex.exp (Complex.I * L * φ x) * a x‖ ≤
      C * (L * σ) ^ (-1 / (m : ℝ)) * (sSup ((fun x => ‖a x‖) '' Icc A B) +
       ∫ x in A..B, ‖derivWithin a (Icc A B) x‖)

def vanDerCorputOne : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {A B σ L : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℂ},
    A ≤ B → 0 < σ → 0 < L →
    ContDiffOn ℝ 2 φ (Icc A B) → ContDiffOn ℝ 1 a (Icc A B) →
    (∀ x ∈ Icc A B, σ ≤ |derivWithin φ (Icc A B) x|) →
    (MonotoneOn (derivWithin φ (Icc A B)) (Icc A B) ∨
      AntitoneOn (derivWithin φ (Icc A B)) (Icc A B)) →
    ‖∫ x in A..B, Complex.exp (Complex.I * L * φ x) * a x‖ ≤
      C * (L * σ)⁻¹ * (sSup ((fun x => ‖a x‖) '' Icc A B) +
       ∫ x in A..B, ‖derivWithin a (Icc A B) x‖)

end Specs.JointExpansions.AN15
