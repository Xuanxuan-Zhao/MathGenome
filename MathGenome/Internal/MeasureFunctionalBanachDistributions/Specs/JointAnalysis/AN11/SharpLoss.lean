import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PowerModel

noncomputable section
open MeasureTheory FourierTransform Filter
open scoped ENNReal Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
namespace Specs.JointAnalysis.AN11.SharpLoss
open Diagonal PowerModel

/-- The compact Fourier support of A avoids a neighborhood of zero,
so it lies in a fixed annulus. -/
def sharpLossType : Prop :=
  ∀ {n : ℕ} {a : Axis (n+1)} {γ s ε : ℝ} {p q : ℝ≥0∞}
    {φ : ℕ → Symbol (n+1)} {ψ : ℕ → Symbol n},
    besovRange a γ p q → sigma a γ p < s → 0 < ε →
    Admissible a φ → Admissible (tangentialAxis a) ψ →
    ∃ (A : Test n) (η : SchwartzMap ℝ ℂ) (f : ℕ → Test (n+1)) (g : ℕ → Test n)
      (C c : ℝ), A ≠ 0 ∧ HasCompactSupport (fun ξ => (𝓕 A) ξ) ∧
      (∀ᶠ ξ in 𝓝 0, (𝓕 A) ξ = 0) ∧ η 0 = 1 ∧ HasCompactSupport (fun ξ => (𝓕 η) ξ) ∧
      0 < C ∧ 0 < c ∧ ∀ j : ℕ,
      (∀ y, g j y = A (dilation (tangentialAxis a) (2^j) y)) ∧
      (∀ x, f j x = g j (tangential x) * η (((2 : ℝ)^j) ^ a (Fin.last n) * vertical x)) ∧
      (∀ y, slice (f j) y = g j y) ∧
      let u := blockFun φ (f j : WeakTempered (n+1))
      let v := blockFun ψ (g j : WeakTempered n)
      let t := s - sigma a γ p + ε
      let U := ENNReal.ofReal C * factor (s - (Q a + γ * a (Fin.last n)) / p.toReal) j
      let L := ENNReal.ofReal c * factor (t - (Q a - a (Fin.last n)) / p.toReal) j
      bSize (weight γ) s p q u ≤ U ∧ L ≤ bSize 1 t p q v ∧
      (p < ∞ → fSize (weight γ) s p q u ≤ U ∧ L ≤ bSize 1 t p p v)

end Specs.JointAnalysis.AN11.SharpLoss
