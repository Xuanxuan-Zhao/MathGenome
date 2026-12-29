import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FrameIntegrals

noncomputable section
open JointExpansions.AN19
namespace JointExpansions.AN16.C05_01.Expected

def hyperplaneSymmetry : Prop :=
  ∀ {n : ℕ} (_ : 2 ≤ n) (f : SchwartzMap (E n) ℂ) (v : Direction n) (s : ℝ),
    R f (-v) (-s) = R f v s

def lineSymmetry : Prop :=
  ∀ {n : ℕ} (_ : 2 ≤ n) (f : SchwartzMap (E n) ℂ) (v : Direction n) (y : perp v),
    ∃ z : perp (-v), z.val = y.val ∧ X f (-v) z = X f v y

def planar : Prop :=
  ∀ (f : SchwartzMap (E 2) ℂ) (v : Direction 2),
    (∃ w : Direction 2, w.val ∈ perp v) ∧
    ∀ w : Direction 2, w.val ∈ perp v →
      (Submodule.span ℝ {v.val} = perp w) ∧
      (∀ y : perp v, ∃ s : ℝ, y.val = s • w.val) ∧
      ∀ (y : perp v) (s : ℝ), y.val = s • w.val → X f v y = R f w s

def dimensions : Prop :=
  ∀ {n : ℕ}, 2 < n → ∀ v w : Direction n,
    Module.finrank ℝ (perp w) = n - 1 ∧
    Module.finrank ℝ (Submodule.span ℝ {v.val}) = 1

def uniformData : Prop :=
  ∀ {n : ℕ} (_ : 2 ≤ n) (f : SchwartzMap (E n) ℂ),
    uniformSchwartzHyperplane (R f) ∧ uniformSchwartzLine (X f)

end JointExpansions.AN16.C05_01.Expected
