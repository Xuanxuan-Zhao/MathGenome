import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace JointExpansions.AN16.Expected

def mellinScaling : Prop := ∀ (f : ℝ → ℂ) (s : ℂ) (r : ℝ), 0 < r →
  (MellinMem s.re 1 (fun x => f (r*x)) ↔ MellinMem s.re 1 f) ∧
  mellinTransform (fun x => f (r*x)) s = (r : ℂ) ^ (-s) * mellinTransform f s

def mellinPowerShift : Prop := ∀ (f : ℝ → ℂ) (s a : ℂ),
  (MellinMem s.re 1 (fun x => (x : ℂ) ^ a * f x) ↔ MellinMem (s+a).re 1 f) ∧
  mellinTransform (fun x => (x : ℂ) ^ a * f x) s = mellinTransform f (s+a)

def mellinEuler : Prop := ∀ (f : ℝ → ℂ) (s : ℂ),
  (∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) →
  MellinMem s.re 1 f → MellinMem s.re 1 (fun x => (x : ℂ) * deriv f x) →
  mellinTransform (fun x => (x : ℂ) * deriv f x) s = -s * mellinTransform f s

def mellinHigher : Prop := ∀ (f : ℝ → ℂ) (s : ℂ) (m : ℕ),
  (∀ k ≤ m, MellinMem s.re 1 (fun x => (x : ℂ)^k * iteratedDeriv k f x)) →
  (∀ k < m, ∀ a b : ℝ, 0 < a → a ≤ b →
    AbsolutelyContinuousOnInterval (iteratedDeriv k f) a b) →
  mellinTransform (fun x => (x : ℂ)^m * iteratedDeriv m f x) s =
    (-1 : ℂ)^m * (∏ k ∈ Finset.range m, (s + (k : ℂ))) * mellinTransform f s

end JointExpansions.AN16.Expected
