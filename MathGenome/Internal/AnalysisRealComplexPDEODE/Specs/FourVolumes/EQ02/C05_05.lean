import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_02
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set Metric Matrix
namespace FourVolumes.EQ02.C05_05
open C05_02

def perturbationType : Prop :=
  ∀ {n : ℕ} (A : Mat ℝ n) (g : ℝ → V ℝ n → V ℝ n) (r : ℝ), 0 < r →
    ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ ball 0 r) →
    (∀ t ≥ 0, g t 0 = 0) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ≥ 0, ∀ x, ‖x‖ < δ → ‖g t x‖ ≤ ε * ‖x‖) →
    RealHurwitz A →
    UniformlyLocallyExponentiallyStable (Ici 0 ×ˢ ball 0 r)
      (fun t x => toEuclideanLin A x + g t x)

def autonomousType : Prop :=
  ∀ {n : ℕ} (Ω : Set (V ℝ n)) (f : V ℝ n → V ℝ n) (A : Mat ℝ n),
    IsOpen Ω → 0 ∈ Ω → ContDiffOn ℝ 1 f Ω → f 0 = 0 →
    (fderiv ℝ f 0).toLinearMap = toEuclideanLin A →
    (∀ s ≥ 0, LocallyExponentiallyStableAt (Ici 0 ×ˢ Ω) (fun _ => f) s ↔
      RealHurwitz A) ∧
    (UniformlyLocallyExponentiallyStable (Ici 0 ×ˢ Ω) (fun _ => f) ↔ RealHurwitz A)

end FourVolumes.EQ02.C05_05
