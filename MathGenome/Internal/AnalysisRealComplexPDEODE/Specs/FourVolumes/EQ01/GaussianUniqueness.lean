import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set
namespace FourVolumes.EQ01.GaussianUniqueness.Spec
open FourVolumes.EQ01.Spatial.Spec

/-- Only existence of the classical derivatives is needed in the open strip. -/
def solution {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (T : ℝ) (u : ℝ → Space n → 𝕜) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ∀ x,
    HasDerivAt (fun s => u s x) (laplacian (u t) x) t ∧
    DifferentiableAt ℝ (u t) x ∧
    ∀ i : Fin n, DifferentiableAt ℝ (multiPartial (u t) {i}) x) ∧
  ∃ M a : ℝ, 0 ≤ M ∧ 0 ≤ a ∧
    ∀ t ∈ Ioo 0 T, ∀ x, ‖u t x‖ ≤ M * Real.exp (a * ‖x‖ ^ 2)

/-- EQ01-C03-09, uniqueness for real and complex heat solutions. -/
def uniqueness : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {𝕜 : Type} [RCLike 𝕜] {T : ℝ}, 0 < T →
    ∀ u v : ℝ → Space n → 𝕜, solution T u → solution T v →
    (∀ x, u 0 x = v 0 x) → ∀ t ∈ Icc 0 T, ∀ x, u t x = v t x

end FourVolumes.EQ01.GaussianUniqueness.Spec
