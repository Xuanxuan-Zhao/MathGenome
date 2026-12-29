import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GaussianUniqueness
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FlatData

noncomputable section
open scoped ContDiff
namespace FourVolumes.EQ01.Tychonoff
open Spatial.Spec

def term (l p k : ℕ) (z : ℝ × ℝ) : ℝ :=
  if p ≤ 2*k then iteratedDeriv (k+l) flatData z.1 *
    (z.2^(2*k-p) / ((2*k-p).factorial : ℝ)) else 0

def U (l p : ℕ) (z : ℝ × ℝ) := ∑' k, term l p k z

def result : Prop :=
  GaussianUniqueness.Spec.uniqueness ∧
  (∀ l p : ℕ, ∀ R : ℝ, 1 ≤ R →
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k (z : ℝ × ℝ), |z.2| ≤ R → |term l p k z| ≤ b k) ∧
  ∀ {n : ℕ} (hn : 1 ≤ n),
    ∃ u : ℝ → Space n → ℝ,
      (∀ t x, u t x = U 0 0 (t, x ⟨0,hn⟩)) ∧
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (laplacian (u t) x) t) ∧
      (∀ x, u 0 x = 0) ∧ ∀ t, 0 < t → 0 < u t 0

end FourVolumes.EQ01.Tychonoff
