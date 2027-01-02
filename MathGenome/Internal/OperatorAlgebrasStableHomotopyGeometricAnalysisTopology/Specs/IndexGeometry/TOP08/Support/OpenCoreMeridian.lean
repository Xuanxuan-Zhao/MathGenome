import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreTubes
open Filter

open scoped ContDiff
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec

def meridianStatement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ b c d : ℝ, 0 < b → b < 1/4 → 0 < c → c < d → d < 1-2*b →
  ∃ (F : E k × ℝ → ℝ × E k) (r s : ℝ),
    1/2 < r ∧ r < s ∧ s < 1 ∧
    (∀ p, ContDiffAt ℝ ∞ F p) ∧
    (∀ y : E k, ‖y‖ = 1/2 → ∀ᶠ p in nhds (y,(0 : ℝ)),
      F p = (p.2, (-(4*‖p.1‖^2)⁻¹ : ℝ) • p.1)) ∧
    (∀ᶠ R : ℝ in nhds 1, ∀ y : E k, ‖y‖ = R → ∀ v : ℝ, |v| ≤ 1/2 →
      F (y,v) = (1-b*(1+v)*(1-‖y‖^2)/(1+‖y‖^2),
        -(2*b*(1+v)/(1+‖y‖^2)) • y)) ∧
    Set.InjOn (fun y => F (y,0)) {y | 1/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1} ∧
    ∀ y : E k, 1/2 ≤ ‖y‖ → ‖y‖ ≤ 1 →
      Function.Injective (fderiv ℝ F (y,0)) ∧
      0 ≤ (F (y,0)).1 ∧ (F (y,0)).1 ≤ 1 ∧
      ((F (y,0)).1 = 1 ↔ ‖y‖ = 1) ∧
      0 < ‖(F (y,0)).2‖ ∧ ‖(F (y,0)).2‖ ≤ 1/2 ∧
      (‖(F (y,0)).2‖ = 1/2 ↔ ‖y‖ = 1/2) ∧
      (0 < (F (y,0)).1 → ‖(F (y,0)).2‖ ≤ b) ∧
      (r ≤ ‖y‖ → c ≤ (F (y,0)).1) ∧ (‖y‖ ≤ s → (F (y,0)).1 ≤ d)

end IndexGeometry.TOP08.OpenCore
