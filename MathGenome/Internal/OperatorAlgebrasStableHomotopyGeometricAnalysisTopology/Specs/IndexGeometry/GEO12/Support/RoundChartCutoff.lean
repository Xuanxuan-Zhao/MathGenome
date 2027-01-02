import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SharpSobolev

open MeasureTheory
open scoped ContDiff
open IndexGeometry.GEO12.Conformal

namespace Specs.IndexGeometry.GEO12.RoundChartCutoff

def estimates : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ b : E n → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
    (∀ x, x ⬝ᵥ x ≤ 1 → b x = 1) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : E n → ℝ) (D : E n → E n), chartH1 u D →
      let S := {x : E n | x ⬝ᵥ x ≤ 1}
      let H := fun x => (a n * (D x ⬝ᵥ D x) / omega x ^ 2 +
        (n : ℝ) * (n - 1 : ℝ) * u x ^ 2) * omega x ^ n
      let F := fun x => |u x| ^ p n * omega x ^ n
      let T := fun x i => b x * D x i + fderiv ℝ b x (Pi.single i 1) * u x
      IntegrableOn H S volume ∧
      (Integrable (fun x => |b x * u x| ^ p n) volume →
        IntegrableOn F S volume ∧
        (∫ x in S, F x) ≤ (2 : ℝ)^n * ∫ x, |b x * u x| ^ p n) ∧
      ∀ x, T x ⬝ᵥ T x ≤ K * H x

end Specs.IndexGeometry.GEO12.RoundChartCutoff
