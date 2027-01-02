import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreTubes

open scoped ContDiff
namespace IndexGeometry.TOP08.OpenCore
open CoreSpec OpenCoreSpec

def normalTurnStatement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ L : (ℝ × E k) ≃L[ℝ] E (k+1),
    ∃ K : E k ≃L[ℝ] E k, ∀ b : ℝ, 0 < b →
    ∃ A : ℝ → E (k+1) →L[ℝ] (ℝ × E k),
      ContDiff ℝ ∞ A ∧ (∀ t, Function.Injective (A t)) ∧
      (∀ t : ℝ, t ≤ 3/5 → ∀ v, A t v = L.symm v) ∧
      (∀ t : ℝ, 4/5 ≤ t → ∀ v, A t v =
        (v 0 / 4, (b/4) • K (WithLp.toLp 2 (fun i : Fin k => v i.succ))))

end IndexGeometry.TOP08.OpenCore
