import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HardyWhitney
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set TopologicalSpace ExpandedFA.Distributions ExpandedFA.PartIV.HardyWhitney
open scoped ContDiff
namespace JointAnalysis.AN11

/-- The last coordinate is vertical. We allow any continuous height function,
in particular every globally Lipschitz one. -/
def exteriorCubesType : Prop :=
  ∀ n : ℕ, ∃ (C : ℝ) (A : ℕ → ℝ), 0 < C ∧ (∀ k, 0 < A k) ∧
    ∀ a : Domain n → ℝ, Continuous a →
    let height := fun x : Domain (n+1) => a (fun i => x i.castSucc)
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm
    let graph := E '' {x | x (Fin.last n) = height x}
    ∃ (U : Opens (Domain (n+1))) (S : Set (DyadicCube (n+1)))
      (φ : S → Domain (n+1) → ℝ),
      (U : Set _) = {x | x (Fin.last n) < height x} ∧
      CubeGeometry U S ∧
      (∀ Q : S, {R : S | (Q.val.star ∩ R.val.star).Nonempty}.Finite ∧
        {R : S | (Q.val.star ∩ R.val.star).Nonempty}.ncard ≤ 30 ^ (n+1)) ∧
      (∀ Q : S, ∀ x ∈ Q.val.star,
        9 * Q.val.side ≤ Metric.infDist (E x) graph ∧
        Metric.infDist (E x) graph ≤ C * Q.val.side) ∧
      (∀ Q, ContDiff ℝ ∞ (φ Q) ∧ tsupport (φ Q) ⊆ Q.val.star ∧ ∀ x, 0 ≤ φ Q x) ∧
      (∀ x ∈ U, ∑ᶠ Q, φ Q x = 1) ∧
      (∀ Q k x, ‖iteratedFDeriv ℝ k (φ Q) x‖ ≤ A k * Q.val.side ^ (-(k : ℤ)))

end JointAnalysis.AN11
