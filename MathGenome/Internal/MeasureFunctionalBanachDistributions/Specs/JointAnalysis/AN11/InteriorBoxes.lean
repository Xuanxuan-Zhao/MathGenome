import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ExteriorCubes

open Set TopologicalSpace ExpandedFA.Distributions ExpandedFA.PartIV.HardyWhitney
open scoped NNReal
namespace JointAnalysis.AN11
noncomputable section

def raisedCube {n : ℕ} (A : ℝ) (Q : DyadicCube (n+1)) : Set (Domain (n+1)) :=
  (fun x : Domain (n+1) => fun i => x i + if i = Fin.last n then A * Q.side else 0)
    '' Q.carrier

/-- One common rectangle per first cube serves every neighbor, so sums over
ordered pairs cost at most the additional neighbor bound from exteriorCubes. -/
def interiorBoxesType : Prop :=
  ∀ (n : ℕ) (L : ℝ≥0), ∃ (A C : ℝ) (N : ℕ), 1 ≤ A ∧ A ≤ C ∧
    ∀ (a : Domain n → ℝ), LipschitzWith L a →
    ∀ (U : Opens (Domain (n+1))) (S : Set (DyadicCube (n+1))),
    let height := fun x : Domain (n+1) => a (fun i => x i.castSucc)
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm
    let graph := E '' {x | x (Fin.last n) = height x}
    (U : Set _) = {x | x (Fin.last n) < height x} →
    CubeGeometry U S →
    ∃ lo hi : S → Domain (n+1),
      (∀ Q : S, (∀ i, Q.val.side ≤ hi Q i - lo Q i ∧
          hi Q i - lo Q i ≤ C * Q.val.side) ∧
        raisedCube A Q.val ⊆ Icc (lo Q) (hi Q) ∧
        (∀ T : S, (Q.val.star ∩ T.val.star).Nonempty →
          raisedCube A T.val ⊆ Icc (lo Q) (hi Q)) ∧
        ∀ x ∈ Icc (lo Q) (hi Q), height x < x (Fin.last n) ∧
          dist (E x) (E Q.val.center) ≤ C * Q.val.side ∧
          Q.val.side ≤ Metric.infDist (E x) graph ∧
          Metric.infDist (E x) graph ≤ C * Q.val.side) ∧
      (∀ x, {Q : S | x ∈ Icc (lo Q) (hi Q)}.Finite ∧
        {Q : S | x ∈ Icc (lo Q) (hi Q)}.ncard ≤ N) ∧
      (∀ x, {Q : S | x ∈ raisedCube A Q.val}.Finite ∧
        {Q : S | x ∈ raisedCube A Q.val}.ncard ≤ N)

end
end JointAnalysis.AN11
