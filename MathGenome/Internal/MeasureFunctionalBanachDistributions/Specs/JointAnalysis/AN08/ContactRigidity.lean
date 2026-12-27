import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies

namespace Specs.JointAnalysis.AN08.John

def contactRigidity : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, ball n ⊆ K →
    HasContactDecomposition K →
    ∀ (a : Space n) (A : Space n ≃ₗ[ℝ] Space n), ellipsoid a A ⊆ K →
      |LinearMap.det A.toLinearMap| ≤ 1 ∧
      (|LinearMap.det A.toLinearMap| = 1 → a = 0 ∧ ∀ x, ‖A x‖ = ‖x‖)

end Specs.JointAnalysis.AN08.John
