import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies

open MeasureTheory
namespace Specs.JointAnalysis.AN08.John

def exists_maximal_ellipsoid : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K →
    ∃ A : Space n ≃ₗ[ℝ] Space n,
      ellipsoid 0 A ⊆ K ∧
      (∀ E ⊆ K, IsEllipsoid E → volume E ≤ volume (ellipsoid 0 A)) ∧
      A.symm '' ellipsoid 0 A = ball n ∧
      IsSymmetricBody (A.symm '' K) ∧ IsJohnPosition (A.symm '' K)

end Specs.JointAnalysis.AN08.John
