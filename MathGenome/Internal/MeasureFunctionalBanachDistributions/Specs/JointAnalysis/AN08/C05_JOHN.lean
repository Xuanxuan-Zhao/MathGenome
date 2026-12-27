import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies

open MeasureTheory
namespace Specs.JointAnalysis.AN08.John

def existsUniqueJohnEllipsoid : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K →
    ∃ A : Space n ≃ₗ[ℝ] Space n,
      ellipsoid 0 A ⊆ K ∧
      (∀ E ⊆ K, IsEllipsoid E → volume E ≤ volume (ellipsoid 0 A)) ∧
      (∀ (a : Space n) (B : Space n ≃ₗ[ℝ] Space n), ellipsoid a B ⊆ K →
        volume (ellipsoid a B) = volume (ellipsoid 0 A) →
        a = 0 ∧ ellipsoid a B = ellipsoid 0 A) ∧
      A.symm '' ellipsoid 0 A = ball n ∧
      IsSymmetricBody (A.symm '' K) ∧ IsJohnPosition (A.symm '' K)

def johnBounds : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K →
    IsJohnPosition K → HasContactDecomposition K ∧
      ball n ⊆ K ∧ K ⊆ Metric.closedBall 0 (Real.sqrt n)

def johnOfContacts : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, ball n ⊆ K →
    HasContactDecomposition K → IsJohnPosition K

end Specs.JointAnalysis.AN08.John
