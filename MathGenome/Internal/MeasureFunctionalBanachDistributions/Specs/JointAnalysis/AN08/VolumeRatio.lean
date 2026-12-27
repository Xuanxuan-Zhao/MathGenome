import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies

open MeasureTheory
namespace Specs.JointAnalysis.AN08.John

def volume_ball_bounds : Prop :=
  ∀ (n : ℕ) [NeZero n], 0 < volume (ball n) ∧ volume (ball n) < ⊤

def volume_affine_image : Prop :=
  ∀ {n : ℕ} [NeZero n] (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) (S : Set (Space n)),
    volume ((fun x => a + A x) '' S) =
      ENNReal.ofReal |LinearMap.det A.toLinearMap| * volume S

def affine_image_subset_iff : Prop :=
  ∀ {n : ℕ} [NeZero n] (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) (S T : Set (Space n)),
    (fun x => a + A x) '' S ⊆ (fun x => a + A x) '' T ↔ S ⊆ T

def volume_ellipsoid : Prop :=
  ∀ {n : ℕ} [NeZero n] (a : Space n) (A : Space n ≃ₗ[ℝ] Space n),
    volume (ellipsoid a A) = ENNReal.ofReal |LinearMap.det A.toLinearMap| * volume (ball n)

end Specs.JointAnalysis.AN08.John
