import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Diffeomorphism

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.Integration
open _root_.D04
open Specs.D04.C06.JordanRegions.Model

/-- AN02-C04-08 on open domains. Compact support is taken in the subtype.
OpenIntegrable tests the ambient zero extension on an enclosing box. -/
def riemannSubstitution : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {U V : Set (E n)} (e : U ≃ₜ V) (φ ψ : E n → E n),
    IsOpen U → IsOpen V → ContDiffOn ℝ 1 φ U → ContDiffOn ℝ 1 ψ V →
    (∀ x : U, φ x = e x) → (∀ y : V, ψ y = e.symm y) →
    ∀ f : V → ℝ, RegionBounded f → HasCompactSupport f →
      let g : U → ℝ := fun x => f (e x) * absJacobianValue φ x
      RegionBounded g ∧ HasCompactSupport g ∧
      (OpenIntegrable f ↔ OpenIntegrable g) ∧
      ((OpenIntegrable f ∨ OpenIntegrable g) → openIntegral f = openIntegral g)

/-- AN02-C04-08 on Jordan regions, including the volume identity. -/
def jordanSubstitution : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {U V : Set (E n)} (p : OpenPartialHomeomorph (E n) (E n)),
    IsC1DiffeomorphismValue U V p →
    ∀ S : Set (E n), Jordan S → IsCompact (closure S) → closure S ⊆ U →
      Bornology.IsBounded (p '' S) ∧ Jordan (p '' S) ∧
      (∀ f : (p '' S) → ℝ, RegionBounded f →
        let g : S → ℝ := fun x =>
          f ⟨p x, Set.mem_image_of_mem p x.property⟩ * absJacobianValue p x
        RegionBounded g ∧ (RegionIntegrable f ↔ RegionIntegrable g) ∧
          ((RegionIntegrable f ∨ RegionIntegrable g) → regionIntegral f = regionIntegral g)) ∧
      RegionIntegrable (fun x : S => absJacobianValue p x) ∧
      volume (p '' S) = regionIntegral (fun x : S => absJacobianValue p x)

end Specs.FourVolumeAnalysis.AN02.Integration
