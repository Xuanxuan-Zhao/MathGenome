import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Forms
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Diffeomorphism
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.D04.C06.JordanRegions
import Mathlib.Basic.Real.Sign

noncomputable section
open D04 D04.JordanRegions
namespace Specs.FourVolumeAnalysis.AN02.SignedForms
open Forms

def componentSign : Prop :=
  ∀ {n : ℕ} {U V : Set (E n)} (p : OpenPartialHomeomorph (E n) (E n)),
    IsC1DiffeomorphismValue U V p → ∀ a ∈ U,
    (Real.sign (fderiv ℝ p a).det = 1 ∨ Real.sign (fderiv ℝ p a).det = -1) ∧
    ∀ x ∈ connectedComponentIn U a,
      Real.sign (fderiv ℝ p x).det = Real.sign (fderiv ℝ p a).det

def topPullback : Prop :=
  ∀ {n : ℕ} (φ : E n → E n) (f : E n → ℝ) (x : E n),
    pullback φ (fun y => f y • volumeForm n) x =
      (f (φ x) * (fderiv ℝ φ x).det) • volumeForm n ∧
    ∀ v : Fin n → E n,
      pullValue φ (fun y => f y • equivValue n n (volumeForm n)) x v =
        (f (φ x) * (fderiv ℝ φ x).det) * volumeForm n v

def signedOpen : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {U V : Set (E n)} (p : OpenPartialHomeomorph (E n) (E n)),
    IsC1DiffeomorphismValue U V p →
    ∀ f : V → ℝ, RegionBounded f → Integration.OpenDataValue f →
      let g : U → ℝ := fun x =>
        pullback p (fun y => zeroExtension f y • volumeForm n) x (standardBasis n)
      RegionBounded g ∧ Integration.OpenDataValue g ∧
        ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          (∀ x ∈ U, Real.sign (fderiv ℝ p x).det = σ) →
          openIntegral g = σ * openIntegral f

def signedRegion : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {U V : Set (E n)} (p : OpenPartialHomeomorph (E n) (E n)),
    IsC1DiffeomorphismValue U V p →
    ∀ S : Set (E n), Jordan S → IsCompact (closure S) → closure S ⊆ U →
    ∀ f : (p '' S) → ℝ, RegionBounded f → RegionIntegrable f →
      let g : S → ℝ := fun x =>
        pullback p (fun y => zeroExtension f y • volumeForm n) x (standardBasis n)
      RegionBounded g ∧ RegionIntegrable g ∧
        ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          (∀ x ∈ S, Real.sign (fderiv ℝ p x).det = σ) →
          regionIntegral g = σ * regionIntegral f

end Specs.FourVolumeAnalysis.AN02.SignedForms
