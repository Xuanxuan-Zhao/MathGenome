import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SignProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_04

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.D03_05

def mask (z : E 2) : ℂ := if 0 < z 0 * z 1 then 1 else 0

def sharp (F : E 2 → ℂ) (φ : SchwartzTests 2) : ℂ :=
  ∫ z, (mask z * F z) * inverseFourierSchwartz 2 φ z

def Expected.smooth : Prop :=
  (∀ z, mask (-z) = mask z) ∧
  ∀ (f : SchwartzTests 2) (x : E 2),
    let g := fun w : Direction 2 => mask w.val * C05_04.filtered f w (dot x w.val)
    Integrable g (surfaceMeasure 2) ∧
    (4 * (Real.pi : ℂ))⁻¹ * (∫ w, g w ∂surfaceMeasure 2) =
      inverseFourier (fun z => mask z * fourier f z) x

def Expected.compact : Prop :=
  ∀ (u : DistributionSpace (n := 2) ⊤) (h : IsCompact (relativeSupport u)),
    let F := compactFourier u h
    let b := fun z => mask z * F z
    LocallyIntegrable b ∧ (∃ (m : ℕ) (C : ℝ), ∀ z, ‖b z‖ ≤ C * (1 + ‖z‖)^m) ∧
    (∃ T : Tempered 2, P102.Specs.U3.TemperedFourier.Induces T b ∧
      ∀ φ, inverseFourierDual T φ = sharp F φ) ∧
    ∀ a : E 2 → ℂ, (∀ z, z 0 * z 1 ≠ 0 → a z = mask z) →
      (fun z => a z * F z) =ᵐ[volume] b ∧
      ∀ φ, (∫ z, (a z * F z) * inverseFourierSchwartz 2 φ z) = sharp F φ

def Expected.point : Prop :=
  (∀ φ : SchwartzTests 2, fourierSchwartz 2 φ 0 = ∫ z, φ z) ∧
  ∀ φ : SchwartzTests 2, sharp (fun _ => 1) φ =
    φ 0 / 2 - (1 / (2 * (Real.pi : ℂ)^2)) * SignProduct.tensorPV φ

def Expected.singular : Prop :=
  ∀ p : E 2, p ≠ 0 → p 0 * p 1 = 0 →
    ¬ ∃ (U : Set (E 2)) (f : E 2 → ℂ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ φ : SchwartzTests 2, HasCompactSupport ⇑φ → tsupport ⇑φ ⊆ U →
        sharp (fun _ => 1) φ = ∫ z, f z * φ z

end JointExpansions.AN16.D03_05
