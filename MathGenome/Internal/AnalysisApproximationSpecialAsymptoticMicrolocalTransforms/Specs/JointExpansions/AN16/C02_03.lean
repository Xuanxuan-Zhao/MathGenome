import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.VerticalIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Real
namespace JointExpansions.AN16.Weighted

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def partialInv (G : H) (R u : ℝ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ τ in Icc (-R) R, Complex.exp (Complex.I*u*τ) * G τ

def FourierLaw (F : H ≃L[ℂ] H) : Prop :=
  (∀ g, ‖F g‖ ^ 2 = 2 * π * ‖g‖ ^ 2) ∧
  (∀ g : H, Integrable g → ⇑(F g) =ᵐ[volume] fourier g ∧
    ⇑(F.symm g) =ᵐ[volume] inverseFourier g) ∧
  ∀ (G : H) (R : ℝ), IntegrableOn (⇑G) (Icc (-R) R) ∧
    ∀ u : ℝ, IntegrableOn (fun τ : ℝ => Complex.exp (Complex.I*u*τ) * G τ) (Icc (-R) R)

def laplaceLaw (F : H ≃L[ℂ] H) (c : ℝ) : Prop :=
  ∃ S : Submodule ℂ H, IsClosed S.carrier ∧
    (∀ g, g ∈ S ↔ ∀ᵐ t : ℝ, t ≤ 0 → g t = 0) ∧
  ∃ T : LaplaceSpace c 2 ≃ S,
    (∀ f, ⇑(T f).val =ᵐ[volume] (Ioi 0).indicator (laplaceWeight c f.val)) ∧
    (∀ f h, edist (T f).val (T h).val = laplaceNorm c 2 (⇑f.val - ⇑h.val)) ∧
    let L := fun f => F (T f).val
    range L = F '' (S : Set H) ∧
    ∀ f : LaplaceSpace c 2, (∃ a : ℕ → LaplaceSpace c 2, (∀ j, LaplaceMem c 1 (a j).val) ∧
      Tendsto (fun j => laplaceNorm c 2 (⇑(a j).val - ⇑f.val)) atTop (𝓝 0)) ∧
    (LaplaceMem c 1 f.val →
      (⇑(L f) =ᵐ[volume] fun τ : ℝ => laplace f.val (c + Complex.I*τ)) ∧
      (∫ τ : ℝ, ‖laplace f.val (c + Complex.I*τ)‖ ^ 2) =
        2 * π * ∫ t, ‖laplaceWeight c f.val t‖ ^ 2 ∂halfLine) ∧
    Tendsto (fun R => laplaceNorm c 2
      ((fun t => Real.exp (c*t) • partialInv (L f) R t) - ⇑f.val)) atTop (𝓝 0)

def mellinLaw (F : H ≃L[ℂ] H) (c : ℝ) : Prop :=
  ∃ T : MellinSpace c 2 ≃ H,
    (∀ f, ⇑(T f) =ᵐ[volume] fun u => Real.exp (c*(-u)) • f.val (Real.exp (-u))) ∧
    (∀ f h, edist (T f) (T h) = mellinNorm c 2 (⇑f.val - ⇑h.val)) ∧
    let M := fun f => F (T f)
    Function.Surjective M ∧
    ∀ f : MellinSpace c 2, (∃ a : ℕ → MellinSpace c 2, (∀ j, MellinMem c 1 (a j).val) ∧
      Tendsto (fun j => mellinNorm c 2 (⇑(a j).val - ⇑f.val)) atTop (𝓝 0)) ∧
    (MellinMem c 1 f.val →
      (⇑(M f) =ᵐ[volume] fun τ : ℝ => mellinTransform f.val (c + Complex.I*τ)) ∧
      (∫ τ : ℝ, ‖mellinTransform f.val (c + Complex.I*τ)‖ ^ 2) =
        2 * π * ∫ x, ‖mellinWeight c f.val x‖ ^ 2 ∂logMeasure) ∧
    Tendsto (fun R => mellinNorm c 2
      ((fun x => Real.exp (-c*Real.log x) • partialInv (M f) R (-Real.log x)) - ⇑f.val))
      atTop (𝓝 0)

def weightedPlancherelType : Prop :=
  ∃ F : H ≃L[ℂ] H, FourierLaw F ∧ ∀ c, laplaceLaw F c ∧ mellinLaw F c
end JointExpansions.AN16.Weighted
