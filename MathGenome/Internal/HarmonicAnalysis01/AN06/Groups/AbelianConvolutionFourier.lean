import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.AbelianConvolutionFourier
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.AbelianConvolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.AbelianRiemannLebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! The Haar Fourier transform preserves convolution and involution on complex L¹. -/
namespace AN06.Groups.AbelianConvolutionFourier

open MeasureTheory
open scoped ComplexConjugate
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open AbelianConvolution (convolutionL1 involutionL1)
open ConvolutionData (convolution involution)

universe u

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

variable {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

private theorem fourier_convolution (μ : @Measure G (borel G)) (hμ : leftHaarValue μ)
    (f g : G →₁[μ] ℂ) (χ : CharacterGroup G) :
    fourier μ (convolutionL1 μ f g) χ = fourier μ f χ * fourier μ g χ := by
  have halg := AbelianConvolution.convolutionAlgebra μ hμ
  let : SigmaFinite μ := halg.sigmaFinite
  let : μ.IsMulLeftInvariant :=
    ⟨fun y => (Haar.haar_measurePreserving_mul_left μ hμ y).map_eq⟩
  have hcoe : (convolutionL1 μ f g : G → ℂ) =ᵐ[μ] convolution μ f g :=
    halg.coe_convolution Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  rw [fourier_eq_of_ae_eq _ hcoe]
  let F (p : G × G) : ℂ := (f p.1 * conj (χ p.1 : ℂ)) * (g p.2 * conj (χ p.2 : ℂ))
  have hF : Integrable F (μ.prod μ) :=
    (integrable_fourierL1Integrand f χ).mul_prod (integrable_fourierL1Integrand g χ)
  -- The product map implements the Haar substitution `x = y * z`.
  let shear : G × G → G × G := fun p => (p.2, p.2⁻¹ * p.1)
  have hshear : MeasurePreserving shear (μ.prod μ) (μ.prod μ) :=
    measurePreserving_prod_inv_mul_swap μ μ
  have hkernel : Integrable (F ∘ shear) (μ.prod μ) :=
    hshear.integrable_comp_of_integrable hF
  calc
    fourierIntegral μ (convolution μ f g) χ = ∫ x, ∫ y, F (shear (x, y)) ∂μ ∂μ := by
      unfold fourierIntegral
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change (∫ y, f y * g (y⁻¹ * x) ∂μ) * conj (χ x : ℂ) = _
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      have hχ : χ y * χ (y⁻¹ * x) = χ x := by rw [← map_mul, mul_inv_cancel_left]
      rw [← hχ]
      simp only [F, shear, Circle.coe_mul, map_mul]
      ac_rfl
    _ = ∫ p, F (shear p) ∂μ.prod μ := (integral_prod (F ∘ shear) hkernel).symm
    _ = ∫ p, F p ∂μ.prod μ := by
      have hm : AEStronglyMeasurable F ((μ.prod μ).map shear) := by
        rw [hshear.map_eq]
        exact hF.aestronglyMeasurable
      exact (integral_map hshear.measurable.aemeasurable hm).symm.trans
        (by rw [hshear.map_eq])
    _ = fourier μ f χ * fourier μ g χ :=
      integral_prod_mul (μ := μ) (ν := μ)
        (fun x => f x * conj (χ x : ℂ)) (fun x => g x * conj (χ x : ℂ))

omit [SecondCountableTopology G] in
private theorem fourier_involution (μ : @Measure G (borel G)) (hμ : leftHaarValue μ)
    (f : G →₁[μ] ℂ) (χ : CharacterGroup G) :
    fourier μ (involutionL1 μ f) χ = conj (fourier μ f χ) := by
  have hpres := (Haar.abelian_haar_invariance μ hμ).2.2
  let : μ.IsInvInvariant := ⟨hpres.map_eq⟩
  have hcoe := AbelianConvolution.coe_involutionL1 f
  rw [fourier_eq_of_ae_eq _ hcoe]
  let F (x : G) : ℂ := involution f x * conj (χ x : ℂ)
  calc
    fourierIntegral μ (involution f) χ = ∫ x, F x⁻¹ ∂μ :=
      (integral_inv_eq_self F μ).symm
    _ = ∫ x, conj (f x * conj (χ x : ℂ)) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change conj (f (x⁻¹)⁻¹) * conj (χ x⁻¹ : ℂ) = conj (f x * conj (χ x : ℂ))
      rw [inv_inv, map_inv, Circle.coe_inv_eq_conj, map_mul]
    _ = conj (fourier μ f χ) := integral_conj

/-- The complex Haar convolution algebra and its bounded Fourier transform vanishing at infinity. -/
theorem convolutionFourier (μ : @Measure G (borel G)) (hμ : leftHaarValue μ) :
    Specs.AN06.Groups.AbelianConvolutionFourier.HasConvolutionFourier μ where
  convolutionAlgebra := AbelianConvolution.convolutionAlgebra μ hμ
  bounded_fourier := AbelianTransform.exists_boundedContinuous_fourier μ
  fourier_convolution := fourier_convolution μ hμ
  fourier_involution := fourier_involution μ hμ
  isCompact_superlevel := AbelianRiemannLebesgue.isCompact_fourier_superlevel μ hμ
  vanishesAtInfinity := AbelianRiemannLebesgue.fourier_vanishesAtInfinity μ hμ
  locallyCompact_dual := AbelianRiemannLebesgue.locallyCompact_characterGroup G

end AN06.Groups.AbelianConvolutionFourier
