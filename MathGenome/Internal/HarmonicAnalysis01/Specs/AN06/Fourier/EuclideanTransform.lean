import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.SchwartzFourier

open Filter MeasureTheory
open scoped ComplexInnerProductSpace Topology

namespace Specs.AN06.Fourier

/-- AN06-C01-02 in the Euclidean Lebesgue normalization. The Schwartz operator
is a continuous complex-linear equivalence, and the L² operator is a complex-linear
isometric equivalence. The integral identities identify their actions on
Schwartz functions and on integrable representatives. -/
def euclideanFourierInversionPlancherelType : Prop :=
  ∀ (d : ℕ), 0 < d →
    (Continuous (schwartzFourier d : Schwartz d → Schwartz d) ∧
      Continuous ((schwartzFourier d).symm : Schwartz d → Schwartz d) ∧
      (∀ f : Schwartz d, ⇑(schwartzFourier d f) = integralFourier f) ∧
      (∀ f : Schwartz d, ⇑((schwartzFourier d).symm f) = integralFourierInv f) ∧
      (∀ (f : Schwartz d) (x : Euclidean d),
        integralFourierInv (integralFourier f) x = f x ∧
          integralFourier (integralFourierInv f) x = f x) ∧
      (∀ (f : Schwartz d) (x : Euclidean d),
        integralFourier (integralFourier f) x = f (-x))) ∧
    (∀ (f : Euclidean d → ℂ), Integrable f volume →
      Continuous (integralFourier f) ∧
        (∀ ξ, ‖integralFourier f ξ‖ ≤ ∫ x, ‖f x‖ ∂volume) ∧
        Tendsto (integralFourier f) (cocompact (Euclidean d)) (𝓝 0)) ∧
    (∀ (f : Euclidean d → ℂ), Integrable f volume → Integrable (integralFourier f) volume →
      (f =ᵐ[volume] integralFourierInv (integralFourier f)) ∧
        ∀ x, ContinuousAt f x → f x = integralFourierInv (integralFourier f) x) ∧
    ((∀ f : Schwartz d,
        l2Fourier d (f.toLp 2 volume) = (schwartzFourier d f).toLp 2 volume ∧
          (l2Fourier d).symm (f.toLp 2 volume) = ((schwartzFourier d).symm f).toLp 2 volume) ∧
      (∀ f g : L2 d, ⟪l2Fourier d f, l2Fourier d g⟫ = ⟪f, g⟫) ∧
      (∀ A : L2 d → L2 d, Continuous A →
        (∀ f : Schwartz d, A (f.toLp 2 volume) = (schwartzFourier d f).toLp 2 volume) →
        A = l2Fourier d) ∧
      (∀ (f : Euclidean d → ℂ) (hf : MemLp f 2 volume), Integrable f volume →
        (l2Fourier d hf.toLp : Euclidean d → ℂ) =ᵐ[volume] integralFourier f) ∧
      (∀ (f : Euclidean d → ℂ) (hf : MemLp f 2 volume), Integrable f volume →
        ((l2Fourier d).symm hf.toLp : Euclidean d → ℂ) =ᵐ[volume] integralFourierInv f)) ∧
    ((∀ (j : Fin d) (f : Schwartz d) (ξ : Euclidean d),
        integralFourier (fun x => fderiv ℝ f x (coordinateBasis d j)) ξ =
          (2 * (Real.pi : ℂ) * Complex.I) * (ξ j : ℂ) * integralFourier f ξ) ∧
      (∀ (j : Fin d) (f : Schwartz d) (ξ : Euclidean d),
        integralFourier (fun x => (x j : ℂ) * f x) ξ =
          -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            fderiv ℝ (integralFourier f) ξ (coordinateBasis d j)) ∧
      (∀ (f g : Schwartz d) (ξ : Euclidean d),
        integralFourier (Convolution.convolution (⇑f) (⇑g)) ξ =
          integralFourier f ξ * integralFourier g ξ))

end Specs.AN06.Fourier
