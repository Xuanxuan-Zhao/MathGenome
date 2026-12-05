import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean

/-! The Euclidean L¹ assertions of AN06-C01-02. -/

open MeasureTheory Filter
open scoped Topology

namespace Specs.AN06.Fourier

/-- The integral Fourier transform of an L¹ function is continuous, has the
pointwise L¹ bound, and tends to zero at infinity. -/
def riemannLebesgueType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (f : Euclidean d → ℂ), Integrable f →
    Continuous (integralFourier f) ∧
      (∀ ξ, ‖integralFourier f ξ‖ ≤ ∫ x, ‖f x‖ ∂volume) ∧
      Tendsto (integralFourier f) (cocompact (Euclidean d)) (𝓝 0)

/-- Inversion holds almost everywhere and at each continuity point of the
chosen integrable representative. -/
def l1InversionType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (f : Euclidean d → ℂ),
    Integrable f → Integrable (integralFourier f) →
      (f =ᵐ[volume] integralFourierInv (integralFourier f)) ∧
      ∀ x, ContinuousAt f x → f x = integralFourierInv (integralFourier f) x

end Specs.AN06.Fourier
