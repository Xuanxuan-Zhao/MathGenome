import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.FourierSobolev.P102.U3.RiemannLebesgue
import MathGenome.Internal.FourierSobolev.P102.U3.FourierInversion

/-! Riemann–Lebesgue and inversion for the Euclidean integral Fourier transform. -/

open MeasureTheory Filter
open scoped Topology

namespace AN06.Fourier

/-- An integrable function has a continuous Fourier transform that satisfies the
pointwise L¹ bound and vanishes at infinity. -/
theorem riemann_lebesgue {d : ℕ} (hd : 0 < d) (f : Euclidean d → ℂ)
    (hf : Integrable f) :
    Continuous (integralFourier f) ∧
      (∀ ξ, ‖integralFourier f ξ‖ ≤ ∫ x, ‖f x‖ ∂volume) ∧
      Tendsto (integralFourier f) (cocompact (Euclidean d)) (𝓝 0) := by
  obtain ⟨hcont, hbound, hdecay⟩ :=
    P102.U3.RiemannLebesgue.riemann_lebesgue (Euclidean d) f hf
  have hdim : 0 < Module.finrank ℝ (Euclidean d) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm ▸ hd
  exact ⟨hcont, hbound, hdecay hdim⟩

/-- If both a representative and its Fourier transform are integrable, inversion
recovers the representative almost everywhere and at each of its continuity points. -/
theorem l1_inversion {d : ℕ} (_hd : 0 < d) (f : Euclidean d → ℂ)
    (hf : Integrable f) (hF : Integrable (integralFourier f)) :
    (f =ᵐ[volume] integralFourierInv (integralFourier f)) ∧
      ∀ x, ContinuousAt f x → f x = integralFourierInv (integralFourier f) x := by
  obtain ⟨_, hae, hpoint⟩ := P102.U3.FourierInversion.l1_inversion d f hf hF
  exact ⟨hae.symm, fun x hx => (hpoint x hx).symm⟩

end AN06.Fourier
