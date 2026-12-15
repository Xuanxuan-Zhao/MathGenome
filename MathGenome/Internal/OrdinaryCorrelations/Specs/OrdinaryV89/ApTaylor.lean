import Mathlib.Analysis.Calculus.TaylorIntegral

namespace Specs.OrdinaryV89.ApTaylor

/-- Taylor's formula along the segment (x + t h), including the integral remainder.
The directional derivative of order (j) is the (j)-th Fréchet derivative
evaluated with (h) in each slot. -/
def taylorAlongSegmentType : Prop :=
  ∀ (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (x h : E) (m : ℕ), 1 ≤ m →
    (∀ t : ℝ, t ∈ Set.Icc 0 1 → ContDiffAt ℝ (m : ℕ) f (x + t • h)) →
    f (x + h) =
      (∑ j ∈ Finset.range m, (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x (fun _ ↦ h)) +
      ∫ t in (0 : ℝ)..1,
        ((1 - t) ^ (m - 1) / ((m - 1).factorial : ℝ)) •
          iteratedFDeriv ℝ m f (x + t • h) (fun _ ↦ h)

end Specs.OrdinaryV89.ApTaylor
