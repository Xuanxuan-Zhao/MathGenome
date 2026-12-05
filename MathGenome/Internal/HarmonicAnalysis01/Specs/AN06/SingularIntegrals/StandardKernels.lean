import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Cotlar

/-! Standard kernels and two-variable Cotlar control (AN06-C05-04). -/

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

/-- The compatible extensions of the original L² action, the pointwise
Cotlar estimate, and the bounds for the same integral truncations. -/
def standardKernelTheoremType : Prop :=
  ∃ (C₁ : ℕ → ℝ → ℝ≥0 → ℝ≥0 → ℝ≥0)
    (C : ℕ → Exponent → ℝ → ℝ≥0 → ℝ≥0 → ℝ≥0),
    ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
      StandardKernel T K α A →
      (∃ (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p),
        Compatible T S ∧ WeakBound S (C₁ d α A ‖T‖₊) ∧
        (∀ p, ‖R p‖ ≤ C d p α A ‖T‖₊) ∧ (∀ p, Agrees T p (R p)) ∧
        PairwiseCompatible R ∧ EndpointCompatible S R) ∧
      (∀ (δ : ℝ), 0 < δ → δ < 1 →
        ∃ Cδ : ℝ≥0, 0 < Cδ ∧
          ∀ (f : Euclidean d → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f)
            (hcf : HasCompactSupport f) (x : Euclidean d),
            let hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hcf
            maximalTruncation K f x ≤ (Cδ : ℝ≥0∞) *
              ((Geometry.cubeMaximalValue
                (fun y => ((‖T (hf₂.toLp f) y‖ ^ δ : ℝ) : ℂ)) x) ^ (1 / δ) +
                Geometry.cubeMaximalValue f x)) ∧
      (∀ (p : ℝ≥0∞), 1 ≤ p → p < ⊤ → ∀ (f : Euclidean d → ℂ), MemLp f p volume →
        Measurable (maximalTruncation K f) ∧
        ∀ (ε : ℝ), 0 < ε → Measurable (radialTruncation K f ε) ∧ ∀ x,
          IntegrableOn (fun y => K x y * f y) {y | ε < ‖x - y‖} volume) ∧
      (∀ {f g : Euclidean d → ℂ}, f =ᵐ[volume] g →
        maximalTruncation K f = maximalTruncation K g ∧
        ∀ ε x, radialTruncation K f ε x = radialTruncation K g ε x) ∧
      (∃ Cw : ℝ≥0, ∀ (f : Euclidean d → ℂ), MemLp f 1 volume →
        (∀ᵐ x ∂volume, maximalTruncation K f x < ⊤) ∧
        ∀ (t : ℝ), 0 < t →
          volume {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
            (Cw : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t) ∧
      (∀ p : Exponent, ∃ Cp : ℝ≥0, ∀ (f : Euclidean d → ℂ), MemLp f p.val volume →
        (∀ᵐ x ∂volume, maximalTruncation K f x < ⊤) ∧
        MemLp (fun x => (maximalTruncation K f x).toReal) p.val volume ∧
        eLpNorm (fun x => (maximalTruncation K f x).toReal) p.val volume ≤
          (Cp : ℝ≥0∞) * eLpNorm f p.val volume ∧
        ∀ (ε : ℝ), 0 < ε →
          MemLp (radialTruncation K f ε) p.val volume ∧
          eLpNorm (radialTruncation K f ε) p.val volume ≤ (Cp : ℝ≥0∞) * eLpNorm f p.val volume)

end Specs.AN06.SingularIntegrals
