import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousPrincipalValue
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes

/-! The maximal truncation, convergence, and Cotlar conclusions of AN-06, Theorem 2.2. -/

open MeasureTheory Filter
open scoped ContDiff ENNReal NNReal Topology

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

/-- The same homogeneous kernel supplies all cutoffs. The limiting operators
on the open range extend the given principal-value action on L². -/
def homogeneousMaximalTruncationType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (k : Euclidean d → ℂ) (T : Operator d),
    HomogeneousKernel k → SmoothL2Action T k →
    let K := convolutionKernel k
    ∃ R : ∀ p : Exponent, StrongOperator d p,
      (∀ p, Agrees T p (R p)) ∧ PairwiseCompatible R ∧
      (∀ p : Exponent, ∃ C : ℝ≥0,
        ∀ (f : Euclidean d → ℂ) (hf : MemLp f p.val volume),
          Measurable (maximalTruncation K f) ∧
          (∀ᵐ x ∂volume, maximalTruncation K f x < ⊤) ∧
          MemLp (fun x => (maximalTruncation K f x).toReal) p.val volume ∧
          eLpNorm (fun x => (maximalTruncation K f x).toReal) p.val volume ≤
            (C : ℝ≥0∞) * eLpNorm f p.val volume ∧
          (∀ ε : ℝ, 0 < ε →
            (∀ x, IntegrableOn (fun y => K x y * f y) {y | ε < ‖x - y‖} volume) ∧
            MemLp (radialTruncation K f ε) p.val volume) ∧
          (∀ᵐ x ∂volume, Tendsto (fun ε => radialTruncation K f ε x)
            (𝓝[>] 0) (𝓝 (R p (hf.toLp f) x))) ∧
          Tendsto (fun ε => eLpNorm
            (fun x => radialTruncation K f ε x - R p (hf.toLp f) x) p.val volume)
            (𝓝[>] 0) (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C : ℝ≥0, 0 < C ∧
        ∀ (f : Euclidean d → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f)
          (hcf : HasCompactSupport f) (x : Euclidean d),
          let hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hcf
          maximalTruncation K f x ≤ (C : ℝ≥0∞) *
            ((Geometry.cubeMaximalValue
              (fun y => ((‖T (hf₂.toLp f) y‖ ^ δ : ℝ) : ℂ)) x) ^ (1 / δ) +
              Geometry.cubeMaximalValue f x))

end Specs.AN06.SingularIntegrals
