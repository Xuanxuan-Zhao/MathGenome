import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousPrincipalValue

/-! The two convergence conclusions of AN-06, Theorem 2.2. -/

open MeasureTheory Filter
open scoped Topology

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

/-- The truncations converge through all positive real radii, almost everywhere
and in the finite \(L^p\) norm, to the compatible action on \(L^p\). -/
def homogeneousConvergenceType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (k : Euclidean d → ℂ) (T : Operator d),
    HomogeneousKernel k → SmoothL2Action T k →
    ∀ (p : Exponent) (R : StrongOperator d p), Agrees T p R →
      ∀ (f : Euclidean d → ℂ) (hf : MemLp f p.val volume),
        (∀ ε : ℝ, 0 < ε → MemLp (radialTruncation (convolutionKernel k) f ε) p.val volume) ∧
        (∀ᵐ x ∂volume, Tendsto (fun ε => radialTruncation (convolutionKernel k) f ε x)
          (𝓝[>] 0) (𝓝 (R (hf.toLp f) x))) ∧
        Tendsto (fun ε => eLpNorm
          (fun x => radialTruncation (convolutionKernel k) f ε x - R (hf.toLp f) x) p.val volume)
          (𝓝[>] 0) (𝓝 0)

end Specs.AN06.SingularIntegrals
