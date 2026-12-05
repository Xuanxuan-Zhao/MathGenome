import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousPrincipalValue
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularOperator

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals

/-- For a smooth homogeneous mean-zero convolution, the actual radial integrals
converge to the weighted extension in weighted Lᵖ and Lebesgue almost everywhere. -/
def HomogeneousWeightedPrincipalValues : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (k : Point d → ℂ) (T : Operator d), HomogeneousKernel k → SmoothL2Action T k →
    ∀ (p : ℝ) (w : Point d → ℝ) (hp : 1 < p), isApValue p w →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    ∃ S : WeightedComplexOperator p w, WeightedOperatorAgrees T S ∧
      ∀ (f : Point d → ℂ) (hf : MemLp f (ENNReal.ofReal p) (weightMeasureValue w)),
        (∀ ε : ℝ, 0 < ε → MemLp (radialTruncation (convolutionKernel k) f ε)
          (ENNReal.ofReal p) (weightMeasureValue w)) ∧
        Tendsto (fun ε => weightedLpNormValue p w
          (fun x => radialTruncation (convolutionKernel k) f ε x - S (hf.toLp f) x))
          (𝓝[>] 0) (𝓝 0) ∧
        ∀ᵐ x ∂volume, Tendsto (fun ε => radialTruncation (convolutionKernel k) f ε x)
          (𝓝[>] 0) (𝓝 (S (hf.toLp f) x))

end Specs.AN06.Weighted
