import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MeyerPairing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MeyerResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ScaleData

open MeasureTheory Specs.AN06.Fourier FourierAN06.Meyer.Spec
open Specs.FourierAN06.Scales
open scoped ENNReal

namespace JointExpansions.AN13

/-- Specialization to any resolution, in particular the one from meyerResolution.
The basis and its coefficient identification are supplied by MeyerPairing.pairing. -/
def meyerNormType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {φ ψ : SchwartzMap ℝ ℂ}
    {U : BinaryType d → Schwartz d} {V : ℤ → Submodule ℂ (EuclideanL2 d)},
    LineFunctions φ ψ → TensorMultiresolution φ ψ U V →
    ∀ B : HilbertBasis (InhomogeneousIndex d) ℂ (EuclideanL2 d),
    (∀ f : EuclideanL2 d, ∀ i,
      inhomogeneousCoefficients U (Lp.toTemperedDistribution f) i = B.repr f i) →
    ∀ (r : InhomogeneousResolution d) (s : ℝ) (τ : ScaleExponent),
    0 < s → s ≤ (d : ℝ) / 2 → 1 / τ.val.toReal = 1 / 2 + s / d →
    1 ≤ τ.val ∧ τ.val < 2 ∧
    ScaleDataSpec.scaleEquivalent
      (fun f : EuclideanL2 d =>
        inhomogeneousBesovNorm r s τ.val τ.val (Lp.toTemperedDistribution f))
      (fun f => ScaleDataSpec.ellQ τ (fun i => ‖B.repr f i‖ₑ)) ∧
    ∀ R : HilbertBasis (InhomogeneousIndex d) ℝ (MeyerPairing.RealL2 d),
      (∀ f : MeyerPairing.RealL2 d, ∀ i,
        B.repr (Complex.ofRealCLM.compLp f) i = ↑(R.repr f i)) →
      ScaleDataSpec.scaleEquivalent
        (fun f : MeyerPairing.RealL2 d => inhomogeneousBesovNorm r s τ.val τ.val
          (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)))
        (fun f => ScaleDataSpec.ellQ τ (fun i => ‖R.repr f i‖ₑ))

end JointExpansions.AN13
