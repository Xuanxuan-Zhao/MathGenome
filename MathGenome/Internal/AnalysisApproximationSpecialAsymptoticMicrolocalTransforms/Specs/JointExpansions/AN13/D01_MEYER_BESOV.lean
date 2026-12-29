import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MeyerNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData

open MeasureTheory Specs.AN06.Fourier FourierAN06.Meyer.Spec Specs.FourierAN06.Scales
open JointExpansions.AN13 JointExpansions.AN13.ScaleDataSpec
open scoped ENNReal NNReal

namespace Specs.JointExpansions.AN13

noncomputable def frequencyGauge {d : ℕ} (c : DyadicCutoff d) (s : ℝ)
    (τ : ScaleExponent) (f : EuclideanL2 d) : ℝ≥0∞ :=
  eLpNorm (fun j : ℕ => ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) *
    eLpNorm (delta c j f) τ.val volume) τ.val Measure.count

def approximationBounds {ι 𝕂 H : Type} [RCLike 𝕂] [NormedAddCommGroup H]
    [InnerProductSpace 𝕂 H] (b : HilbertBasis ι 𝕂 H) (α : ℝ) (τ : ScaleExponent)
    (F : H → ℝ≥0∞) : Prop :=
  scaleEquivalent (fun f => ENNReal.ofReal ‖f‖ + weightedEllQ τ (fun n =>
    (n.val : ℝ≥0∞) ^ α * ENNReal.ofReal (termError b n.val f))) F ∧
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f, F f < ⊤ → ∀ n : ℕ, 1 ≤ n →
    termError b n f ≤ C * (n : ℝ) ^ (-α) * (F f).toReal

def meyerBesov : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ χ : Euclidean d → ℝ,
    ContDiff ℝ (↑(⊤ : ℕ∞)) χ → Function.Even χ →
    (∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 1) → (∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 0) →
    ∃ c : DyadicCutoff d, c.toFun = χ ∧
    ∀ {φ ψ : SchwartzMap ℝ ℂ} {U : BinaryType d → Schwartz d}
      {V : ℤ → Submodule ℂ (EuclideanL2 d)},
    LineFunctions φ ψ → TensorMultiresolution φ ψ U V →
    ∀ B : HilbertBasis (InhomogeneousIndex d) ℂ (EuclideanL2 d),
    (∀ i, B i = (inhomogeneousWavelet U i).toLp 2) →
    ∀ (s : ℝ) (τ : ScaleExponent), 0 < s → s ≤ (d : ℝ) / 2 →
    1 / τ.val.toReal = 1 / 2 + s / d →
    approximationBounds B (s / d) τ (frequencyGauge c s τ) ∧
    ∀ R : HilbertBasis (InhomogeneousIndex d) ℝ (MeyerPairing.RealL2 d),
      (∀ i, Complex.ofRealCLM.compLp (R i) = B i) →
      approximationBounds R (s / d) τ (fun f =>
        frequencyGauge c s τ (Complex.ofRealCLM.compLp f))

end Specs.JointExpansions.AN13
