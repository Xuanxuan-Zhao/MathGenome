import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.BasisLorentz
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.StrongTail
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_HAAR_BASIS

open MeasureTheory
open scoped ENNReal NNReal Asymptotics
open JointExpansions.AN13 JointExpansions.AN13.ScaleDataSpec JointExpansions.AN13.Grid

namespace Specs.JointExpansions.AN13
universe u v w

def nonlinearRates : Prop :=
  basisLorentz.{u,v,w} ∧ basisLorentzWeak.{u,v,w} ∧ strongTail.{u,v,w}

/-- The constants are uniform in dimension and scalar field. The index
    none represents the constant function. -/
def haarNonlinearRates : Prop :=
  ∀ α : ℝ, 0 < α → ∀ q : ScaleExponent, ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜],
  ∃ b : HilbertBasis (HaarIndex d) 𝕜 (Lp 𝕜 2 (domainMeasure d)),
    (∀ i, ⇑(b i) =ᵐ[domainMeasure d] haarValue 𝕜 i) ∧
    ∀ f : Lp 𝕜 2 (domainMeasure d),
      (∃ c, IsCoeffRearrangement b f c) ∧
      (∀ c, IsCoeffRearrangement b f c →
        let E := ENNReal.ofReal ‖f‖ + weightedEllQ q (fun n =>
          (n.val : ℝ≥0∞) ^ α * ENNReal.ofReal (termError b n.val f))
        let B := weightedEllQ q (fun n =>
          (n.val : ℝ≥0∞) ^ (1/2 + α) * ENNReal.ofReal (c n.val))
        (E ≤ C * B ∧ B ≤ D * E) ∧
        ((fun n : ℕ => termError b n f) =O[Filter.atTop] (fun n => (n : ℝ) ^ (-α)) ↔
          (⨆ n : ℕ+, (n.val : ℝ≥0∞) ^ (1/2 + α) * ENNReal.ofReal (c n.val)) < ⊤)) ∧
      ∀ τ : ℝ, 0 < τ → 1 / τ = 1 / 2 + α →
        Summable (fun i => coeffModulus b f i ^ τ) →
        ∀ n : ℕ, 1 ≤ n →
          termError b n f ≤ (2 / τ - 1) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-α) *
            (∑' i, coeffModulus b f i ^ τ) ^ (1 / τ)

end Specs.JointExpansions.AN13
