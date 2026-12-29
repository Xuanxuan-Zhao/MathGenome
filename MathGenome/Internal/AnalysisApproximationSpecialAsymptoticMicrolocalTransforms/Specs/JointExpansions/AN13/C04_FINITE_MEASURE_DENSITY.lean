import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.OrthogonalFamily
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.Polynomial

noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal
namespace JointExpansions.AN13

def CompletePolynomialSystem {I : Set ℝ} [CompactSpace I]
    (μ : Measure I) [IsFiniteMeasure μ] {𝕜 : Type} [RCLike 𝕜]
    (v : ℕ → C(I, 𝕜)) : Prop :=
  (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense (Submodule.span 𝕜 (Set.range fun n => ContinuousMap.toLp p μ 𝕜 (v n)) :
      Set (Lp 𝕜 p μ))) ∧
  ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 μ), ⇑b = fun n => ContinuousMap.toLp 2 μ 𝕜 (v n)

def finiteMeasureDensitySpec : Prop :=
  ∀ (I : Set ℝ) [CompactSpace I] (μ : Measure I) [IsFiniteMeasure μ],
    μ.support.Infinite →
    (∃ q, IsOrthogonalFamily (μ.map Subtype.val) q) ∧
    ∀ q, IsOrthogonalFamily (μ.map Subtype.val) q →
      CompletePolynomialSystem μ (fun n =>
        aeval (⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ)) (q n)) ∧
      CompletePolynomialSystem μ (fun n =>
        aeval (⟨fun x => (x.val : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩ :
          C(I, ℂ)) ((q n).map Complex.ofRealHom))

end JointExpansions.AN13
