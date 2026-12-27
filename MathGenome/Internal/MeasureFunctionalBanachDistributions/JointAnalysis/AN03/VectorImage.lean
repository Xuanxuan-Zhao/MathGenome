import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.VectorImage
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Variation

open MeasureTheory Set
universe u v w z
namespace JointAnalysis.AN03.VectorImage
open JointAnalysis.AN03.Variation

variable {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem image_apply (T : E →L[𝕜] F) (m : VectorMeasure X E) (A : Set X) :
    VectorMeasure.mapRangeL T m A = T (m A) := rfl

theorem variation_le (T : E →L[𝕜] F) (m : VectorMeasure X E) (A : Set X)
    (h : MeasurableSet A) :
    (VectorMeasure.mapRangeL T m).variation A ≤ ENNReal.ofReal ‖T‖ * m.variation A := by
  rw [partition_formula _ A h, partition_formula m A h]
  refine iSup_le fun P => le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup _ P) bot_le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [image_apply, ← ENNReal.ofReal_mul (norm_nonneg T)]
  exact ENNReal.ofReal_le_ofReal (T.le_opNorm _)

theorem variation_isometry (T : E →ₗᵢ[𝕜] F) (m : VectorMeasure X E) (A : Set X)
    (h : MeasurableSet A) :
    (VectorMeasure.mapRangeL T.toContinuousLinearMap m).variation A = m.variation A := by
  rw [partition_formula _ A h, partition_formula m A h]
  refine iSup_congr fun P => Finset.sum_congr rfl fun B _ => ?_
  exact congrArg ENNReal.ofReal (T.norm_map (m B))

theorem boundedVariation (T : E →L[𝕜] F) (m : VectorMeasure X E) (hm : BoundedVariation m) :
    BoundedVariation (VectorMeasure.mapRangeL T m) :=
  lt_of_le_of_lt (variation_le T m univ MeasurableSet.univ)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm)

theorem absolutelyContinuous (T : E →L[𝕜] F) (m : VectorMeasure X E) (μ : Measure X)
    (hm : AbsolutelyContinuous m μ) : AbsolutelyContinuous (VectorMeasure.mapRangeL T m) μ := by
  intro A hA hμ
  rw [image_apply, hm A hA hμ, map_zero]

end JointAnalysis.AN03.VectorImage
