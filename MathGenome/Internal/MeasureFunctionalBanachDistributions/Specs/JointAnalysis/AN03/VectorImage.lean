import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Variation
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

open MeasureTheory
universe u v w z
namespace Specs.JointAnalysis.AN03.VectorImage
open Specs.JointAnalysis.AN03.Variation

def image_apply : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (m : VectorMeasure X E) (A : Set X),
    VectorMeasure.mapRangeL T m A = T (m A)

def variation_le : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (m : VectorMeasure X E) (A : Set X), MeasurableSet A →
    (VectorMeasure.mapRangeL T m).variation A ≤ ENNReal.ofReal ‖T‖ * m.variation A

def variation_isometry : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →ₗᵢ[𝕜] F) (m : VectorMeasure X E) (A : Set X), MeasurableSet A →
    (VectorMeasure.mapRangeL T.toContinuousLinearMap m).variation A = m.variation A

def boundedVariation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (m : VectorMeasure X E),
    BoundedVariationValue m → BoundedVariationValue (VectorMeasure.mapRangeL T m)

def absolutelyContinuous : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (m : VectorMeasure X E) (μ : Measure X),
    AbsolutelyContinuousValue m μ → AbsolutelyContinuousValue (VectorMeasure.mapRangeL T m) μ

end Specs.JointAnalysis.AN03.VectorImage
