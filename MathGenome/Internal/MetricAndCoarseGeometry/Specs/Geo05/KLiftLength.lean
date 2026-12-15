import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLiftLocal

/-! Length and local intrinsic comparison for the lifted metric in C04.05. -/

open Set
open scoped ENNReal

namespace Specs.Geo05.KLiftLength

universe u v

/-- Compatibility with the original cover topology and the projected-length
infimum, as furnished by the lifted metric construction. -/
def IsLiftedMetric {E : Type u} {Y : Type v} (τ : TopologicalSpace E)
    [m : MetricSpace E] [n : MetricSpace Y] (p : E → Y) : Prop :=
  m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = τ ∧
    ∀ x y, edist x y = @KLiftDistance.liftedDistanceValue E Y τ n p x y

/-- Length is preserved by projection on every compact interval, also for
curves of infinite length. -/
def ProjectedCurveLength : Prop :=
  ∀ {E : Type u} {Y : Type v} (τ : TopologicalSpace E)
    [MetricSpace E] [n : MetricSpace Y] (p : E → Y),
    @IsCoveringMap E Y τ n.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p →
    Function.Surjective p → Intrinsic.lengthSpaceValue Y →
    _root_.Geo05.LocalUpperSpec.locallyCATZero Y → IsLiftedMetric τ p →
    ∀ (c : ℝ → E) {a b : ℝ}, a ≤ b → ContinuousOn c (Icc a b) →
      Curves.lengthValue c a b = Curves.lengthValue (p ∘ c) a b

/-- The lifted metric is intrinsic. -/
def LiftedLengthSpace : Prop :=
  ∀ {E : Type u} {Y : Type v} (τ : TopologicalSpace E)
    [MetricSpace E] [n : MetricSpace Y] (p : E → Y),
    @IsCoveringMap E Y τ n.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p →
    Function.Surjective p → Intrinsic.lengthSpaceValue Y →
    _root_.Geo05.LocalUpperSpec.locallyCATZero Y → IsLiftedMetric τ p →
    Intrinsic.lengthSpaceValue E

/-- Small neighborhoods in the lifted metric are CAT(0) for their intrinsic
length metrics. -/
def LiftedLocallyCATZero : Prop :=
  ∀ {E : Type u} {Y : Type v} (τ : TopologicalSpace E)
    [MetricSpace E] [n : MetricSpace Y] (p : E → Y),
    @IsCoveringMap E Y τ n.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p →
    Function.Surjective p → Intrinsic.lengthSpaceValue Y →
    _root_.Geo05.LocalUpperSpec.locallyCATZero Y → IsLiftedMetric τ p →
    _root_.Geo05.LocalUpperSpec.locallyCATZero E

end Specs.Geo05.KLiftLength
