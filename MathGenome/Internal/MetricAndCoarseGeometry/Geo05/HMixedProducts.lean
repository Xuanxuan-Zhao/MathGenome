import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMixedProducts

/-! Mixed sequence divergence and products of finite points and based rays. -/

open scoped ENNReal

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

abbrev MixedProductsDiverge (o : X) (a b : ℕ → X) : Prop :=
  HMixedProductsSpec.MixedProductsDiverge o a b

abbrev IsGromovSequence (o : X) (a : ℕ → X) : Prop :=
  HMixedProductsSpec.IsGromovSequence o a

abbrev GromovSequence (o : X) :=
  HMixedProductsSpec.GromovSequence o

abbrev PointOrRay (o : X) :=
  HMixedProductsSpec.PointOrRay o

abbrev PointOrRay.sample {o : X} (p : PointOrRay o) (t : Set.Ici (0 : ℝ)) : X :=
  HMixedProductsSpec.PointOrRay.sample p t

noncomputable abbrev extendedGromovProduct (o : X) (p q : PointOrRay o) : ℝ≥0∞ :=
  HMixedProductsSpec.extendedGromovProduct o p q

end Geo05
