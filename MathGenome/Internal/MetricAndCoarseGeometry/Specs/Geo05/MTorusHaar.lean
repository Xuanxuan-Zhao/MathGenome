import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorus
import Mathlib.MeasureTheory.Measure.Support

noncomputable section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace Geo05.MTorusHaarSpec

open MTorusSpec

/-- The half-open unit fundamental cell with lower corner `a`. -/
def fundamentalCell (a : E) : Set E :=
  {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

def FundamentalCellType := E → Set E

def HaarProbability : Prop := IsProbabilityMeasure haar

def AdditiveHaar : Prop := haar.IsAddHaarMeasure

def FullSupport : Prop := haar.support = univ

def ProjectionMeasurePreserving : Prop :=
  ∀ a : E, MeasurePreserving proj (volume.restrict (fundamentalCell a)) haar

def IntegralProjection : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : T → V) (a : E),
    ∫ t, f t ∂haar = ∫ x in fundamentalCell a, f (proj x)

def LintegralProjection : Prop :=
  ∀ (f : T → ℝ≥0∞) (a : E),
    ∫⁻ t, f t ∂haar = ∫⁻ x in fundamentalCell a, f (proj x)

def AeProjection : Prop :=
  ∀ (p : T → Prop) (a : E),
    (∀ᵐ t ∂haar, p t) ↔ ∀ᵐ x ∂volume.restrict (fundamentalCell a), p (proj x)

def IntegralTranslation : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : T → V) (s : T),
    ∫ t, f (t + s) ∂haar = ∫ t, f t ∂haar

end Geo05.MTorusHaarSpec
