import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import Mathlib.Basic.ENNReal.Real

/-! Mixed Gromov products and the based objects used in D01.04. -/

open scoped ENNReal

namespace Geo05.HMixedProductsSpec

universe u

variable {X : Type u} [MetricSpace X]

def MixedProductsDivergeType := ∀ {X : Type u} [MetricSpace X], X → (ℕ → X) → (ℕ → X) → Prop

/-- Both indices must lie in a common tail, with independent choices in that tail. -/
def MixedProductsDiverge (o : X) (a b : ℕ → X) : Prop :=
  ∀ R : ℝ, ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → N ≤ k →
    R < Metric.gromovProduct o (a n) (b k)

def IsGromovSequenceType := ∀ {X : Type u} [MetricSpace X], X → (ℕ → X) → Prop

def IsGromovSequence (o : X) (a : ℕ → X) : Prop :=
  MixedProductsDiverge o a a

def GromovSequenceType := ∀ {X : Type u} [MetricSpace X], X → Type u

def GromovSequence (o : X) :=
  {a : ℕ → X // IsGromovSequence o a}

def PointOrRayType := ∀ {X : Type u} [MetricSpace X], X → Type u

/-- A finite point or a chosen arclength ray with origin o. -/
abbrev PointOrRay (o : X) :=
  X ⊕ SegmentSpec.GeodesicRay o

def PointOrRay_sampleType := ∀ {X : Type u} [MetricSpace X] {o : X},
  PointOrRay o → Set.Ici (0 : ℝ) → X

/-- A finite point has the same sample at every time. -/
def PointOrRay.sample {o : X} (p : PointOrRay o) (t : Set.Ici (0 : ℝ)) : X :=
  match p with
  | Sum.inl x => x
  | Sum.inr ray => ray.val t

def extendedGromovProductType := ∀ {X : Type u} [MetricSpace X] (o : X),
  PointOrRay o → PointOrRay o → ℝ≥0∞

/-- The supremum of sample products, allowing the value infinity. -/
noncomputable def extendedGromovProduct (o : X) (p q : PointOrRay o) : ℝ≥0∞ :=
  ⨆ (s : Set.Ici (0 : ℝ)) (t : Set.Ici (0 : ℝ)),
    ENNReal.ofReal (Metric.gromovProduct o (p.sample s) (q.sample t))

end Geo05.HMixedProductsSpec
