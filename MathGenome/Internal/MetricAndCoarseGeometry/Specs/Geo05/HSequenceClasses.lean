import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMixedProducts
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HRayClasses

/-! The sequence quotient and its relation to ray classes in D01.04. -/

open Metric

namespace Geo05.SequenceClassSpec

open HMixedProductsSpec
open SegmentSpec (GeodesicRay)
open HSlimSpec (ProductInequality)
open RayClassSpec (RayBoundary rayClass)

universe u

variable {X : Type u} [MetricSpace X]

def abs_gromovProduct_sub_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o p x y : X),
    |gromovProduct o x y - gromovProduct p x y| ≤ dist o p

def mixedProductsDiverge_basepoint_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o p : X) (a b : ℕ → X),
    MixedProductsDiverge o a b ↔ MixedProductsDiverge p a b

def isGromovSequence_basepoint_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o p : X) (a : ℕ → X),
    IsGromovSequence o a ↔ IsGromovSequence p a

def sequenceEquivalentType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, GromovSequence o → GromovSequence o → Prop

/-- Sequences represent the same point when all their mutual products diverge. -/
def sequenceEquivalent {o : X} (a b : GromovSequence o) : Prop :=
  MixedProductsDiverge o a.val b.val

def sequenceEquivalent_equivalence : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {κ : ℝ}, ProductInequality o κ →
    Equivalence (@sequenceEquivalent X _ o)

def SequenceBoundaryType := ∀ {X : Type u} [MetricSpace X], X → Type u

def SequenceBoundary (o : X) : Type u :=
  Quot (@sequenceEquivalent X _ o)

def sequenceClassType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, GromovSequence o → SequenceBoundary o

def sequenceClass {o : X} (a : GromovSequence o) : SequenceBoundary o :=
  Quot.mk _ a

def sequenceClass_eq_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {κ : ℝ}, ProductInequality o κ →
    ∀ a b : GromovSequence o, sequenceClass a = sequenceClass b ↔ sequenceEquivalent a b

def sequenceBoundary_changeOrigin : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o p : X),
    ∃ e : SequenceBoundary o ≃ SequenceBoundary p,
      ∀ (a : GromovSequence o) (b : GromovSequence p), a.val = b.val →
        e (sequenceClass a) = sequenceClass b

def raySamplesType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, GeodesicRay o → ℕ → X

def raySamples {o : X} (a : GeodesicRay o) (n : ℕ) : X :=
  a.val ⟨(n : ℝ), Set.mem_Ici.mpr (Nat.cast_nonneg n)⟩

def raySamples_isGromovSequence : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p : X) (a : GeodesicRay o),
    IsGromovSequence p (raySamples a)

def raySamples_product_lower_bound : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o p : X} {κ : ℝ}, ProductInequality o κ →
    ∀ (a : GeodesicRay o) (b : GeodesicRay p),
      MixedProductsDiverge o (raySamples a) (raySamples b) →
      ∀ t : Set.Ici (0 : ℝ),
        (t : ℝ) - dist o p - 2 * κ ≤ gromovProduct o (a.val t) (b.val t)

def raySamples_dist_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o p : X} {κ : ℝ}, ProductInequality o κ →
    ∀ (a : GeodesicRay o) (b : GeodesicRay p),
      MixedProductsDiverge o (raySamples a) (raySamples b) →
      ∀ t : Set.Ici (0 : ℝ), dist (a.val t) (b.val t) ≤ 3 * dist o p + 4 * κ

def raySamples_mixedProductsDiverge_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o p : X} {κ : ℝ}, ProductInequality o κ →
    ∀ (a : GeodesicRay o) (b : GeodesicRay p),
      MixedProductsDiverge o (raySamples a) (raySamples b) ↔
        hausdorffEDist (Set.range a.val) (Set.range b.val) < ⊤

def rayBoundary_toSequenceBoundary : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {κ : ℝ}, ProductInequality o κ →
    ∃ f : RayBoundary o → SequenceBoundary o, Function.Injective f ∧
      ∀ (a : GeodesicRay o) (b : GromovSequence o), raySamples a = b.val →
        f (rayClass a) = sequenceClass b

end Geo05.SequenceClassSpec
