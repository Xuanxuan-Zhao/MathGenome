import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.PathOps
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Extended intrinsic metrics and their finite-distance restrictions (C01.02). -/

open scoped ENNReal

namespace Specs.Geo05.IntrinsicMetric

universe u

/-- A separate copy on which to place the intrinsic metric. -/
structure Copy (X : Type u) : Type u where
  point : X

def CopyType := Type u → Type u

def copyValue : CopyType.{u} := Copy

def ComponentType := ∀ {X : Type u} [MetricSpace X], X → Type u

def componentValue : ComponentType.{u} :=
  fun o => {p : Copy _ // p.point ∈ Intrinsic.finiteDistanceComponentValue o}


def Dominates : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X), edist x y ≤ Intrinsic.intrinsicDistValue x y

def ZeroIff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X), Intrinsic.intrinsicDistValue x y = 0 ↔ x = y

def Symmetric : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X),
    Intrinsic.intrinsicDistValue x y = Intrinsic.intrinsicDistValue y x

def Triangle : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y z : X), Intrinsic.intrinsicDistValue x z ≤
    Intrinsic.intrinsicDistValue x y + Intrinsic.intrinsicDistValue y z

def ExtendedMetric : Prop :=
  ∀ {X : Type u} [MetricSpace X], ∃ m : EMetricSpace (Copy X),
    letI := m
    ∀ x y : Copy X, edist x y = Intrinsic.intrinsicDistValue x.point y.point

def FiniteInComponent : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (x y : Intrinsic.finiteDistanceComponentValue o),
    Intrinsic.intrinsicDistValue (x : X) (y : X) < ⊤

def ComponentMetric : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X), ∃ m : MetricSpace (componentValue o),
    (∀ x y : componentValue o,
      m.dist x y = (Intrinsic.intrinsicDistValue x.val.point y.val.point).toReal ∧
      m.toEDist.edist x y = Intrinsic.intrinsicDistValue x.val.point y.val.point) ∧
    @LipschitzWith _ _ m.toPseudoEMetricSpace inferInstance 1
      (fun x : componentValue o => x.val.point)

def GlobalMetric : Prop :=
  ∀ {X : Type u} [MetricSpace X], (∀ x y : X, Intrinsic.intrinsicDistValue x y < ⊤) →
    ∃ m : MetricSpace (Copy X),
    ∀ x y : Copy X, m.dist x y = (Intrinsic.intrinsicDistValue x.point y.point).toReal ∧
      m.toEDist.edist x y = Intrinsic.intrinsicDistValue x.point y.point

def SubtypeCurveLength : Prop :=
  ∀ {X : Type u} [MetricSpace X] (S : Set X) (γ : ℝ → S) (a b : ℝ),
    Curves.lengthValue (Subtype.val ∘ γ : ℝ → X) a b = Curves.lengthValue γ a b

def SubtypeIntrinsicDist : Prop :=
  ∀ {X : Type u} [MetricSpace X] {S : Set X} (x y : S),
    Intrinsic.intrinsicDistValue x y =
      ⨅ p : Path x y, Curves.lengthValue (Subtype.val ∘ p.extend : ℝ → X) 0 1

end Specs.Geo05.IntrinsicMetric
