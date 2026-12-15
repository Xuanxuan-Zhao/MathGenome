import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels
import Mathlib.Topology.Order.DenselyOrdered

/-! The initial agreement quotient and the joint comparison-angle limit. -/

open Filter Set
open scoped Topology
open scoped Classical

noncomputable section

namespace Geo05.GermSpec

universe u

variable {X : Type u} [MetricSpace X] {p : X}

/-- A nonconstant segment issued from `p`, parametrized by arclength. -/
structure GermRepresentative (p : X) where
  endpoint : X
  length_pos : 0 < dist p endpoint
  segment : SegmentSpec.UnitSegment p endpoint

def GermRepresentative.length (a : GermRepresentative p) : ℝ :=
  dist p a.endpoint

/-- Evaluation at arclength `s`, extended by the basepoint outside the domain. -/
def GermRepresentative.point (a : GermRepresentative p) (s : ℝ) : X :=
  if h : s ∈ Icc 0 a.length then a.segment.val ⟨s, h⟩ else p

/-- Agreement of the two arclength parametrizations on a common initial interval. -/
def SameGerm (a b : GermRepresentative p) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ a.length ∧ r ≤ b.length ∧
    ∀ s ∈ Icc 0 r, a.point s = b.point s

def germSetoid (p : X) : Setoid (GermRepresentative p) where
  r := SameGerm
  iseqv :=
    ⟨fun a => ⟨a.length, a.length_pos, le_rfl, le_rfl, fun _ _ => rfl⟩,
      fun ⟨r, hr, ha, hb, h⟩ => ⟨r, hr, hb, ha, fun s hs => (h s hs).symm⟩,
      fun ⟨r, hr, ha, _, hab⟩ ⟨s, hs, _, hc, hbc⟩ =>
        ⟨min r s, lt_min hr hs, (min_le_left ..).trans ha, (min_le_right ..).trans hc,
          fun t ht => (hab t ⟨ht.1, ht.2.trans (min_le_left ..)⟩).trans
            (hbc t ⟨ht.1, ht.2.trans (min_le_right ..)⟩)⟩⟩

def GeodesicGerm (p : X) : Type u :=
  Quotient (germSetoid p)

def GermRepresentative.toGerm (a : GermRepresentative p) : GeodesicGerm p :=
  Quotient.mk (germSetoid p) a

/-- Both arclengths approach zero independently from the right. -/
def positiveArclengthPairs : Filter (ℝ × ℝ) :=
  (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))

/-- On the admissible positive arclengths this is the comparison angle of the sampled hinge. -/
def hingeComparisonAngle (k : ℝ) (a b : GermRepresentative p) (st : ℝ × ℝ) : ℝ :=
  Specs.Geo05.KModels.comparisonAngleValue k st.1 st.2 (dist (a.point st.1) (b.point st.2))

def HasHingeAngle (k : ℝ) (a b : GermRepresentative p) (θ : ℝ) : Prop :=
  Tendsto (hingeComparisonAngle k a b) positiveArclengthPairs (𝓝 θ)

def HasGermAngle (k : ℝ) (g h : GeodesicGerm p) (θ : ℝ) : Prop :=
  HasHingeAngle k (Quotient.out (s := germSetoid p) g) (Quotient.out (s := germSetoid p) h) θ

/-- The joint angle limit, with zero as the fallback when it does not exist. -/
def germAngle (k : ℝ) (g h : GeodesicGerm p) : ℝ :=
  if hex : ∃ θ, HasGermAngle k g h θ then Classical.choose hex else 0

abbrev GermRepresentativeValue (p : X) := GermRepresentative p
def GermRepresentativeType := ∀ {X : Type u} [MetricSpace X], X → Type u
def lengthType := ∀ {X : Type u} [MetricSpace X] {p : X}, GermRepresentative p → ℝ
def pointType := ∀ {X : Type u} [MetricSpace X] {p : X}, GermRepresentative p → ℝ → X
def SameGermType := ∀ {X : Type u} [MetricSpace X] {p : X}, GermRepresentative p → GermRepresentative p → Prop
def GeodesicGermType := ∀ {X : Type u} [MetricSpace X], X → Type u
def toGermType := ∀ {X : Type u} [MetricSpace X] {p : X}, GermRepresentative p → GeodesicGerm p
def positiveArclengthPairsType := Filter (ℝ × ℝ)
def hingeComparisonAngleType :=
  ∀ {X : Type u} [MetricSpace X] {p : X}, ℝ → GermRepresentative p → GermRepresentative p → ℝ × ℝ → ℝ
def HasHingeAngleType :=
  ∀ {X : Type u} [MetricSpace X] {p : X}, ℝ → GermRepresentative p → GermRepresentative p → ℝ → Prop
def HasGermAngleType :=
  ∀ {X : Type u} [MetricSpace X] {p : X}, ℝ → GeodesicGerm p → GeodesicGerm p → ℝ → Prop
def germAngleType :=
  ∀ {X : Type u} [MetricSpace X] {p : X}, ℝ → GeodesicGerm p → GeodesicGerm p → ℝ

def toGermEqIffType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} (a b : GermRepresentative p),
    a.toGerm = b.toGerm ↔ SameGerm a b

def distPointBaseType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} (a : GermRepresentative p) {s : ℝ},
    s ∈ Icc 0 a.length → dist (a.point s) p = s

def eventuallyAdmissibleType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} (k : ℝ) (a b : GermRepresentative p),
    ∀ᶠ st in positiveArclengthPairs,
      st.1 ∈ Ioc 0 a.length ∧ st.2 ∈ Ioc 0 b.length ∧
        Specs.Geo05.KModels.angleDefinedValue k st.1 st.2
          (dist (a.point st.1) (b.point st.2))

def eventuallyEqComparisonType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} (k : ℝ) {a a' b b' : GermRepresentative p},
    SameGerm a a' → SameGerm b b' →
      hingeComparisonAngle k a b =ᶠ[positiveArclengthPairs] hingeComparisonAngle k a' b'

def hasGermAngleToGermIffType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} (k : ℝ) (a b : GermRepresentative p) (θ : ℝ),
    HasGermAngle k a.toGerm b.toGerm θ ↔ HasHingeAngle k a b θ

def germAngleEqType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {g h : GeodesicGerm p} {θ : ℝ},
    HasGermAngle k g h θ → germAngle k g h = θ

end Geo05.GermSpec
