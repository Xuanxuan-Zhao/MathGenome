import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Specifications for arclength paths stopped at a finite length or continued as rays. -/

namespace Geo05.StoppedPathSpec

open Set
open scoped ENNReal

universe u

noncomputable section

abbrev Time := Ici (0 : ℝ)

def zeroTime : Time := ⟨0, by simp [Time]⟩

/-- The minimum is finite even when the path length is infinite. -/
def clip (L : ℝ≥0∞) (t : Time) : ℝ :=
  ENNReal.truncateToReal (ENNReal.ofReal t.val) L

theorem clip_top (t : Time) : clip ⊤ t = t.val := by
  simp [clip, ENNReal.truncateToReal, ENNReal.toReal_ofReal t.property]

theorem clip_ofReal (a : ℝ) (ha : 0 ≤ a) (t : Time) :
    clip (ENNReal.ofReal a) t = min t.val a := by
  rcases le_total t.val a with h | h
  · rw [clip, ENNReal.truncateToReal, min_eq_left (ENNReal.ofReal_le_ofReal h),
      ENNReal.toReal_ofReal t.property, min_eq_left h]
  · rw [clip, ENNReal.truncateToReal, min_eq_right (ENNReal.ofReal_le_ofReal h),
      ENNReal.toReal_ofReal ha, min_eq_right h]

theorem clip_finite {L : ℝ≥0∞} (h : L ≠ ⊤) (t : Time) :
    clip L t = min t.val L.toReal := by
  conv_lhs => rw [← ENNReal.ofReal_toReal h]
  exact clip_ofReal _ ENNReal.toReal_nonneg t

theorem clip_zero (L : ℝ≥0∞) : clip L zeroTime = 0 := by
  simp [clip, zeroTime, ENNReal.truncateToReal]

theorem clip_nonneg (L : ℝ≥0∞) (t : Time) : 0 ≤ clip L t :=
  ENNReal.toReal_nonneg

variable {X : Type u} [MetricSpace X] {o x : X}

/-- The subtype has the topology induced by extended length and the compact-open curve. -/
abbrev StoppedPath (o : X) :=
  {p : ℝ≥0∞ × C(Time, X) // p.2 zeroTime = o ∧
    ∀ s t : Time, dist (p.2 s) (p.2 t) = |clip p.1 s - clip p.1 t|}

abbrev stoppedPathTopology (o : X) : TopologicalSpace (StoppedPath o) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

def length (p : StoppedPath o) : ℝ≥0∞ := p.val.1

def curve (p : StoppedPath o) : C(Time, X) := p.val.2

abbrev Finite (o : X) := {p : StoppedPath o // length p ≠ ⊤}

abbrev Infinite (o : X) := {p : StoppedPath o // length p = ⊤}

def endTime (p : Finite o) : Time := ⟨(length p.val).toReal, ENNReal.toReal_nonneg⟩

def endpoint (p : Finite o) : X := curve p.val (endTime p)

theorem dist_endpoint (p : Finite o) : dist o (endpoint p) = (length p.val).toReal := by
  calc
    dist o (endpoint p) = dist (curve p.val zeroTime) (curve p.val (endTime p)) :=
      congrArg (fun y => dist y (endpoint p)) p.val.property.1.symm
    _ = |clip (length p.val) zeroTime - clip (length p.val) (endTime p)| :=
      p.val.property.2 _ _
    _ = (length p.val).toReal := by
      rw [clip_zero, clip_finite p.property]
      simp [endTime, abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (length p.val).toReal)]

/-- Clamp an arclength parameter to the closed interval of a segment. -/
def segmentTime (o x : X) (t : Time) : SegmentSpec.ArcInterval o x :=
  ⟨min t.val (dist o x), le_min t.property dist_nonneg, min_le_right _ _⟩

/-- Continue a segment constantly after its endpoint. -/
def ofSegment (p : SegmentSpec.UnitSegment o x) : Finite o := by
  refine ⟨⟨(ENNReal.ofReal (dist o x),
    ⟨p.val ∘ segmentTime o x, p.property.1.continuous.comp
      ((continuous_subtype_val.min continuous_const).subtype_mk _)⟩), ?_, ?_⟩, ?_⟩
  · change p.val (segmentTime o x zeroTime) = o
    rw [show segmentTime o x zeroTime = SegmentSpec.arcStart o x from
      Subtype.ext (min_eq_left dist_nonneg)]
    exact p.property.2.1
  · intro s t
    change dist (p.val (segmentTime o x s)) (p.val (segmentTime o x t)) =
      |clip (ENNReal.ofReal (dist o x)) s - clip (ENNReal.ofReal (dist o x)) t|
    rw [p.property.1.dist_eq, clip_ofReal _ dist_nonneg, clip_ofReal _ dist_nonneg]
    rfl
  · exact ENNReal.ofReal_ne_top

/-- Restrict a finite stopped path to its arclength interval. -/
def toSegment (p : Finite o) : SegmentSpec.UnitSegment o (endpoint p) := by
  refine ⟨fun t => curve p.val ⟨t.val, t.property.1⟩, ?_, p.val.property.1, ?_⟩
  · apply isometry_iff_dist_eq.mpr
    intro s t
    change dist (p.val.val.2 ⟨s.val, s.property.1⟩)
      (p.val.val.2 ⟨t.val, t.property.1⟩) = dist s t
    rw [p.val.property.2, show p.val.val.1 = length p.val from rfl,
      clip_finite p.property, clip_finite p.property]
    change |min s.val (length p.val).toReal - min t.val (length p.val).toReal| = dist s t
    rw [min_eq_left (s.property.2.trans_eq (dist_endpoint p)),
      min_eq_left (t.property.2.trans_eq (dist_endpoint p))]
    rfl
  · exact congrArg (fun t : Time => curve p.val t) (Subtype.ext (dist_endpoint p))

/-- Regard an arclength ray as a stopped path of infinite length. -/
def ofRay (r : SegmentSpec.GeodesicRay o) : Infinite o :=
  ⟨⟨(⊤, ⟨r.val, r.property.1.continuous⟩), r.property.2, fun s t => by
    change dist (r.val s) (r.val t) = |clip ⊤ s - clip ⊤ t|
    rw [r.property.1.dist_eq, clip_top, clip_top]
    rfl⟩, rfl⟩

/-- At infinite length the whole curve is a unit ray. -/
def toRay (p : Infinite o) : SegmentSpec.GeodesicRay o := by
  refine ⟨curve p.val, isometry_iff_dist_eq.mpr fun s t => ?_, p.val.property.1⟩
  change dist (p.val.val.2 s) (p.val.val.2 t) = dist s t
  rw [p.val.property.2, show p.val.val.1 = ⊤ from p.property, clip_top, clip_top]
  rfl

/-! The conversions preserve evaluation and are inverse on each length stratum. -/

def finiteSegmentEquivalence : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X),
    ∃ e : (Σ x : X, SegmentSpec.UnitSegment o x) ≃ Finite o,
      (∀ p, e p = ofSegment p.2) ∧
      ∀ p, e.symm p = ⟨endpoint p, toSegment p⟩

def rayEquivalence : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X),
    ∃ e : SegmentSpec.GeodesicRay o ≃ Infinite o,
      (∀ r, e r = ofRay r) ∧ ∀ p, e.symm p = toRay p

def apply_clip : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p : StoppedPath o) (t : Time),
    curve p t = curve p ⟨clip (length p) t, clip_nonneg _ _⟩

def dist_origin : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p : StoppedPath o) (t : Time),
    dist o (curve p t) = clip (length p) t

def StoppedPathType := ∀ {X : Type u} [MetricSpace X], X → Type u
def stoppedPathTopologyType :=
  ∀ {X : Type u} [MetricSpace X] (o : X), TopologicalSpace (StoppedPath o)
def lengthType := ∀ {X : Type u} [MetricSpace X] {o : X}, StoppedPath o → ℝ≥0∞
def curveType := ∀ {X : Type u} [MetricSpace X] {o : X}, StoppedPath o → C(Time, X)
def endTimeType := ∀ {X : Type u} [MetricSpace X] {o : X}, Finite o → Time
def endpointType := ∀ {X : Type u} [MetricSpace X] {o : X}, Finite o → X
def ofSegmentType :=
  ∀ {X : Type u} [MetricSpace X] {o x : X}, SegmentSpec.UnitSegment o x → Finite o
def toSegmentType :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p : Finite o), SegmentSpec.UnitSegment o (endpoint p)
def ofRayType := ∀ {X : Type u} [MetricSpace X] {o : X}, SegmentSpec.GeodesicRay o → Infinite o
def toRayType := ∀ {X : Type u} [MetricSpace X] {o : X}, Infinite o → SegmentSpec.GeodesicRay o
def dist_endpointType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p : Finite o),
    dist o (endpoint p) = (length p.val).toReal

end

end Geo05.StoppedPathSpec
