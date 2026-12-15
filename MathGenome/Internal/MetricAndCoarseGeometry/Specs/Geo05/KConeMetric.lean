import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KDirections
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChord

set_option autoImplicit false

noncomputable section

namespace Geo05.ConeSpec

open DirectionSpec

universe u

variable {X : Type u} [MetricSpace X] {k : ℝ} {p : X}

/-- The vertex is present even when the space of directions is empty. -/
inductive TangentCone (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p) : Type u
  | vertex
  | radial (r : Set.Ioi (0 : ℝ)) (ξ : SpaceOfDirections h)

variable {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p}

def radius : TangentCone hCBB h → ℝ
  | .vertex => 0
  | .radial r _ => r

/-- The quotient map on pairs, with all zero-radius pairs sent to the vertex. -/
def fromPair (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p)
    (r : Set.Ici (0 : ℝ)) (ξ : SpaceOfDirections h) : TangentCone hCBB h :=
  if hr : 0 < r.val then .radial ⟨r, hr⟩ ξ else .vertex

/-- The chord formula and its extension to the vertex. -/
def coneDist : TangentCone hCBB h → TangentCone hCBB h → ℝ
  | .vertex, b => radius b
  | .radial r _, .vertex => r
  | .radial r ξ, .radial s η => Specs.Geo05.KChord.chordValue r s (dist ξ η)

def carrierType :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X},
    ComparisonSpec.locallyCBB k X → AngleMetricExists k p → Type u

abbrev tangentConeValue (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p) :=
  TangentCone hCBB h

abbrev vertexValue : TangentCone hCBB h := TangentCone.vertex

abbrev radialValue (r : Set.Ioi (0 : ℝ)) (ξ : SpaceOfDirections h) : TangentCone hCBB h :=
  TangentCone.radial r ξ

def vertexType :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p}, TangentCone hCBB h

def radialType :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p},
    Set.Ioi (0 : ℝ) → SpaceOfDirections h → TangentCone hCBB h

def radiusType :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p},
    TangentCone hCBB h → ℝ

def fromPairType :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p),
    Set.Ici (0 : ℝ) → SpaceOfDirections h → TangentCone hCBB h

def coneDistType :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p},
    TangentCone hCBB h → TangentCone hCBB h → ℝ

def fromPair_eq_vertexType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p)
    (r : Set.Ici (0 : ℝ)) (ξ : SpaceOfDirections h),
    fromPair hCBB h r ξ = .vertex ↔ r.val = 0

def fromPair_eq_iffType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p)
    (r s : Set.Ici (0 : ℝ)) (ξ η : SpaceOfDirections h),
    fromPair hCBB h r ξ = fromPair hCBB h s η ↔
      (r.val = 0 ∧ s.val = 0) ∨ (r = s ∧ ξ = η)

def radius_fromPairType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p)
    (r : Set.Ici (0 : ℝ)) (ξ : SpaceOfDirections h),
    radius (fromPair hCBB h r ξ) = r.val

def dist_fromPairType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p)
    (r s : Set.Ici (0 : ℝ)) (ξ η : SpaceOfDirections h),
    coneDist (fromPair hCBB h r ξ) (fromPair hCBB h s η) =
      Specs.Geo05.KChord.chordValue r s (dist ξ η)

def dist_vertex_leftType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p}
    (x : TangentCone hCBB h), coneDist .vertex x = radius x

def dist_vertex_rightType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p}
    (x : TangentCone hCBB h), coneDist x .vertex = radius x

def radius_diff_le_distType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p}
    (x y : TangentCone hCBB h), |radius x - radius y| ≤ coneDist x y

def dist_le_radius_addType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p}
    (x y : TangentCone hCBB h), coneDist x y ≤ radius x + radius y

def eq_vertex_of_isEmptyType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    {hCBB : ComparisonSpec.locallyCBB k X} {h : AngleMetricExists k p},
    IsEmpty (SpaceOfDirections h) → ∀ x : TangentCone hCBB h, x = .vertex

def metricExistsType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {p : X}
    (hCBB : ComparisonSpec.locallyCBB k X) (h : AngleMetricExists k p),
    ∃ m : MetricSpace (TangentCone hCBB h), ∀ x y,
      @dist _ m.toDist x y = coneDist x y

end Geo05.ConeSpec
