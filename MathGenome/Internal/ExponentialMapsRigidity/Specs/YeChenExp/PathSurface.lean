import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Cover
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SubgroupCoverConstruction

noncomputable section

namespace Specs.YeChenExp.PathSurface

open Set Function Topology TopologicalSpace
open Base (Sphere)
open Geometry (sphereCharts IsHolomorphicCover)
open Cover (ComplexAtlas)
open P202Specs.Topology

/-- The trivial-subgroup path quotient, with its endpoint-extension topology. -/
abbrev Surface {U : Set Sphere} (u : U) :=
  SubgroupCover u (⊥ : Subgroup (Pi1 U u))

def projection {U : Set Sphere} {u : U} : Surface u → U :=
  SubgroupCover.endpoint ⊥

def basepoint {U : Set Sphere} (u : U) : Surface u :=
  SubgroupCover.basepoint ⊥

def classOf {U : Set Sphere} {u y : U} (p : Path u y) : Surface u :=
  SubgroupCover.mk ⊥ p

def sheet {U : Set Sphere} {u y : U}
    (a : Path.Homotopic.Quotient u y) (V : Set U) : Set (Surface u) :=
  SubgroupCover.sheet ⊥ a V

/-- A disk in a sphere coordinate with its closed disk still in the domain. -/
structure CoordinateDisk (U : Set Sphere) where
  coord : PartialEquiv Sphere ℂ
  mem_atlas : coord ∈ sphereCharts
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  closed_in_target : Metric.closedBall center radius ⊆ coord.target
  closed_inside : MapsTo coord.symm (Metric.closedBall center radius) U

def CoordinateDisk.carrier {U : Set Sphere} (D : CoordinateDisk U) : Set U :=
  {y | y.val ∈ D.coord.source ∧ D.coord y.val ∈ Metric.ball D.center D.radius}

def EndpointChart {U : Set Sphere} {u : U} (D : CoordinateDisk U)
    (W : Set (Surface u)) (e : W ≃ₜ Metric.ball D.center D.radius) : Prop :=
  ∀ x : W, (e x).val = D.coord (projection x.val).val

def sheetsOver {U : Set Sphere} (u : U) (V : Set U) : Set (Set (Surface u)) :=
  {W | ∃ (y : U) (a : Path.Homotopic.Quotient u y), y ∈ V ∧ W = sheet a V}

/-- Lifted charts have the sheet as their source and the coordinate ball
as their target. Their coordinate on the sheet is the base coordinate of the endpoint. -/
def charts {U : Set Sphere} (u : U) : Set (PartialEquiv (Surface u) ℂ) :=
  {c | ∃ (D : CoordinateDisk U) (y : U) (a : Path.Homotopic.Quotient u y),
    y ∈ D.carrier ∧ c.source = sheet a D.carrier ∧
    c.target = Metric.ball D.center D.radius ∧
    EqOn c (D.coord ∘ Subtype.val ∘ projection) c.source}

abbrev Surface_type := {U : Set Sphere} → U → Type
abbrev projection_type := {U : Set Sphere} → {u : U} → Surface u → U
abbrev basepoint_type := {U : Set Sphere} → (u : U) → Surface u
abbrev classOf_type := {U : Set Sphere} → {u y : U} → Path u y → Surface u
abbrev sheet_type := {U : Set Sphere} → {u y : U} →
  Path.Homotopic.Quotient u y → Set U → Set (Surface u)
abbrev CoordinateDisk_type := Set Sphere → Type
abbrev coordinateDisk : CoordinateDisk_type := CoordinateDisk
abbrev CoordinateDisk.carrier_type := {U : Set Sphere} → CoordinateDisk U → Set U
abbrev EndpointChart_type := ∀ {U : Set Sphere} {u : U} (D : CoordinateDisk U)
  (W : Set (Surface u)), (W ≃ₜ Metric.ball D.center D.radius) → Prop
abbrev sheetsOver_type := {U : Set Sphere} → (u : U) → Set U → Set (Set (Surface u))
abbrev charts_type := {U : Set Sphere} → (u : U) → Set (PartialEquiv (Surface u) ℂ)

def quotient_eq_type : Prop :=
  ∀ {U : Set Sphere} {u y : U} (a b : Path u y),
    classOf a = classOf b ↔ a.Homotopic b

def projection_class_type : Prop :=
  ∀ {U : Set Sphere} {u y : U} (p : Path u y), projection (classOf p) = y

def projection_basepoint_type : Prop :=
  ∀ {U : Set Sphere} (u : U), projection (basepoint u) = u

def disk_basis_type : Prop :=
  ∀ {U : Set Sphere}, IsOpen U →
    ∃ B : Set (Set U), B ⊆ range (CoordinateDisk.carrier (U := U)) ∧
      B.Countable ∧ IsTopologicalBasis B

def sheet_chart_type : Prop :=
  ∀ {U : Set Sphere}, IsOpen U → ∀ {u y : U}
      (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y), y ∈ D.carrier →
    IsOpen (sheet a D.carrier) ∧
    ∃ e : sheet a D.carrier ≃ₜ Metric.ball D.center D.radius,
      EndpointChart D (sheet a D.carrier) e

def disk_sheets_type : Prop :=
  ∀ {U : Set Sphere}, IsOpen U → ∀ (u : U) (D : CoordinateDisk U),
    EvenlyCovered (projection (u := u)) D.carrier

def surface_atlas_type : Prop :=
  ∀ {U : Set Sphere}, IsOpen U → ∀ (u : U),
    ComplexAtlas (charts u)

def holomorphic_projection_type : Prop :=
  ∀ {U : Set Sphere}, IsOpen U → IsConnected U → ∀ (u : U),
    IsHolomorphicCover (charts u) sphereCharts univ U (Subtype.val ∘ projection)

def surface_type : Prop :=
  ∀ {U : Set Sphere}, IsOpen U → IsConnected U →
    (∃ a b c : Sphere, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∀ u : U,
      Surjective (projection (u := u)) ∧ IsCoveringMap (projection (u := u)) ∧
      T2Space (Surface u) ∧ PathConnectedSpace (Surface u) ∧
      SimplyConnectedSpace (Surface u) ∧
      (∀ y : U, Countable (projection (u := u) ⁻¹' {y} : Set (Surface u))) ∧
      ∃ (B : Set (Set U)) (A : Set (Set (Surface u))),
        B ⊆ range (CoordinateDisk.carrier (U := U)) ∧ B.Countable ∧ IsTopologicalBasis B ∧
        A = ⋃ V ∈ B, sheetsOver u V ∧ A.Countable ∧ IsTopologicalBasis A

end Specs.YeChenExp.PathSurface
