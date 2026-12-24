import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LoopModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SubgroupCoverConstruction

noncomputable section

namespace YeChenII.PathSpaceSpec

open Set TopologicalSpace D12Complex P202Specs.Topology
open scoped unitInterval

/-- The trivial-subgroup path quotient identifies paths with the same endpoint
exactly when they are homotopic fixing both endpoints. -/
abbrev Surface {U : Set DiskSpec.S} (u : U) :=
  SubgroupCover u (⊥ : Subgroup (Pi1 U u))

abbrev Surface_type := {U : Set DiskSpec.S} → U → Type

def projection {U : Set DiskSpec.S} {u : U} : Surface u → U :=
  SubgroupCover.endpoint ⊥

abbrev projection_type := {U : Set DiskSpec.S} → {u : U} → Surface u → U

def basepoint {U : Set DiskSpec.S} (u : U) : Surface u :=
  SubgroupCover.basepoint ⊥

abbrev basepoint_type := {U : Set DiskSpec.S} → (u : U) → Surface u

def classOf {U : Set DiskSpec.S} {u y : U} (a : Path u y) : Surface u :=
  SubgroupCover.mk ⊥ a

abbrev classOf_type := {U : Set DiskSpec.S} → {u y : U} → Path u y → Surface u

def sheet {U : Set DiskSpec.S} {u y : U}
    (a : Path.Homotopic.Quotient u y) (B : Set U) : Set (Surface u) :=
  SubgroupCover.sheet ⊥ a B

abbrev sheet_type := {U : Set DiskSpec.S} → {u y : U} →
  Path.Homotopic.Quotient u y → Set U → Set (Surface u)

/-- A coordinate disk whose closed disk is contained in the base domain. -/
structure CoordinateDisk (U : Set DiskSpec.S) where
  coord : SphereCoordinate
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  closed_inside : MapsTo (sphereCoordinate coord).symm (Metric.closedBall center radius) U

def CoordinateDisk.carrier {U : Set DiskSpec.S} (D : CoordinateDisk U) : Set U :=
  {y | y.val ∈ (sphereCoordinate D.coord).source ∧
    sphereCoordinate D.coord y.val ∈ Metric.ball D.center D.radius}

/-- A chart on an endpoint-extension sheet is exactly the corresponding
base coordinate applied to the endpoint. -/
def EndpointChart {U : Set DiskSpec.S} {u : U} (D : CoordinateDisk U)
    (W : Set (Surface u)) (e : W ≃ₜ Metric.ball D.center D.radius) : Prop :=
  ∀ x : W, (e x).val = sphereCoordinate D.coord (projection x.val).val

def quotient_eq_type : Prop :=
  ∀ {U : Set DiskSpec.S} {u y : U} (a b : Path u y),
    classOf a = classOf b ↔ a.Homotopic b

def disk_basis_type : Prop :=
  ∀ {U : Set DiskSpec.S}, IsOpen U →
    ∃ B : Set (Set U), B ⊆ range (CoordinateDisk.carrier (U := U)) ∧
      B.Countable ∧ IsTopologicalBasis B

def sheet_chart_type : Prop :=
  ∀ {U : Set DiskSpec.S}, IsOpen U → ∀ {u y : U}
      (D : CoordinateDisk U) (a : Path.Homotopic.Quotient u y), y ∈ D.carrier →
    IsOpen (sheet a D.carrier) ∧
    ∃ e : sheet a D.carrier ≃ₜ Metric.ball D.center D.radius,
      EndpointChart D (sheet a D.carrier) e

/-- The coordinate expression on overlaps is the holomorphic change of
sphere coordinates, for the projection as well as for changes of sheet charts. -/
def sheet_transition_type : Prop :=
  ∀ {U : Set DiskSpec.S} {u : U} (D E : CoordinateDisk U)
    {W : Set (Surface u)} (e : W ≃ₜ Metric.ball D.center D.radius),
    EndpointChart D W e → ∀ x : W,
    (projection x.val).val ∈ (sphereCoordinate D.coord).source →
    (projection x.val).val ∈ (sphereCoordinate E.coord).source →
    ∃ F : ℂ → ℂ, HolomorphicGermAt F (e x).val ∧
      ∀ z : Metric.ball D.center D.radius,
      (projection (e.symm z).val).val ∈ (sphereCoordinate D.coord).source →
        F z.val = sphereCoordinate E.coord (projection (e.symm z).val).val

def disk_sheets_type : Prop :=
  ∀ {U : Set DiskSpec.S}, IsOpen U → ∀ (u : U) (D : CoordinateDisk U),
    EvenlyCovered (projection (u := u)) D.carrier

def surface_type : Prop :=
  ∀ {U : Set DiskSpec.S}, IsOpen U → IsConnected U →
    (∃ a b c : DiskSpec.S, a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∀ u : U,
      LiftSpec.SurjectiveCover (projection (u := u)) ∧
      T2Space (Surface u) ∧ PathConnectedSpace (Surface u) ∧
      SimplyConnectedSpace (Surface u) ∧
      (∀ y : U, Countable (projection (u := u) ⁻¹' {y} : Set (Surface u))) ∧
      ∃ (B : Set (Set U)) (A : Set (Set (Surface u))),
        B ⊆ range (CoordinateDisk.carrier (U := U)) ∧ B.Countable ∧ IsTopologicalBasis B ∧
        A = {W | ∃ (V : Set U) (y : U) (a : Path.Homotopic.Quotient u y), V ∈ B ∧
          y ∈ V ∧ W = sheet a V} ∧ A.Countable ∧ IsTopologicalBasis A

end YeChenII.PathSpaceSpec
