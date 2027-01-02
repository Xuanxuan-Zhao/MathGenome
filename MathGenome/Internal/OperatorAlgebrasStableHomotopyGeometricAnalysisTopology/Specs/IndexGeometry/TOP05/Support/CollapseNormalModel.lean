import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalData
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularParametrizations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleData
open scoped QuotientGroup
open Bundle P202.MetricData
namespace IndexGeometry.TOP05
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n m k : ℕ} {a b : SmoothManifolds.ModelKind} {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y]

structure NormalModel (k : ℕ) (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (Euclidean k) E)] where
  plane : PlaneBundle ℝ X
  rank : ∀ x, plane.rank x = k
  fiber : ∀ x, E x ≃ₗ[ℝ] plane.Fiber x
  total : TotalSpace (Euclidean k) E ≃ₜ plane.Total
  formula : ∀ x v, total ⟨x,v⟩ = plane.point x (fiber x v)
  metric : CompactSpace X → Nonempty plane.Metric

namespace NormalModelSpec
variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean k) E)]

def smooth : Prop :=
  ∀ {n k : ℕ} {a : SmoothManifolds.ModelKind} {X ι : Type} [TopologicalSpace X]
    {S : SmoothManifold n a X} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (Euclidean k) E)],
    SmoothVectorBundle S k ι E → Nonempty (NormalModel k E)

def laws : Prop :=
  ∀ {k : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (Euclidean k) E)]
    (M : NormalModel k E) (x : X),
    M.total ⟨x,0⟩ = M.plane.point x 0 ∧
    ∀ (t : ℝ) (v : E x), M.total ⟨x,t • v⟩ = M.plane.point x (t • M.fiber x v)

open Specs.Geo0702.Focal.FocalData in
def exponential : Prop :=
  ∀ {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold m .euclidean Y}
    {f : X → Y} {g : RiemannianMetric S} {h : RiemannianMetric T}
    (D : EmbeddedSubmanifold S T f g h),
    letI := (normalBundle D).topology
    ∃ M : NormalModel (m-n) (fun x =>
      Specs.Geo0702.Immersion.ImmersionData.NormalFiber D.immersion D.geometry.ambientMetric x),
      ∀ x, ∃ q : SmoothManifolds.QuotientData.QuotientFiber (E := fun y : X => SmoothManifolds.TangentData.TangentSpace T (f y)) (fun y => LinearMap.range (D.immersion.differential y)) x ≃ₗ[ℝ] M.plane.Fiber x,
        ∀ v, M.total ⟨x,v⟩ = M.plane.point x (q (Submodule.Quotient.mk v.val))

open Specs.Geo06.TubularParametrizations
open SmoothManifolds.BundleOperationsData

def collared : Prop :=
  ∀ {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}
    (N : NormalBundle S T Subtype.val),
    letI := normalTopology N
    ∃ M : NormalModel (m-n) (NormalFiber N), ∀ x w,
      M.total ⟨x,normalProjection N x w⟩ =
        M.plane.point x (M.fiber x (Submodule.Quotient.mk w))
end NormalModelSpec
end IndexGeometry.TOP05
