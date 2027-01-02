import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleBlocks
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceLocal

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
open JointTopology HandleData SurgeryData Set Topology Filter Surgery.TraceCharts
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {r : ℝ} {i : Fin m}
abbrev PolarStrip (k q : ℕ) (r : ℝ) :=
  HandleData.Sphere k × HandleData.Sphere q × Both r

structure PolarChart (N : Body.{0} d) (a : Wall k q → N.X) (U : Set N.X) (r : ℝ) where
  map : PolarStrip k q r → N.X
  product : openProduct (ambient (fun p => (p.1.val,p.2.1.val,p.2.2.val))) (charts N.smooth) map
  inside : ∀ p, map p ∈ U
  side : ∀ p, map p ∈ range a ↔ 0 ≤ p.2.2.val
  radial : ∀ p y, y.val = (1 - p.2.2.val) • p.2.1.val → map p = a (p.1,y)

structure Coordinates (C : AttachmentCharts T) where
  radius : ℝ
  pos : 0 < radius
  depth : 4*radius ≤ 1
  near : ∀ p : ↥C.start.base × I, p.2.val < 4*radius →
    range C.start.map ∈ 𝓝[T.region] (C.start.map p)
  incoming : ∀ i, PolarChart T.N (T.foot i) (C.tube i) (2*radius)
  outgoing : ∀ i, PolarChart C.H.M (C.H.insert i) (Tubes.tube C i) radius

/-- The upper collar must be allowed to vary on the inserted side.
Its other side will be prescribed by the retained cylinder lines. -/
structure Upper (C : AttachmentCharts T) (i : Fin m) (r : ℝ) where
  map : PolarStrip q k r → C.H.M.X
  product : openProduct (ambient (fun p => (p.1.val,p.2.1.val,p.2.2.val)))
    (charts C.H.M.smooth) map
  side : ∀ p, map p ∈ range (C.H.insert i) ↔ 0 ≤ p.2.2.val
  center : ∀ p, p.2.2.val = 0 → map p = C.H.insert i (rim (p.1,p.2.1))

namespace Coordinates
variable {C : AttachmentCharts T} (D : Coordinates C) (B : Upper C i D.radius)

/-- On the upper level the retained half of the collar is prescribed
by the chosen extension of the original foot on the lower level. -/
def Aligned : Prop :=
  ∀ p : PolarStrip q k D.radius, p.2.2.val ≤ 0 →
    ∀ t : Both (2*D.radius), t.val = p.2.2.val →
    ∃ x : ↥T.keptSet, B.map p = C.H.keep x ∧
      x.val = (D.incoming i).map (p.2.1,p.1,t)

end Coordinates

def aligned_coordinatesSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (C : AttachmentCharts T), 0 < k → 0 < q →
    ∀ ε : ℝ, 0 < ε → ∃ D : Coordinates C, D.radius < ε ∧
      ∃ B : ∀ i, Upper C i D.radius, ∀ i, D.Aligned (B i)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.RimPlane
