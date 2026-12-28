import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelSignedModel

noncomputable section
namespace JointTopology.Cancellation
open HandleData SurgeryData FramedFilling FlowCollar Set Filter Topology
open CancelData (Point Width Radius Y P H Q B firstRegion secondRegion)
open Radial (longitude)
open SmoothManifolds RimData FramedExpansion
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}

namespace Prepared
variable (p : Prepared J N)
def axial (x : Point k q) (y : M.X) : Prop :=
  ∃ v : Wide (q+1) k p.b, y = p.j v ∧ ‖v.2.val‖ < p.b ∧
    p.axes.split v.1.val = (-Real.sqrt (1-‖x.2.2‖^2),x.2.2) ∧
    p.D v.1.val = 3 - Real.sqrt (1-‖x.2.2‖^2) ∧
    (∃ t : ℝ, 0 < t ∧ v.2.val = t • x.1) ∧
    long p.D v.1 v.2.val = -x.2.1 - P x
end Prepared
end JointTopology.Cancellation
namespace JointTopology.Cancellation.SignedChart.PlaneChart
open Set Topology Filter HandleData SurgeryData FramedFilling FramedExpansion RimData
open CancelData (Point P Y Q)
open Radial (longitude)
open SmoothManifolds
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
  (p : Prepared J N)

def rimOpen : Set (V k × V q) := {y | longitude y.2 (y.1,0) < p.σ}
/-- Local coordinates through the first rim, before adjoining the
remaining flat disks. The image control in the extended free chart
is needed to rule out remote intersections with the flat disks. -/
structure Annulus (p : Prepared J N) where
  put : rimOpen p → L.X
  product : openProduct (ambient Subtype.val) (charts L.smooth) put
  bound : ∀ x : rimOpen p, ∀ z : complement a, put x = z.val →
    ∃ v, J.keep z = p.j v ∧ long p.D v.1 v.2.val < p.σ
  through : ∀ x : rimOpen p, ‖x.val.2‖ < p.ρ → ‖x.val.1‖^2 < 3 →
    p.w.val < longitude x.val.2 (x.val.1,0) →
    ∃ z : complement a, put x = z.val ∧ p.axial (x.val.1,0,x.val.2) (J.keep z)

def rimChartType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (S : Step C.outgoing D.outgoing a)
    (p : Prepared S.endMap N), ∃ R : Annulus p, ∀ v : Wall k (q+1),
    let x := FirstChart.block p.axes (v.1.val,v.2.val)
    ∃ y : rimOpen p, y.val = (x.1,x.2.2) ∧ R.put y = a.a v

end JointTopology.Cancellation.SignedChart.PlaneChart
