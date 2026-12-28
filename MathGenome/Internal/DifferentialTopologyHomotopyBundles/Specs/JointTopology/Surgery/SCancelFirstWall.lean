import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstRelative
noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open Set Filter Topology HandleData SurgeryData SmoothManifolds Domain
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u

def finishWallType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q]
  {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} {c : Collared C},
    e.val ≤ p.w.val → ∀ R : Relative S p G c e, WallRepair R → Nonempty (Presentation G c e)

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
