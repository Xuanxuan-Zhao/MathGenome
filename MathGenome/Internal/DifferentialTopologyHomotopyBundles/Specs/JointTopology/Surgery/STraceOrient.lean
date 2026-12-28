import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_1

namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData OrientationData TraceData Set
universe u

def orientTraceType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    {P : Joined (topFoot a)} {D : Prepared P} (A : Prepared.Atlas D)
    {M : Closed.{u} d} (F : Face A.body L) (G : Face A.body M)
    (sep : Disjoint (range F.incl) (range G.incl))
    (cov : range F.incl ∪ range G.incl = univ),
    let C := Cobordism.mk A.body P.compact F G sep cov
    ∀ (T : Trace a C), F.map = P.bottom → T.step.glue.block = P.block →
      T.step.glue.rounding.zone = D.zone →
      ∀ o h, Reversing a o h →
        ∃ (w : Orientation C.W.smooth) (b : Orientation M.smooth),
          compatible (A := ⟨L,o⟩) (B := ⟨M,b⟩) C w ∧ CenterSign T w h

end JointTopology.Surgery.TraceCharts
