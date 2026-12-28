import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

namespace JointTopology.Surgery.ModelTrace
open HandleData SurgeryData QuadraticData
universe u

/-- A presentation on the given quadratic cobordism, fixing both maps of its
outgoing replacement, including the whole complement and the common rim. -/
def modelTraceType : Prop :=
  ∀ {d k q : ℕ} {L N : Closed.{u} d} {a : Framing L k q} {b : ℝ}
    {D : Cobordism L N} (G : Gluing a b D), ∃ V : Trace a D,
      V.step.endMap.keep = G.replacement.keep ∧
      V.step.endMap.insert = G.replacement.insert

end JointTopology.Surgery.ModelTrace
