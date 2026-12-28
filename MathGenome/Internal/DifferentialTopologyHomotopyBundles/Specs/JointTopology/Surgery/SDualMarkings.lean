import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_2

namespace JointTopology.DualData
open HandleData SurgeryData QuadraticTransport
universe u

def markingsType : Prop :=
  ∀ {d k q : ℕ} {L N M : Closed.{u} d} {a : Framing L k q} {D : Cobordism L N}
    (R : Replacement a N) (V : Trace a D),
    V.step.endMap.keep = R.keep → V.step.endMap.insert = R.insert →
    ∀ U : Trace (exchanged R) (turn D), Restores R U.step.endMap →
    ∀ R' : Replacement a M, ∃ (E : Cobordism L M) (V' : Trace a E)
      (U' : Trace (exchanged R') (turn E)),
      V'.step.endMap.keep = R'.keep ∧ V'.step.endMap.insert = R'.insert ∧
      Restores R' U'.step.endMap

end JointTopology.DualData
