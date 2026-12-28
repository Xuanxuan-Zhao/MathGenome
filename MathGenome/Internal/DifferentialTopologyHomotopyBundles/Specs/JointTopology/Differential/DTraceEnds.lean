import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceMorse

namespace JointTopology.TraceMorse.EndContracts
open SmoothManifolds ModelData HandleData SurgeryData Set
universe u

def outgoingType : Prop :=
  ∀ {d k q : ℕ} {W : Body.{u} (d+1)} {B : Set W.X} {ks : List ℕ}
    {a : Wall k q → W.X}, Stage W B ks → framed W a → Disjoint B (range a) →
    ∃ (L : Closed.{u} d) (F : Face W L), range F.map = boundary W.smooth \ B ∧
      ∃ A : Framing L k q, F.map ∘ A.a = a

def normalizeType : Prop :=
  ∀ {d : ℕ} {W : Body.{u} (d+1)} {B : Set W.X} {ks : List ℕ}
    {L : Closed.{u} d} (F : Face W L) (U : Collar L.smooth W F.map),
    Stage W B ks → range F.map = boundary W.smooth \ B →
    ∃ h, Good W B ks h ∧ ∃ ε : ℝ, 0 < ε ∧ ε < U.width ∧
      ∀ p, p.2.val < ε → h (U.j p) = 1 - p.2.val

def realizeType : Prop :=
  ∀ {d : ℕ} {L M : Closed.{u} d} {C : Cobordism L M} (D : Collared C)
    {ks : List ℕ}, Stage C.W (range C.incoming.map) ks → ∃ h, Height D ks h

end JointTopology.TraceMorse.EndContracts
