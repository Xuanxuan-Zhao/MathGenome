import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDeckAction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace JointTopology.Surgery.SEndLift.Spec
open HandleData SurgeryData P202Specs.Topology Set Topology
universe u v

def Good (X : Type u) [TopologicalSpace X] : Prop :=
  LocallyPathConnectedSpace X ∧ SemilocallySimplyConnected X

def Lifted {B : Type u} [TopologicalSpace B] {E : Type v} [TopologicalSpace E]
    (p : E → B) (A : Set B) : Prop :=
  Covering (A.restrictPreimage p) ∧ SimplyConnectedSpace (p ⁻¹' A) ∧
  ∃ e : ContinuousMap.HomotopyEquiv (p ⁻¹' A) E, ⇑e.toFun = Subtype.val

def EndResult {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]
    {E : Type v} [TopologicalSpace E] (p : E → B) (i : X → B) : Prop :=
  Good X ∧ Lifted p (range i) ∧
  ∀ (J : Set ℝ), Convex ℝ J → ∀ (z : J) (j : X × J → B),
    IsEmbedding j → (∀ x, j (x,z) = i x) → Lifted p (range j)

def endLiftType : Prop :=
  ∀ {n : ℕ} {A B : Closed.{u} n} (C : Cobordism A B), ConnectedSpace C.W.X →
    IsHCobordism C → Good C.W.X ∧ PathConnectedSpace C.W.X ∧
    ∀ {E : Type v} [TopologicalSpace E] (p : E → C.W.X), Covering p →
      SimplyConnectedSpace E →
      EndResult p C.incoming.map ∧ EndResult p C.outgoing.map

end JointTopology.Surgery.SEndLift.Spec
