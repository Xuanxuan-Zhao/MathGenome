import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HDiffDisk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology P202.Topology P202.Topology.DiskCollar
namespace JointTopology.Homotopy.C3_9.Spec
open HCG.Spec HPrism.Spec HTransport.Spec HDiffDisk.Spec C1_5.Spec

def lifting : Prop := diskType.{u,v} ∧ extensionType.{u,v}

variable {m : ℕ} {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
abbrev Filling (p : C(E,B)) (a : C(Cube m,B)) :=
  {l : C(Cube m,E) // ∀ x, p (l x) = a x}

variable {p : C(E,B)} {a : C(Cube m,B)}
def agree (l r : Filling p a) := ∀ x ∈ bd m, l.val x = r.val x

def vertical (l r : Filling p a) : Prop :=
  ∃ H : C(Prism m,E), (∀ x, H (x,0) = l.val x) ∧ (∀ x, H (x,1) = r.val x) ∧
    (∀ x t, p (H (x,t)) = a x) ∧ ∀ x ∈ bd m, ∀ t, H (x,t) = l.val x

/-- The first filling is positive. The collapsed pole is the center of the
second disk. Both the chart and the point of trivialization are arbitrary. -/
def differences : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Generated E] [Generated B] (p : C(E,B)), IsHurewiczFibration.{u,v,u} p →
    ∀ (n : ℕ) (e : Frame (n+2)) (a : C(Cube (n+2),B)) (c : Cube (n+2))
      (f), Trivializes p a c f → SimplyConnectedSpace (Fiber p (a c)) →
    ∃ T : Filling p a → C(ClosedDisk (n+2),Fiber p (a c)),
      (∀ l x, T l (e.d x) = f (pair (l.val x) x (l.property x))) ∧
      ∀ r : Filling p a,
        (∀ l, agree l r → ∃ h : Same (T l) (T r),
          cubeClass (glued e (T l) (T r) h) = 1 ↔ vertical l r) ∧
        (∀ b : HigherPi (n+2) _ (T r (center _)),
          ∃ l, agree l r ∧ ∃ h : Same (T l) (T r), cubeClass (glued e (T l) (T r) h) = b) ∧
        (∀ y (d d' : Path (T r (center _)) y),
          CubeCollar.equiv (n := n+1) d = CubeCollar.equiv d')

end JointTopology.Homotopy.C3_9.Spec
