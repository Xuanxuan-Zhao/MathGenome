import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskFillingCorrection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMarkedDisk

noncomputable section
universe u v
open scoped unitInterval
open P202Specs.Topology P202.Topology P202.Topology.DiskCollar
namespace JointTopology.Homotopy.HDiffDisk.Spec

structure Frame (m : ℕ) where
  d : UnitCube m ≃ₜ ClosedDisk m
  bd : ∀ z, z ∈ CubeBoundary m ↔ d z ∈ DiskBoundary m

def frames : Prop := ∀ m, Nonempty (Frame m)

variable {m : ℕ} {X : Type u} [TopologicalSpace X]

def Same (f g : C(ClosedDisk m,X)) := ∀ z ∈ DiskBoundary m, f z = g z

def pull (e : Frame m) (a : C(ClosedDisk m,X)) {x : X}
    (h : ∀ z ∈ DiskBoundary m, a z = x) : CubeMap m x :=
  ⟨a.comp ⟨e.d,e.d.continuous⟩, fun z hz => h _ ((e.bd z).mp hz)⟩

/-- The inner half-radius disk is f. The outer collar traverses g
from its rim to its center, with the outermost sphere collapsed. -/
def glued (e : Frame m) (f g : C(ClosedDisk m,X)) (h : Same f g) :
    CubeMap m (g (center m)) :=
  pull e (normalize f g h) (fun _ hz => normalize_boundary f g h hz)

def inward (p : ClosedDisk m) : Path p (center m) where
  toFun t := dilate (1 - (t : ℝ)) p
  continuous_toFun := by
    unfold dilate
    apply continuous_project.comp
    fun_prop
  source' := by simp
  target' := by simp [dilate]

variable {n : ℕ}

/-- Mark the seam at the zero corner and return the glued class there. -/
def change (e : Frame (n+1)) (g : C(ClosedDisk (n+1),X)) :
    HigherPi (n+1) X (g (e.d 0)) ≃* HigherPi (n+1) X (g (center _)) :=
  CubeCollar.equiv ((inward (e.d 0)).map g.continuous)

def diff (e : Frame (n+1)) (f g : C(ClosedDisk (n+1),X)) (h : Same f g) :=
  (change e g).symm (cubeClass (glued e f g h))

/-- Restore the original boundary outside the inner half-radius disk. -/
def put (e : Frame m) (g : C(ClosedDisk m,X)) (a : CubeMap m (g (center m))) :=
  restore g (a.val.comp ⟨e.d.symm,e.d.symm.continuous⟩)
    (fun z hz => GenLoop.boundary a _ ((e.bd _).mpr (by simpa using hz)))

def vanishing : Prop :=
  ∀ (n : ℕ) (e : Frame (n+2)) (X : Type u) [TopologicalSpace X]
    (f g : C(ClosedDisk (n+2),X)) (h : Same f g),
    diff e f g h = 1 ↔ ContinuousMap.HomotopicRel f g (DiskBoundary _)

def naturality : Prop :=
  ∀ (n : ℕ) (e : Frame (n+2)) (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] (k : C(X,Y))
    (f g : C(ClosedDisk (n+2),X)) (h : Same f g),
    higherInduced (n+1) ⟨k,rfl⟩ (diff e f g h) =
      diff e (k.comp f) (k.comp g) (fun z hz => congrArg k (h z hz))

/-- The first half-cube in the restored inner disk is the insertion ball.
The zero insertion gives a representative rel boundary of f. Any signed
class can be used, with transport along the common outer collar. -/
def insertion : Prop :=
  ∀ (n : ℕ) (e : Frame (n+2)) (X : Type u) [TopologicalSpace X]
    (f g : C(ClosedDisk (n+2),X)) (h : Same f g),
    let ins := fun a => put e g (GenLoop.transAt 0 a (glued e f g h))
    C1_3.Spec.Absolute ((inward (e.d 0)).map g.continuous) (change e g) ∧
    ContinuousMap.HomotopicRel f (ins GenLoop.const) (DiskBoundary _) ∧
    (∀ a (t : I), ins a (dilate (1 - (t : ℝ)/2) (e.d 0)) = g (inward (e.d 0) t)) ∧
    ∀ c : HigherPi (n+2) X (g (e.d 0)),
      (∃ a, cubeClass a = change e g c) ∧
      ∀ a, cubeClass a = change e g c →
        ∃ h' : Same (ins a) g, diff e (ins a) g h' = diff e f g h * c

end JointTopology.Homotopy.HDiffDisk.Spec
