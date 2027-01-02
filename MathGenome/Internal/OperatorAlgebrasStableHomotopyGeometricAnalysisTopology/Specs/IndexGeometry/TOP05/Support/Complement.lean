import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjection

noncomputable section
namespace IndexGeometry.TOP05.Complement
open JointTopology JointTopology.Bundles JointTopology.Bundles.Frames

abbrev Mat (K : Type) (N : ℕ) := Matrix (Fin N) (Fin N) K

variable {K : Type} [RCLike K] {X : Type*} [TopologicalSpace X] {N : ℕ}

def OrthogonalOnto (A : Mat K N) (S : Submodule K (Std K N)) : Prop :=
  (∀ v, A.mulVecLin (A.mulVecLin v) = A.mulVecLin v) ∧
  LinearMap.range A.mulVecLin = S ∧
  ∀ v, v ∈ LinearMap.ker A.mulVecLin ↔ ∀ w ∈ S, pairing w v = 0

/-- The inverse on the image is the restriction of r. The complementary
bundle has fibers ker P with the subspace topology and local frames in Splits. -/
def Realizes (V : VBundle K X) (g : V.Metric) (P : X → Mat K N) : Prop :=
  ∃ (i : ∀ x, V.E x →ₗ[K] Std K N) (r : ∀ x, Std K N →ₗ[K] V.E x),
    Continuous (fun p : V.Total => i p.1 p.2) ∧
    Continuous (fun p : X × Std K N => (⟨p.1, r p.1 p.2⟩ : V.Total)) ∧
    (∀ x v, r x (i x v) = v) ∧
    (∀ x v w, pairing (i x v) (i x w) = g.inner x v w) ∧
    (∀ x z, (P x).mulVecLin z = i x (r x z)) ∧
    ∀ x, OrthogonalOnto (P x) (LinearMap.range (i x))

def compactType : Prop :=
  ∀ {K : Type} [RCLike K] {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (V : PlaneBundle K X), (Set.range V.rank).Finite ∧
    ∃ (g : V.Metric) (N : ℕ) (P : C(X,Mat K N)),
      Projection.Splits (VBundle.trivial K X N) (fun x => (P x).mulVecLin) ∧
      ∀ n, Realizes (V.part n) (g n) (fun x => P x.val)

def imageType : Prop :=
  ∀ {K : Type} [RCLike K] {X : Type*} [TopologicalSpace X] {N : ℕ}
    (A : C(X,Mat K N)), (∀ x, A x * A x = A x) →
    Projection.Splits (VBundle.trivial K X N) (fun x => (A x).mulVecLin) ∧
    ∃ P : C(X,Mat K N), ∀ x, OrthogonalOnto (P x) (LinearMap.range (A x).mulVecLin)

end IndexGeometry.TOP05.Complement
