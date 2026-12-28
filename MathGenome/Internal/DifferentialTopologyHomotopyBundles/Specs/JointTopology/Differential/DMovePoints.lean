import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace JointTopology.MovePoints
open SmoothManifolds ModelData Set
universe u

def Motion {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n k M) (U : Set M) (x y : M) : Prop :=
  ∃ f : M → M, IsDiffeomorphism S S f ∧ f x = y ∧
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ ∀ z ∉ K, f z = z

def localMotionType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n k M), IsBoundaryless S →
    ∀ U : Set M, IsOpen U → IsPreconnected U → ∀ x ∈ U, ∀ y ∈ U, Motion S U x y

def offPlaneType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n .euclidean M)
    (c : ModelChart n .euclidean M), c ∈ S.smoothStructure.val →
    ∀ U : Set M, IsOpen U → U ⊆ c.source → ∀ x ∈ U, ∀ i : Fin n, ∀ a : ℝ,
      ∃ y ∈ U, (c y).val i ≠ a ∧ Motion S U x y

def finiteMotionType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold n k M), IsBoundaryless S → 2 ≤ n →
    ∀ A : Set M, A.Finite → ∀ x ∉ A, ∀ y ∉ A, Motion S Aᶜ x y

/-- A round closed ball in a chart, pulled back by a diffeomorphism.
Its parametrization on a neighborhood is f⁻¹ ∘ c⁻¹ in Euclidean coordinates. -/
def enclosingBallType : Prop :=
  ∀ {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold n k M), IsBoundaryless S → 2 ≤ n →
    ∀ A : Set M, A.Finite → ∀ x ∉ A, ∀ y ∉ A, x ≠ y →
    ∃ E : Manifold n .euclidean M, IsSmooth S E id ∧ IsSmooth E S id ∧
    ∃ c ∈ E.smoothStructure.val, ∃ f : M → M, IsDiffeomorphism S S f ∧
    ∃ r : ℝ, 0 < r ∧ f x = x ∧ x ∈ c.source ∧ f y ∈ c.source ∧
      let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
      dist (e (c (f y)).val) (e (c x).val) < r ∧
      ∀ z : ModelSpace n .euclidean, dist (e z.val) (e (c x).val) ≤ r →
        z ∈ c.target ∧ ∀ p ∈ A, f p ≠ c.symm z

end JointTopology.MovePoints
