import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCubeSphere

open Set P202.Cellular P202Specs.Topology Topology
universe u
namespace JointTopology.Homotopy.HSphereConn.Spec

/-- Connectivity through degree m - 1, including the convention at m = 0. -/
def ConnectedBelow (m : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ (0 < m → PathConnectedSpace X) ∧
    ∀ r : ℕ, r + 1 < m → ∀ x : X, Subsingleton (HigherPi (r + 1) X x)

def Model (m : ℕ) (ι X : Type u) [TopologicalSpace X] (p : X)
    (s : ι → Set X) : Prop :=
  ∃ _ : CWStructure X, ∃ (v : Cell X 0) (e : ι ≃ Cell X m),
    (∀ c : Cell X 0, c = v) ∧ openCell X 0 v = {p} ∧
    (∀ n, n ≠ 0 → n ≠ m → IsEmpty (Cell X n)) ∧
    (∀ i, openCell X m (e i) = s i) ∧
    (∀ i z, boundaryMap X m (e i) z = p) ∧
    ∀ n : ℕ, n < m → skeleton X n = {p}

def sphere : Prop :=
  ∀ m : ℕ, 0 < m → ∃ p : Sphere (m+1),
    Model m Unit _ p (fun _ => {p}ᶜ) ∧ ConnectedBelow m (Sphere (m+1))

def wedge : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ ι : Type u,
    ∃ (p : Sphere (m+1)) (X : Type u) (_ : TopologicalSpace X) (b : X)
      (j : ι → C(↥(Sphere (m+1)), X)),
      (∀ i, IsEmbedding (j i)) ∧ (∀ i, j i p = b) ∧
      (∀ i k, i ≠ k → ∀ x y, j i x = j k y → x = p ∧ y = p) ∧
      (∀ x, x = b ∨ ∃ i y, j i y = x) ∧
      (∀ A : Set X, IsClosed A ↔ ∀ i, IsClosed (j i ⁻¹' A)) ∧
      Model m ι X b (fun i => j i '' {p}ᶜ) ∧ ConnectedBelow m X

def zero : Prop :=
  Nonempty (↥(Sphere 1) ≃ₜ Fin 2) ∧ ConnectedBelow 0 (Sphere 1) ∧
  ∀ (X : Type u) [TopologicalSpace X], ConnectedBelow 0 X ↔ Nonempty X

end JointTopology.Homotopy.HSphereConn.Spec
