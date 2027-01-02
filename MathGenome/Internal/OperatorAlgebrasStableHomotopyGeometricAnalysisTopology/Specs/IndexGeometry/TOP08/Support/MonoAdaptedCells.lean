import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open Set Topology P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.MonoCells

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Relative {X : Type} [TopologicalSpace X] [CWStructure X]
    (A : Subcomplex X) (n : ℕ) := {c : Cell X n // c ∉ A.cells n}

section
variable {X : Type} [TopologicalSpace X] [CWStructure X] (k : ℕ) (A : Subcomplex X)

/-- Incidence is read on the actual attaching sphere. -/
def Incident (d : Relative A k) (c : Relative A (k+1)) : Prop :=
  (boundaryMap X (k+1) c.val ⁻¹' openCell X k d.val).Nonempty

def Adjacent (c c' : Relative A (k+1)) : Prop :=
  ∃ d : Relative A k, Incident k A d c ∧ Incident k A d c'

/-- A finite regular decomposition. Each interior facet is traversed once
by each of exactly two distinct top disks, on open patches of their spheres.
No choice of orientation, degree, chain or homology class is part of the data. -/
structure Adapted : Prop where
  connected : ConnectedSpace X
  simplyConnected : SimplyConnectedSpace X
  finite : Finite (Σ n, Cell X n)
  dimension : ∀ n, Nonempty (Cell X n) → n ≤ k+1
  boundaryDim : ∀ c : Cell X (k+1), c ∉ A.cells (k+1)
  regular : ∀ n (c : Cell X n), IsEmbedding (characteristic X n c)
  pure : ∀ n (d : Cell X n), ∃ c : Relative A (k+1),
    closedCell X n d ⊆ closedCell X (k+1) c.val
  topOpen : ∀ c : Relative A (k+1), IsOpen (openCell X (k+1) c.val)
  patch : ∀ (d : Relative A k) (c : Relative A (k+1)), Incident k A d c →
    IsOpen (boundaryMap X (k+1) c.val ⁻¹' openCell X k d.val) ∧
    openCell X k d.val ⊆ range (boundaryMap X (k+1) c.val)
  two : ∀ d : Relative A k, ∃ a b : Relative A (k+1), a ≠ b ∧
    ∀ c, Incident k A d c ↔ c = a ∨ c = b
  dual : ∀ a b, Relation.ReflTransGen (Adjacent k A) a b

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the ambient embedding, the characteristic parametrization is a smooth
immersion near the origin. Its derivative thus identifies the parameter
space with the tangent plane of the embedded manifold of the same dimension. -/
def SmoothCenter (embed : X → E) (c : Relative A (k+1)) : Prop :=
  ∃ g : Eucl (k+1) → E, ContDiffAt ℝ ⊤ g 0 ∧ Function.Injective (fderiv ℝ g 0) ∧
    ∀ᶠ v in 𝓝 (0 : Eucl (k+1)), ∀ h : v ∈ Disk (k+1),
      g v = embed (characteristic X (k+1) c.val ⟨v,h⟩)

def Marked (embed : X → E) (P : Set X) : Prop :=
  ∃ mark : P ↪ Relative A (k+1),
    (∀ p, characteristic X (k+1) (mark p).val
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = p.val) ∧
    (∀ p, SmoothCenter k A embed (mark p)) ∧
    ∀ n (d : Cell X n) (p : P), p.val ∈ openCell X n d →
      (⟨n,d⟩ : Σ m, Cell X m) = ⟨k+1,(mark p).val⟩
end

def Present (k : ℕ) {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (embed : X → E) (B : Set X) : Prop :=
  ∀ P : Set X, P.Finite → Disjoint P B →
    ∃ (_ : CWStructure X) (A : Subcomplex X),
      A.carrier = B ∧ Adapted k A ∧ Marked k A embed P

abbrev Cylinder (k : ℕ) := I × ↥(Sphere (k+1))

def cylinders : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k →
    Present k (fun x : Cylinder k => ((x.1 : ℝ), x.2.val)) {x | x.1 = 0 ∨ x.1 = 1}

/-- Chordal balls of radii strictly between zero and the diameter are
round open caps. Separation keeps even their boundary spheres disjoint. -/
structure Holes (k b : ℕ) where
  pole : Fin b → ↥(Sphere (k+2))
  radius : Fin b → ℝ
  small : ∀ i, radius i ∈ Set.Ioo 0 2
  apart : ∀ i j, i ≠ j → radius i + radius j < dist (pole i) (pole j)

def Holes.domain {k b : ℕ} (H : Holes k b) : Set (↥(Sphere (k+2))) :=
  {x | ∀ i, H.radius i ≤ dist x (H.pole i)}

def Holes.rim {k b : ℕ} (H : Holes k b) : Set H.domain :=
  {x | ∃ i, dist x.val (H.pole i) = H.radius i}

def puncturedSpheres : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k → ∀ b : ℕ, ∃ H : Holes k b,
    Present k (fun x : H.domain => x.val.val) H.rim

end IndexGeometry.TOP08.MonoCells
