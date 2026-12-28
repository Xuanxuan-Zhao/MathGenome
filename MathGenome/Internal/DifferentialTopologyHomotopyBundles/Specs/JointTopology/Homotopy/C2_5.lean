import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMesh
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

noncomputable section
open Set Metric P202.Cellular P202.Cellular.AbstractSimplicialComplex
namespace JointTopology.CellApprox
open HMesh
universe u v w

abbrev Coord (k : ℕ) := EuclideanSpace ℝ (Fin k)

structure Chart (V : Type v) [TopologicalSpace V] where
  k : ℕ
  e : OpenPartialHomeomorph V (Coord k)
  c : Coord k
  r : ℝ
  b : ℝ
  R : ℝ
  pos : 0 < r
  rb : r < b
  bR : b < R
  inside : closedBall c R ⊆ e.target
  small : IsClosed (e.symm '' closedBall c r)
  middle : IsClosed (e.symm '' closedBall c b)
  large : IsClosed (e.symm '' closedBall c R)

variable {V : Type v} [TopologicalSpace V] {W : Type u}

/-- A finite cover of the indicated inverse image by affine simplices.
The rank test ranges over every simplex, including faces. On each selected
simplex the actual fiber in weights is the polyhedron cut out by the
nonnegativity and mass-one constraints and the affine equations. Its
differences lie in a kernel of dimension dim(simplex) - k when nonempty. -/
def Pieces (L : AbstractSimplicialComplex W) (D : Chart V) (f : L.Realization → V) : Prop :=
  ∃ (S : Set L.Simplex) (a : (s : L.Simplex) → s.val → Coord D.k),
    S.Finite ∧
    (∀ x, f x ∈ D.e.symm '' ball D.c D.r → ∃ s ∈ S, x ∈ range (L.simplexChart s)) ∧
    (∀ s ∈ S, ∀ p : L.GeometricSimplex s,
      f (L.simplexChart s p) ∈ D.e.source ∧
      D.e (f (L.simplexChart s p)) = ∑ i : s.val, p.weights i • a s i) ∧
    Dense {y : Coord D.k |
      (∀ s : L.Simplex, (1, y) ∈ LinearMap.range (augmented (a s)) →
        Function.Surjective (augmented (a s)) ∧
        Module.finrank ℝ (LinearMap.ker (augmented (a s))) + Module.finrank ℝ (Coord D.k) + 1 =
          s.val.card ∧
        ∀ w ∈ slice (a s) y, ∀ z ∈ slice (a s) y, w - z ∈ LinearMap.ker (augmented (a s))) ∧
      (y ∈ ball D.c D.r → ∀ s ∈ S,
        (fun p : L.GeometricSimplex s => fun i => p.weights i) ''
          {p | f (L.simplexChart s p) = D.e.symm y} = slice (a s) y)}

def approximationSpec : Prop :=
  ∀ {W : Type u} (K : AbstractSimplicialComplex W), K.IsFinite →
  ∀ {V : Type v} [TopologicalSpace V] {J : Type w} [Finite J] (D : J → Chart V),
    Pairwise (fun i j => Disjoint (D i).e.source (D j).e.source) →
  ∀ u₀ : K.Realization → V, Continuous u₀ →
  ∃ (H : unitInterval × K.Realization → V) (n : ℕ),
    Continuous H ∧ (∀ x, H (0,x) = u₀ x) ∧
    (∀ t x, (∀ i, u₀ x ∉ (D i).e.source) → H (t,x) = u₀ x) ∧
    (∀ i t x, u₀ x ∈ (D i).e.source → H (t,x) ∈ (D i).e.source) ∧
    (K.Subdivision n).IsFinite ∧
    (∃ h : (K.Subdivision n).Realization ≃ₜ K.Realization, ⇑h = K.iteratedSubdivisionMap n) ∧
    (∀ d : ℕ, (∀ s : K.Simplex, s.val.card ≤ d) →
      ∀ s : (K.Subdivision n).Simplex, s.val.card ≤ d) ∧
    ∀ i, Pieces (K.Subdivision n) (D i) (fun x => H (1, K.iteratedSubdivisionMap n x))
end JointTopology.CellApprox
