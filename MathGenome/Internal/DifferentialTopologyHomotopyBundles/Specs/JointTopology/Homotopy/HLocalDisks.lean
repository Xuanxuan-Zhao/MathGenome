import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_5

noncomputable section
open Set Metric P202.Cellular P202.Cellular.AbstractSimplicialComplex
namespace JointTopology.CellApprox
open HMesh
universe u v w

/-- In barycentric coordinates each disk is cut out by a closed ball
under an invertible homogeneous linear map on the mass-one hyperplane. -/
def LocalDisks {W : Type u} (L : AbstractSimplicialComplex W)
    {V : Type v} [TopologicalSpace V] (D : Chart V) (f : L.Realization → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (q : Coord D.k) (r : ℝ) (T : Set L.Simplex),
    0 < r ∧ r < ε ∧ closedBall q r ⊆ ball D.c D.r ∧ T.Finite ∧
    let B := D.e.symm '' closedBall q r
    let A := fun s => range (L.simplexChart s) ∩ f ⁻¹' B
    (f ⁻¹' B = ⋃ s ∈ T, A s) ∧ T.PairwiseDisjoint A ∧
    ∀ s ∈ T, s.val.card = D.k + 1 ∧
      (∃ e : (s.val → ℝ) ≃ₗ[ℝ] ℝ × Coord D.k, ∀ p : L.GeometricSimplex s,
        f (L.simplexChart s p) ∈ D.e.source ∧
        e (fun i => p.weights i) = (1, D.e (f (L.simplexChart s p)))) ∧
      A s ⊆ L.simplexChart s '' L.simplexInterior s ∧
      IsClosed (A s) ∧ BijOn f (A s) B

def localDisksSpec : Prop :=
  ∀ {W : Type u} (K : AbstractSimplicialComplex W), K.IsFinite →
  ∀ m : ℕ, 1 ≤ m → (∀ s : K.Simplex, s.val.card ≤ m + 1) →
  ∀ {V : Type v} [TopologicalSpace V] {J : Type w} [Finite J] (D : J → Chart V),
    (∀ i, (D i).k = m) →
    Pairwise (fun i j => Disjoint (D i).e.source (D j).e.source) →
  ∀ u₀ : K.Realization → V, Continuous u₀ →
  ∃ (H : unitInterval × K.Realization → V) (n : ℕ),
    Continuous H ∧ (∀ x, H (0,x) = u₀ x) ∧
    (∀ t x, (∀ i, u₀ x ∉ (D i).e.source) → H (t,x) = u₀ x) ∧
    (∀ i t x, u₀ x ∈ (D i).e.source → H (t,x) ∈ (D i).e.source) ∧
    (K.Subdivision n).IsFinite ∧
    (∃ h : (K.Subdivision n).Realization ≃ₜ K.Realization, ⇑h = K.iteratedSubdivisionMap n) ∧
    ∀ i, LocalDisks (K.Subdivision n) (D i) (fun x => H (1, K.iteratedSubdivisionMap n x))
end JointTopology.CellApprox
