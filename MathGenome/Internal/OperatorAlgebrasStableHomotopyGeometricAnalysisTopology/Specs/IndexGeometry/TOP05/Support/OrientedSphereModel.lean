import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs Convexity
open scoped unitInterval Simplicial
namespace IndexGeometry.TOP05.OrientedSphereModel
open OrthogonalSpec LinearizeSpec
universe u

def modelType : Prop :=
  ∀ (s : ∀ k, suspension (S.{u} k) ≃ₜ S (k+1)),
  (∀ k, s k (suspension (S k)).point = (S (k+1)).point) →
  ∀ (a : ∀ k, CubicalLoop k (S.{u} k)),
  (∀ v, a 0 v = ULift.up (unit 0)) →
  (∀ k v, a (k+1) v = s k (suspMk _ (v (Fin.last k)) (a k (Fin.init v)))) →
  ∀ (m : ℕ) (c : (Fin (m+1) → I) ≃ₜ StdSimplex ℝ (Fin (m+2))),
  (∀ v, (¬ ∀ i, 0 < (c v).weights i) ↔ v ∈ Cube.boundary (Fin (m+1))) →
  ∃ (X : SSet.{u}) (p : pt ⟶ X) (x : X _⦋m+1⦌),
    x ≠ star p _ ∧
    (∀ i, X.δ i x = star p _) ∧
    (∀ k, k < m+1 → ∀ y : X _⦋k⦌, y = star p _) ∧
    (∀ y : X _⦋m+1⦌, y = star p _ ∨ y = x) ∧
    (∀ k, m+1 < k+1 → ∀ y : X _⦋k+1⦌, ∃ i z, X.σ i z = y) ∧
    ∃ h : realization X p ≃ₜ S (m+1), h (realization X p).point = (S (m+1)).point ∧
      ∀ v, h (atSimplex X _ x (c v)) = a (m+1) v

end IndexGeometry.TOP05.OrientedSphereModel
