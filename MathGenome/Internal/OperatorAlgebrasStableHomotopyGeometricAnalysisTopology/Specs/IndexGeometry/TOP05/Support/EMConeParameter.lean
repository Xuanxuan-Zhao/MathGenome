import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SingularChains

open JointGeometry.Spectra.Specs P202.Cellular P202Specs.SingularChains
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.EMConeParameter

def CompareType : Prop :=
  ∀ (n : ℕ) (U : BasedSpace.{u})
    (c : (Fin n → I) ≃ₜ StandardSimplex n)
    (d : (Fin (n+1) → I) ≃ₜ StandardSimplex (n+1)),
    (∀ x, c x ∉ standardSimplexInterior n ↔ x ∈ Cube.boundary (Fin n)) →
    (∀ x, d x ∉ standardSimplexInterior (n+1) ↔ x ∈ Cube.boundary (Fin (n+1))) →
    ∃ R : Spaces.pi (n+1) U ≃ Spaces.pi (n+1) U,
      ∀ H : C(I × StandardSimplex (n+1), U),
      (∀ z, H (1, z) = U.point) →
      (∀ y, H (0, faceInclusion 0 y) = U.point) →
      (∀ s (i : Fin (n+1)) y, H (s, faceInclusion i.succ y) = U.point) →
      ∀ a b : CubicalLoop (n+1) U,
      (∀ t, a t = H (0, d t)) →
      (∀ t, b t = H (t (Fin.last n), faceInclusion 0 (c (Fin.init t)))) →
      R ⟦a⟧ = ⟦b⟧

end IndexGeometry.TOP05.EMConeParameter
