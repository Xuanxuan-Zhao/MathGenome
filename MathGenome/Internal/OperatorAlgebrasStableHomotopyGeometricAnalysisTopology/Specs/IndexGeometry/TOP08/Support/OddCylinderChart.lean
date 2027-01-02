import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonomorphismObstruction

noncomputable section
open scoped Manifold ContDiff unitInterval Topology
namespace IndexGeometry.TOP08.OddCylinderChartSpec

abbrev D (r : ℕ) := ℝ × (Fin (r+1) → ℝ)
abbrev F (r : ℕ) := EuclideanSpace ℝ (Fin (r+3))
abbrev X (r : ℕ) := ↥(P202.Cellular.Sphere (r+3))
abbrev M (r : ℕ) := MonoSpec.Movie (r+2)

def centered : Prop :=
  ∀ {r : ℕ}, 3 ≤ r+2 → ∀ (S : MiddleSpec.Sphere (r+2))
    (a : PartialDiffeomorph 𝓘(ℝ,D r) S.P.model (D r) S.P ∞), 0 ∈ a.source →
    ∃ (e : X r ≃ₜ S.P) (A : F r ≃L[ℝ] (ℝ × D r)) (d : OpenPartialHomeomorph (M r) (F r)),
      let z := e.symm (a 0)
      let i : M r := (⟨3/4, by constructor <;> norm_num⟩,z)
      let emb := fun y : M r => (y.1.val,y.2.val)
      i ∈ d.source ∧ d i = 0 ∧ ContDiffAt ℝ 1 (emb ∘ d.symm) 0 ∧
        Function.Injective (fderiv ℝ (emb ∘ d.symm) 0) ∧
        ∀ᶠ y in 𝓝 i, (1/2, (0 : D r)) + A (d y) =
          (2*y.1.val - 1,a.symm (e y.2)) ∧ e y.2 ∈ a.target

end IndexGeometry.TOP08.OddCylinderChartSpec
