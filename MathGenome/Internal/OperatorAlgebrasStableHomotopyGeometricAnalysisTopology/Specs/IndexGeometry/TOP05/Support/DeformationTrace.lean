import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.NormalTransport

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP05.DeformationTraceSpec

def realize.{u} : Prop := NormalTransportSpec.realize.{u}

/-- The ambient interval coordinate together with the spatial projection
identifies the full tangent space, even over the two faces. -/
def cylinder : Prop :=
  ∀ (M : Manifold), Closed M → ∃ W : Manifold, CompactSpace W ∧ W.dim = M.dim + 1 ∧
    ∃ e : W ≃ₜ Time × M,
      (∀ w, w ∈ W.model.boundary W ↔ (e w).1.val = 0 ∨ (e w).1.val = 1) ∧
      ContMDiff W.model (𝓘(ℝ).prod M.model) ∞ (fun w => ((e w).1.val,(e w).2)) ∧
      ∀ w, Function.Bijective (mfderiv W.model (𝓘(ℝ).prod M.model)
        (fun y => ((e y).1.val,(e y).2)) w)

end IndexGeometry.TOP05.DeformationTraceSpec
