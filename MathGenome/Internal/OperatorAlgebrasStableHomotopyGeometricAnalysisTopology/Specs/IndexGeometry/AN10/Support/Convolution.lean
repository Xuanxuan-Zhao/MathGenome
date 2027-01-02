import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HaarIntegration

noncomputable section
namespace IndexGeometry.AN10.Convolution.Spec
open MeasureTheory Haar.Spec
universe u

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

def groupAlgebra : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ →
    ∃ (i : Cc G →ₗ[ℂ] ScalarLp μ 1)
      (c : Cc G → Cc G → Cc G) (a : Cc G → Cc G)
      (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
      (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1),
    CompleteSpace (ScalarLp μ 1) ∧ DenseRange i ∧
    (∀ f, ⇑(i f) =ᵐ[μ] ⇑f) ∧
    (∀ f g s, c f g s = ∫ t, f t * g (t⁻¹ * s) ∂μ) ∧
    (∀ f s, a f s = (delta μ s)⁻¹ • star (f s⁻¹)) ∧
    (∀ f, a (a f) = f) ∧ (∀ f g, a (c f g) = c (a g) (a f)) ∧
    (∀ f g, m (i f) (i g) = i (c f g)) ∧ (∀ f, j (i f) = i (a f)) ∧
    (∀ x y z, m (m x y) z = m x (m y z)) ∧
    (∀ x y, ‖m x y‖ ≤ ‖x‖ * ‖y‖) ∧ (∀ x, ‖j x‖ = ‖x‖) ∧
    (∀ x, j (j x) = x) ∧ (∀ x y, j (m x y) = m (j y) (j x))

end IndexGeometry.AN10.Convolution.Spec
