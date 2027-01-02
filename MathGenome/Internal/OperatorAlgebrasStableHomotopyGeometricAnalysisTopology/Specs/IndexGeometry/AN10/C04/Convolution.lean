import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HaarIntegration

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Translations

noncomputable section
open scoped Topology
namespace IndexGeometry.AN10.C04.Spec
open MeasureTheory Haar.Spec
universe u

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

def convolution : Prop :=
  Translations.Spec.leftOrbits.{u} ∧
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
    (∀ x, j (j x) = x) ∧ (∀ x y, j (m x y) = m (j y) (j x)) ∧
    ∃ u : OrderDual {V : Set G // V ∈ 𝓝 (1 : G)} → Cc G,
      (∀ V, tsupport (u V) ⊆ (OrderDual.ofDual V).val ∧
        (∀ x, ∃ r : ℝ, 0 ≤ r ∧ u V x = (r : ℂ)) ∧
        (∫ x, u V x ∂μ) = 1 ∧ ‖i (u V)‖ = 1) ∧
      ∀ x, Filter.Tendsto (fun V => m (i (u V)) x) Filter.atTop (𝓝 x) ∧
           Filter.Tendsto (fun V => m x (i (u V))) Filter.atTop (𝓝 x)

end IndexGeometry.AN10.C04.Spec
