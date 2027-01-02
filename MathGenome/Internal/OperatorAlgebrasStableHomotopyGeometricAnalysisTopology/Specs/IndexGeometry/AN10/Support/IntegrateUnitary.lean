import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Convolution
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace IndexGeometry.AN10.IntegrateUnitary.Spec
open MeasureTheory Haar.Spec Filter
open scoped Topology InnerProductSpace
universe u v
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

def integrate : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    (i : Cc G →ₗ[ℂ] ScalarLp μ 1)
    (c : Cc G → Cc G → Cc G) (a : Cc G → Cc G)
    (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
    (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1),
    DenseRange i → (∀ f, ⇑(i f) =ᵐ[μ] ⇑f) →
    (∀ f g s, c f g s = ∫ t, f t * g (t⁻¹ * s) ∂μ) →
    (∀ f s, a f s = (delta μ s)⁻¹ • star (f s⁻¹)) →
    (∀ f g, m (i f) (i g) = i (c f g)) → (∀ f, j (i f) = i (a f)) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : UnitaryRep G H), StronglyContinuous U →
    ∃ R : ScalarLp μ 1 →L[ℂ] H →L[ℂ] H,
      (∀ (f : ScalarLp μ 1) ξ, Integrable (fun t => f t • U t ξ) μ ∧
        R f ξ = ∫ t, f t • U t ξ ∂μ) ∧
      (∀ (f : Cc G) ξ, R (i f) ξ = ∫ t, f t • U t ξ ∂μ) ∧
      (∀ t f ξ, U t (R f ξ) = R (leftTranslation μ hμ 1 t f) ξ) ∧
      (∀ f, R (j f) = (R f).adjoint) ∧
      (∀ f g, R (m f g) = (R f).comp (R g)) ∧
      (∀ f, ‖R f‖ ≤ ‖f‖) ∧
      (∀ w : OrderDual {V : Set G // V ∈ 𝓝 (1 : G)} → Cc G,
        (∀ V, tsupport (w V) ⊆ (OrderDual.ofDual V).val ∧
          (∀ x, ∃ r : ℝ, 0 ≤ r ∧ w V x = (r : ℂ)) ∧
          (∫ x, w V x ∂μ) = 1) →
        ∀ ξ, Tendsto (fun V => R (i (w V)) ξ) atTop (𝓝 ξ)) ∧
      Dense (Submodule.span ℂ (Set.range fun p : ScalarLp μ 1 × H => R p.1 p.2) : Set H)

end IndexGeometry.AN10.IntegrateUnitary.Spec
