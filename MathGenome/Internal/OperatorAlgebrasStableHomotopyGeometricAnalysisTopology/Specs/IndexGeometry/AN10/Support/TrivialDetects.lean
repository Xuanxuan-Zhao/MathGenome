import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Reiter

namespace IndexGeometry.AN10.TrivialDetects.Spec
open MeasureTheory Haar.Spec Amenability.Spec C04.GroupCstar
universe u v
local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

def almostInvariant : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
    (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1) (L : Laws μ m j)
    (B : Type v) [NonUnitalCStarAlgebra B] (b : Inclusion μ m j B),
    (∀ f, ∃ T, Evaluates μ (leftRegular μ hμ) f T ∧ ‖b.emb f‖ = ‖T‖) →
    ∀ χ : B →⋆ₙₐ[ℂ] ℂ, (∀ f : Cc G, χ (b.emb (L.i f)) = ∫ x, f x ∂μ) →
    ReiterTwo μ hμ

end IndexGeometry.AN10.TrivialDetects.Spec
