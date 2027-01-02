import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TrivialDetects

namespace IndexGeometry.AN10.D02.Trivial.Spec
open MeasureTheory Haar.Spec C04.GroupCstar
universe u v w
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

/-- The trivial integrated representation factors through the reduced
completion exactly when the group is amenable. The quotient is then an
isomorphism, and conversely. -/
def criterion : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    (m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1)
    (j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1), Laws μ m j →
    ∀ {B : Type v} [NonUnitalCStarAlgebra B] (b : Inclusion μ m j B)
      {C : Type w} [NonUnitalCStarAlgebra C] (c : Inclusion μ m j C)
      (q : B →⋆ₙₐ[ℂ] C), Function.Surjective q → (∀ f, q (b.emb f) = c.emb f) →
      (∀ f, ‖b.emb f‖ = full μ f) →
      (∀ f, ∃ T, Evaluates μ (leftRegular μ hμ) f T ∧ ‖c.emb f‖ = ‖T‖) →
      (Amenability.Spec.Amenable G ↔
        ∃ χ : C →⋆ₙₐ[ℂ] ℂ, ∀ f, χ (c.emb f) = ∫ x, f x ∂μ) ∧
      (Amenability.Spec.Amenable G ↔ Function.Bijective q)

end IndexGeometry.AN10.D02.Trivial.Spec
