import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Full
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RegularComparison

noncomputable section
namespace IndexGeometry.AN10.D02.Reduced.Spec
open MeasureTheory Covariance.Spec RegularComparison.Spec FullNorm.Spec
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

def comparison : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Star.Spec.Representation A H), Star.Spec.Nondegenerate A H π →
    ∀ {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : Star.Spec.Representation A K), Star.Spec.Nondegenerate A K ρ →
    Function.Injective ρ → ∀ (f : CompactlySupportedContinuousMap G A)
    T, Regular α μ hμ π f T → ∀ S, Regular α μ hμ ρ f S →
    ‖T‖ ≤ ‖S‖ ∧ (Function.Injective π → ‖T‖ = ‖S‖)

/-- For any full completion, construct a dense faithful copy of the twisted
algebra with the regular norm and the canonical quotient onto its completion. -/
def quotient : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Star.Spec.Representation A H), Star.Spec.Nondegenerate A H π →
    Function.Injective π → ∀ {B : Type z} [NonUnitalCStarAlgebra B]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
    ∃ (C : Type (max v w)) (_ : NonUnitalCStarAlgebra C)
      (k : CompactlySupportedContinuousMap G A →ₗ[ℂ] C),
      Function.Injective k ∧ DenseRange k ∧
      (∀ f g l : CompactlySupportedContinuousMap G A, ⇑l = Twist.Spec.convolution α μ f g → k l = k f * k g) ∧
      (∀ f l : CompactlySupportedContinuousMap G A, ⇑l = Twist.Spec.involution α μ f → k l = star (k f)) ∧
      (∀ f, (∃ T, Regular α μ hμ π f T) ∧
        ∀ T, Regular α μ hμ π f T → ‖k f‖ = ‖T‖) ∧
      ∃ q : B →⋆ₙₐ[ℂ] C, Function.Surjective q ∧ ∀ f, q (j f) = k f

end IndexGeometry.AN10.D02.Reduced.Spec
