import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Amenable
import Mathlib.Topology.Algebra.PontryaginDual

noncomputable section
namespace IndexGeometry.AN10.D02.DualAction.Spec
open MeasureTheory Covariance.Spec FullNorm.Spec RegularComparison.Spec
universe u v w z
local instance {G : Type*} [TopologicalSpace G] : MeasurableSpace G := borel G

def dualAction : Prop :=
  ∀ {A : Type u} [NonUnitalCStarAlgebra A]
    {G : Type v} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (α : System A G)
    (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ)
    {B : Type z} [NonUnitalCStarAlgebra B]
    (j : CompactlySupportedContinuousMap G A →ₗ[ℂ] B), IsFull α μ hμ j →
    ∃ β : System B (PontryaginDual G),
      (∀ χ (f : CompactlySupportedContinuousMap G A),
        ∃ g : CompactlySupportedContinuousMap G A,
          (∀ t, g t = (χ t : ℂ) • f t) ∧ β.val χ (j f) = j g) ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : Star.Spec.Representation A H), Star.Spec.Nondegenerate A H π →
        Function.Injective π →
        ∃ R : Star.Spec.Representation B (Lp H 2 μ),
          Star.Spec.Nondegenerate B (Lp H 2 μ) R ∧ Isometry R ∧
          (∀ f, Regular α μ hμ π f (R (j f))) ∧
          ∀ χ, ∃ M : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ,
            (∀ ξ, ⇑(M ξ) =ᵐ[μ] fun s => (χ s : ℂ) • ξ s) ∧
            ∀ b ξ, R (β.val χ b) (M ξ) = M (R b ξ)

end IndexGeometry.AN10.D02.DualAction.Spec
